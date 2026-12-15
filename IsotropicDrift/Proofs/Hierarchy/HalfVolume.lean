/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.Hierarchy.Scales
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The uncovered volume of a ball
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem isOpen_eBall (y : PDE.Vec d) (s : ℝ) : IsOpen (eBall y s) :=
  isOpen_lt ((PDE.continuous_vecEuclideanNorm (d := d)).comp
    (continuous_id.sub continuous_const)) continuous_const

private theorem euclidean_triangle (a b c : PDE.Vec d) :
    PDE.vecEuclideanNorm (a - c) ≤
      PDE.vecEuclideanNorm (a - b) + PDE.vecEuclideanNorm (b - c) := by
  conv_lhs => rw [← sub_add_sub_cancel a b c]
  exact PDE.vecEuclideanNorm_add_le _ _

private theorem center_near {y x : PDE.Vec d} {s t : ℝ} (ht : t ≤ s / 4)
    (h : (eBall x t ∩ eBall y s).Nonempty) : PDE.vecEuclideanNorm (x - y) < 1.25 * s := by
  obtain ⟨w, hx, hy⟩ := h
  have hh := euclidean_triangle x w y
  rw [PDE.vecEuclideanNorm_sub_comm x w] at hh
  change PDE.vecEuclideanNorm (w - x) < t at hx
  change PDE.vecEuclideanNorm (w - y) < s at hy
  linarith only [hh, ht, hx, hy]

private theorem pow_le_quarter {a : ℝ} (ha : 0 ≤ a) (h : a ≤ 1 / 4) (hd : 1 ≤ d) :
    a ^ d ≤ 1 / 4 := by
  calc
    a ^ d ≤ (1 / 4 : ℝ) ^ d := pow_le_pow_left₀ ha h d
    _ ≤ (1 / 4 : ℝ) ^ (1 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
    _ = _ := pow_one _

private theorem exceptional_volume {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (hd : 1 ≤ d)
    (y : PDE.Vec d) {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hSep : 20 * θ ≤ K.rSep)
    (k : ℕ)
    (hsmall : ∀ β ∈ H, (eBall β.center (θ * β.radius) ∩ eBall y s).Nonempty →
      θ * β.radius ≤ s / 4) :
    volume (eBall y s ∩ ballUnion θ {β ∈ H | β.generation = k}) ≤
      ENNReal.ofReal (1 / 4) * volume (eBall y s) := by
  classical
  let T : Set (Label d) := {β ∈ H | β.generation = k ∧
    (eBall β.center (θ * β.radius) ∩ eBall y s).Nonempty}
  have hnear (β : Label d) (hβ : β ∈ T) :
      PDE.vecEuclideanNorm (β.center - y) < 1.25 * s :=
    center_near (hsmall β hβ.1 hβ.2.2) hβ.2.2
  have hfin : T.Finite :=
    (hH.1.2 (Metric.closedBall y (1.25 * s)) Metric.isBounded_closedBall).subset
      (fun β hβ => ⟨hβ.1, (PDE.norm_le_vecEuclideanNorm _).trans (hnear β hβ).le⟩)
  let F := hfin.toFinset
  have hFT (β : Label d) : β ∈ F ↔ β ∈ T := hfin.mem_toFinset
  have hsub : eBall y s ∩ ballUnion θ {β ∈ H | β.generation = k} ⊆
      ⋃ β ∈ F, eBall β.center (θ * β.radius) := by
    rintro w ⟨hw, hwU⟩
    obtain ⟨β, ⟨hβ, hk⟩, hwβ⟩ := mem_iUnion₂.mp hwU
    exact mem_iUnion₂.mpr ⟨β, (hFT β).mpr ⟨hβ, hk, w, hwβ, hw⟩, hwβ⟩
  refine (measure_mono hsub).trans ?_
  by_cases htwo : ∀ β ∈ F, ∃ β' ∈ F, β ≠ β'
  · have hKpos : 0 < K.rSep := (by positivity : 0 < 20 * θ).trans_le hSep
    let big (β : Label d) := eBall β.center (K.rSep * β.radius / 2)
    have hdis : PairwiseDisjoint (↑F : Set (Label d)) big := by
      intro β hβ β' hβ' hne
      change Disjoint (big β) (big β')
      rw [Set.disjoint_left]
      intro w hw hw'
      have hT := (hFT _).mp hβ
      have hT' := (hFT _).mp hβ'
      have hsep := hH.2.1 β hT.1 β' hT'.1 hne (hT.2.1.trans hT'.2.1.symm)
      have htri := euclidean_triangle β.center w β'.center
      rw [PDE.vecEuclideanNorm_sub_comm β.center w] at htri
      change PDE.vecEuclideanNorm (w - β.center) < K.rSep * β.radius / 2 at hw
      change PDE.vecEuclideanNorm (w - β'.center) < K.rSep * β'.radius / 2 at hw'
      linarith only [htri, hsep, hw, hw', mul_pos hKpos (hH.1.1 β hT.1).1,
        mul_pos hKpos (hH.1.1 β' hT'.1).1]
    have hsub' : (⋃ β ∈ F, big β) ⊆ eBall y (2.5 * s) := by
      intro w hw
      obtain ⟨β, hβ, hwβ⟩ := mem_iUnion₂.mp hw
      obtain ⟨β', hβ', hne⟩ := htwo β hβ
      have hT := (hFT _).mp hβ
      have hT' := (hFT _).mp hβ'
      have hsep := hH.2.1 β hT.1 β' hT'.1 hne (hT.2.1.trans hT'.2.1.symm)
      have htri := euclidean_triangle β.center y β'.center
      rw [PDE.vecEuclideanNorm_sub_comm y β'.center] at htri
      have hb := hnear β hT
      have hb' := hnear β' hT'
      have hwtri := euclidean_triangle w β.center y
      change PDE.vecEuclideanNorm (w - β.center) < K.rSep * β.radius / 2 at hwβ
      change PDE.vecEuclideanNorm (w - y) < 2.5 * s
      linarith only [hsep, htri, hb, hb', hwtri, hwβ, mul_pos hKpos (hH.1.1 β' hT'.1).1]
    have hvol : (∑ β ∈ F, volume (big β)) ≤ volume (eBall y (2.5 * s)) := by
      rw [← measure_biUnion_finset hdis (fun β _ => (isOpen_eBall β.center _).measurableSet)]
      exact measure_mono hsub'
    have hscale (β : Label d) (hβ : β ∈ F) :
        volume (eBall β.center (θ * β.radius)) =
          ENNReal.ofReal ((2 * θ / K.rSep) ^ d) * volume (big β) := by
      have hb := (hH.1.1 β ((hFT _).mp hβ).1).1
      unfold big
      rw [volume_eBall_scale β.center β.center (by positivity : 0 < K.rSep * β.radius / 2)
        (mul_pos hθ hb)]
      congr 3
      field_simp [hb.ne', hKpos.ne']
    have hpow : (2 * θ / K.rSep) ^ d * (2.5 : ℝ) ^ d ≤ 1 / 4 := by
      rw [← mul_pow, show 2 * θ / K.rSep * 2.5 = 5 * θ / K.rSep by ring]
      refine pow_le_quarter (by positivity) ((div_le_iff₀ hKpos).2 ?_) hd
      linarith only [hSep]
    calc
      _ ≤ ∑ β ∈ F, volume (eBall β.center (θ * β.radius)) := measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal ((2 * θ / K.rSep) ^ d) * ∑ β ∈ F, volume (big β) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hscale
      _ ≤ ENNReal.ofReal ((2 * θ / K.rSep) ^ d) * volume (eBall y (2.5 * s)) :=
        mul_le_mul' le_rfl hvol
      _ ≤ _ := by
        rw [volume_eBall_scale y y hs (by positivity : 0 < 2.5 * s), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity),
          show (2.5 * s) / s = (2.5 : ℝ) from mul_div_cancel_right₀ _ hs.ne']
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) le_rfl
  · push Not at htwo
    obtain ⟨β, hβ, heq⟩ := htwo
    have hT := (hFT _).mp hβ
    have hsmall' := hsmall β hT.1 hT.2.2
    have hb := (hH.1.1 β hT.1).1
    have hsub' : (⋃ β' ∈ F, eBall β'.center (θ * β'.radius)) ⊆
        eBall β.center (θ * β.radius) := by
      intro w hw
      obtain ⟨β', hβ', hwβ'⟩ := mem_iUnion₂.mp hw
      rwa [← heq β' hβ'] at hwβ'
    refine (measure_mono hsub').trans ?_
    rw [volume_eBall_scale y β.center hs (mul_pos hθ hb)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (pow_le_quarter (by positivity) ((div_le_iff₀ hs).2 (by linarith only [hsmall'])) hd)) le_rfl

/-- **`l.hierarchy`(c)**, "if moreover": at least half of `B_s(y)` is outside `B_θ[ℋ]`
(Section 7). -/
theorem hierarchy_half_volume (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ (y : PDE.Vec d) (s : ℝ), 0 < s →
      ∀ θ : ℝ, 1 ≤ θ → θ ≤ 6 * cRad d * cAttach d →
      (∀ β ∈ H, (eBall β.center (θ * β.radius) ∩ eBall y s).Nonempty → θ * β.radius ≤ s / 4) →
      volume (eBall y s) / 2 ≤ volume (eBall y s \ ballUnion θ H) := by
  apply forHierarchyScales_of_threshold (120 * cRad d * cAttach d)
  intro K hSep α hα _
  have hRad : 1 ≤ cRad d := by
    unfold cRad
    have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [hp]
  have hAttach : 0 < cAttach d := (zero_lt_one.trans_le hRad).trans
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2)
  obtain ⟨N, hN⟩ := hierarchy_covered_fraction_threshold hd
    ((show 0 ≤ 120 * cRad d * cAttach d by positivity).trans hSep) hα
  refine ⟨N, ?_⟩
  intro S hS n H hH y s hs θ hθ hθmax hsmall
  obtain ⟨kmax, hmax, _⟩ := kMax_existsUnique_at_scales hd S s hs
  let T := {k : ℕ // 9 ≤ k ∧ (k < kmax ∨ S.r k ≤ s)}
  let E (k : T) := eBall y s ∩ ⋃ β ∈ {β ∈ H | β.generation = k.val},
    eBall β.center (6 * cAttach d * (cRad d * β.radius))
  let X := eBall y s ∩ ballUnion θ {β ∈ H | β.generation = kmax}
  have hsub : eBall y s ∩ ballUnion θ H ⊆ (⋃ k, E k) ∪ X := by
    rintro w ⟨hw, hwU⟩
    obtain ⟨β, hβ, hwβ⟩ := mem_iUnion₂.mp hwU
    have hb := hH.1.1 β hβ
    have hmeet : (eBall β.center (θ * β.radius) ∩ eBall y s).Nonempty := ⟨w, hwβ, hw⟩
    have hcond : KMaxCondition S s β.generation := by
      unfold KMaxCondition
      have hprev : β.generation - 1 + 2 = β.generation + 1 := by have := hb.2.1; omega
      rw [← hprev]
      change S.r (β.generation - 1) ^ (2.1 * K.tau α) * S.r (β.generation - 9) ≤ _
      refine (hH.2.2.1 β hβ).1.trans ?_
      have hβs := (le_mul_of_one_le_left hb.1.le hθ).trans (hsmall β hβ hmeet)
      have hrs : s ≤ cRad d * s := le_mul_of_one_le_left hs.le hRad
      linarith only [hβs, hrs, hs]
    have hle : β.generation ≤ kmax := hmax.elim
      (fun h => h.2.2 _ hb.2.1 hcond) (fun h => (h.2 _ hb.2.1 hcond).elim)
    by_cases hgood : β.generation < kmax ∨ S.r β.generation ≤ s
    · left
      refine mem_iUnion.mpr ⟨⟨_, hb.2.1, hgood⟩, hw, mem_iUnion₂.mpr ⟨β, ⟨hβ, rfl⟩, ?_⟩⟩
      exact (show PDE.vecEuclideanNorm (w - β.center) < _ from hwβ).trans_le
        (by convert mul_le_mul_of_nonneg_right hθmax hb.1.le using 1; ring)
    · right
      have heq : β.generation = kmax := le_antisymm hle (not_lt.mp (fun h => hgood (Or.inl h)))
      exact ⟨hw, mem_iUnion₂.mpr ⟨β, ⟨hβ, heq⟩, hwβ⟩⟩
  have hvol (k : T) : volume (E k) =
      coveredFraction H y s k.val * volume (eBall y s) := by
    unfold coveredFraction
    rw [ENNReal.div_mul_cancel (volume_eBall_pos y hs) (volume_eBall_ne_top y s)]
  have hgood : volume (⋃ k, E k) ≤ ENNReal.ofReal (1 / 10 ^ 3) * volume (eBall y s) := by
    have hv := hN S hS n H hH y s hs kmax hmax
    have hp : 1 / (2 * (d : ℝ)) ≤ 1 := by
      have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
      exact (div_le_one (by positivity)).2 (by linarith only [hd'])
    have hb (k : T) : coveredFraction H y s k.val ≤ 1 := by
      unfold coveredFraction
      exact (ENNReal.div_le_iff_le_mul (Or.inl (volume_eBall_pos y hs))
        (Or.inl (volume_eBall_ne_top y s))).2 (by simpa only [one_mul] using
          (measure_mono (μ := volume) inter_subset_left))
    calc
      _ ≤ ∑' k, volume (E k) := measure_iUnion_le _
      _ = (∑' k : T, coveredFraction H y s k.val) * volume (eBall y s) := by
        simp only [hvol, ENNReal.tsum_mul_right]
      _ ≤ _ := mul_le_mul' ((ENNReal.tsum_le_tsum fun k =>
        (ENNReal.rpow_one _).symm.le.trans (ENNReal.rpow_le_rpow_of_exponent_ge (hb k) hp)).trans
          hv.2) le_rfl
  have hX : volume X ≤ ENNReal.ofReal (1 / 4) * volume (eBall y s) :=
    exceptional_volume hH (by omega) y hs (zero_lt_one.trans_le hθ)
      (by linarith only [hSep, hθmax]) kmax hsmall
  have hle : volume (eBall y s ∩ ballUnion θ H) ≤ volume (eBall y s) / 2 := calc
    _ ≤ volume (⋃ k, E k) + volume X := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ (ENNReal.ofReal (1 / 10 ^ 3) + ENNReal.ofReal (1 / 4)) * volume (eBall y s) := by
      rw [add_mul]
      exact add_le_add hgood hX
    _ ≤ _ := by
      rw [div_eq_mul_inv (volume (eBall y s)) 2, mul_comm (volume (eBall y s))]
      refine mul_le_mul' ?_ le_rfl
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h := measure_le_inter_add_sdiff (volume : Measure (PDE.Vec d)) (eBall y s) (ballUnion θ H)
  refine (ENNReal.add_le_add_iff_left (fun _ => ?_)).mp
    (show volume (eBall y s) / 2 + volume (eBall y s) / 2 ≤
      volume (eBall y s) / 2 + volume (eBall y s \ ballUnion θ H) by
        rw [ENNReal.add_halves]
        exact h.trans (add_le_add hle le_rfl))
  exact (ne_top_of_le_ne_top (volume_eBall_ne_top y s) (ENNReal.half_le_self)) (by assumption)

end IsotropicDrift.Construction

end
