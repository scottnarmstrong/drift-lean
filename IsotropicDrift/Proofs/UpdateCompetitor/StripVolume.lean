/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import IsotropicDrift.Foundations.Scaling.Affine
import PDEFoundation.Measure.BallVolume

/-!
# The volume of the strip (Section 11)

`|Σ_H^+ ∩ U| ≤ C(d) (M + 1) H S^{d-1}` when, near `U = B_{6S}(z_0)`, the mask is the union of
`M` sets lying between a ball of radius at most `S` and its closed `t`-enlargement, `t ≤ H ≤ S`.
This is the form in which (R5) (Section 11) enters; `Mask.lean` derives it from (R5).
-/

public section

open Set Metric MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

private theorem cmp_isOpen_eBall (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  Foundations.ConstitutiveCore.isOpen_eBall x r

private theorem cmp_continuous_dist (c : Vec d) :
    Continuous fun y : Vec d => vecEuclideanNorm (y - c) :=
  continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)

private theorem cmp_isClosed_closedEBall (c : Vec d) (r : ℝ) : IsClosed (closedEBall c r) :=
  isClosed_le (cmp_continuous_dist c) continuous_const

/-- The volume of a Euclidean ball of nonnegative radius. -/
private theorem cmp_volume_eBall (hd : 0 < d) (c : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    volume (eBall c r) = ENNReal.ofReal (r ^ d) * volume (eBall (0 : Vec d) 1) := by
  rcases hr.eq_or_lt with h | h
  · have he : eBall c r = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have h1 : vecEuclideanNorm (y - c) < r := hy
      linarith only [h1, h, vecEuclideanNorm_nonneg (y - c)]
    rw [he, measure_empty, ← h, zero_pow hd.ne', ENNReal.ofReal_zero, zero_mul]
  · have : NeZero d := ⟨hd.ne'⟩
    have h1 : eBall c r = euclideanBall c r := by
      ext y
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt h).symm
    have h2 : eBall (0 : Vec d) 1 = euclideanBall (0 : Vec d) 1 := by
      ext y
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).symm
    have haff := IsotropicDrift.Foundations.Scaling.volume_affineDomain c h
      (euclideanBall (0 : Vec d) 1)
    rw [show IsotropicDrift.Foundations.Scaling.affineDomain c r (euclideanBall (0 : Vec d) 1) =
      euclideanBall c r from
        (euclideanBall_eq_translateSet_smul_unit_of_pos c h).symm] at haff
    rw [h1, h2, haff]

/-- The volume of a spherical shell `B_b(c) ∖ B_a(c)`. -/
private theorem cmp_volume_shell_le (hd : 0 < d) (c : Vec d) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    volume (eBall c b \ eBall c a) ≤
      ENNReal.ofReal ((d : ℝ) * b ^ (d - 1) * (b - a)) * volume (eBall (0 : Vec d) 1) := by
  have hsub : eBall c a ⊆ eBall c b := fun y hy => lt_of_lt_of_le hy hab
  have hfin : volume (eBall (0 : Vec d) 1) ≠ ⊤ := by
    have h : eBall (0 : Vec d) 1 = euclideanBall (0 : Vec d) 1 := by
      ext y
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).symm
    rw [h]
    exact (volume_euclideanBall_ne_top (0 : Vec d) zero_le_one)
  have hfa : volume (eBall c a) ≠ ⊤ := by
    rw [cmp_volume_eBall hd c ha]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  rw [measure_sdiff hsub (cmp_isOpen_eBall c a).measurableSet.nullMeasurableSet hfa,
    cmp_volume_eBall hd c ha, cmp_volume_eBall hd c (ha.trans hab),
    ← ENNReal.sub_mul (fun _ _ => hfin),
    ← ENNReal.ofReal_sub _ (pow_nonneg ha d)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h := abs_pow_sub_pow_le b a d
  rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg ha,
    abs_of_nonneg (ha.trans hab), max_eq_left hab] at h
  refine (le_abs_self _).trans (h.trans_eq ?_)
  ring

/-- `Σ_H^+ ∩ U` lies in the shell at `∂U` and the shells at the bases. -/
private theorem cmp_strip_subset_shells {ι : Type*} (z0 : Vec d) (P : Set (Vec d))
    (B : Finset ι) (c : ι → Vec d) (ρ : ι → ℝ) (E : ι → Set (Vec d)) {R δ t : ℝ}
    (hE : ∀ i ∈ B, eBall (c i) (ρ i) ⊆ E i ∧ E i ⊆ closedEBall (c i) (ρ i + t))
    (hP : P ∩ eBall z0 (R + δ) = (⋃ i ∈ B, E i) ∩ eBall z0 (R + δ)) :
    cmpStrip (eBall z0 R) P δ ∩ eBall z0 R ⊆
      (eBall z0 R \ eBall z0 (max (R - δ) 0)) ∪
        ⋃ i ∈ B, eBall (c i) (ρ i + t + δ) \ eBall (c i) (max (ρ i - δ) 0) := by
  rintro y ⟨hy, hyU⟩
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp hy
  have hyq' : vecEuclideanNorm (y - q) < δ := hyq
  have hqy : vecEuclideanNorm (q - y) < δ := by rwa [vecEuclideanNorm_sub_comm]
  have hyU' : vecEuclideanNorm (y - z0) < R := hyU
  have hδ : 0 < δ := (vecEuclideanNorm_nonneg _).trans_lt hyq'
  -- a point farther than `a` from `c`, if `q` is farther than `a'`
  have hfar : ∀ (x : Vec d) (a' : ℝ), a' ≤ vecEuclideanNorm (q - x) →
      y ∉ eBall x (max (a' - δ) 0) := by
    intro x a' ha hyx
    have h1 : vecEuclideanNorm (y - x) < max (a' - δ) 0 := hyx
    have h2 := vecEuclideanNorm_add_le (q - y) (y - x)
    rw [sub_add_sub_cancel] at h2
    have h3 : a' - δ < vecEuclideanNorm (y - x) := by linarith only [h2, hqy, ha]
    rcases lt_max_iff.mp h1 with h4 | h4
    · linarith only [h3, h4]
    · linarith only [h4, vecEuclideanNorm_nonneg (y - x)]
  rcases hq with hq | hq
  · left
    refine ⟨hyU, hfar z0 R ?_⟩
    rw [(cmp_isOpen_eBall z0 R).frontier_eq] at hq
    exact not_lt.mp hq.2
  · right
    have hqV : q ∈ eBall z0 (R + δ) := by
      have h2 := vecEuclideanNorm_add_le (q - y) (y - z0)
      rw [sub_add_sub_cancel] at h2
      change vecEuclideanNorm (q - z0) < R + δ
      linarith only [h2, hqy, hyU']
    have hV := cmp_isOpen_eBall z0 (R + δ)
    have hq' : q ∈ frontier (⋃ i ∈ B, E i) := by
      have h : q ∈ frontier (P ∩ eBall z0 (R + δ)) ∩ eBall z0 (R + δ) := by
        rw [frontier_inter_open_inter hV]
        exact ⟨hq, hqV⟩
      rw [hP, frontier_inter_open_inter hV] at h
      exact h.1
    have hcl : q ∈ ⋃ i ∈ B, closure (E i) := by
      have h := frontier_subset_closure hq'
      rwa [B.closure_biUnion] at h
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp hcl
    have hupper : vecEuclideanNorm (q - c i) ≤ ρ i + t :=
      closure_minimal (hE i hi).2 (cmp_isClosed_closedEBall _ _) hqi
    have hlower : ρ i ≤ vecEuclideanNorm (q - c i) := by
      refine not_lt.mp fun h => hq'.2 ?_
      exact interior_maximal ((hE i hi).1.trans (subset_biUnion_of_mem (u := E) hi))
        (cmp_isOpen_eBall _ _) h
    refine mem_iUnion₂.mpr ⟨i, hi, ?_, hfar (c i) (ρ i) hlower⟩
    have h2 := vecEuclideanNorm_add_le (y - q) (q - c i)
    rw [sub_add_sub_cancel] at h2
    change vecEuclideanNorm (y - c i) < ρ i + t + δ
    linarith only [h2, hyq', hupper]

/-- **The volume of the strip** (Section 11). The constant depends on `d` only. -/
theorem exists_cmp_volume_strip_le (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H S t : ℝ}, 0 < H → H ≤ S → 0 ≤ t → t ≤ H →
      ∀ (ι : Type*) (z0 : Vec d) (P : Set (Vec d)) (B : Finset ι) (c : ι → Vec d)
        (ρ : ι → ℝ) (E : ι → Set (Vec d)),
        (∀ i ∈ B, 0 ≤ ρ i ∧ ρ i ≤ S) →
        (∀ i ∈ B, eBall (c i) (ρ i) ⊆ E i ∧ E i ⊆ closedEBall (c i) (ρ i + t)) →
        P ∩ eBall z0 (6 * S + 10 * Real.sqrt d * H) =
          (⋃ i ∈ B, E i) ∩ eBall z0 (6 * S + 10 * Real.sqrt d * H) →
        volume (cmpSigmaHPlus (eBall z0 (6 * S)) P H ∩ eBall z0 (6 * S)) ≤
          ENNReal.ofReal (C * ((B.card : ℝ) + 1) * H * S ^ (d - 1)) := by
  set w := (volume (eBall (0 : Vec d) 1)).toReal with hw
  set s := Real.sqrt d with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  set K : ℝ := 6 + 10 * s with hK
  set K' : ℝ := 1 + 20 * s with hK'
  have hK0 : 0 ≤ K := by positivity
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨w * ((d : ℝ) * K ^ (d - 1) * K'), by positivity, ?_⟩
  intro H S t hH hHS ht htH ι z0 P B c ρ E hρ hE hP
  have hS : 0 < S := hH.trans_le hHS
  set δ := 10 * s * H with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hfin : volume (eBall (0 : Vec d) 1) ≠ ⊤ := by
    have h : eBall (0 : Vec d) 1 = euclideanBall (0 : Vec d) 1 := by
      ext y
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).symm
    rw [h]
    exact volume_euclideanBall_ne_top (0 : Vec d) zero_le_one
  have hwv : volume (eBall (0 : Vec d) 1) = ENNReal.ofReal w := (ENNReal.ofReal_toReal hfin).symm
  set m := w * ((d : ℝ) * K ^ (d - 1) * K') * H * S ^ (d - 1) with hm
  have hm0 : 0 ≤ m := by
    have := hS.le
    positivity
  -- every shell has volume at most `m`
  have hshell : ∀ (x : Vec d) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ K * S → b - a ≤ K' * H →
      volume (eBall x b \ eBall x a) ≤ ENNReal.ofReal m := by
    intro x a b ha hab hbK hba
    refine (cmp_volume_shell_le hd x ha hab).trans ?_
    rw [hwv, ← ENNReal.ofReal_mul (by
      have h1 := ha.trans hab
      have h2 := sub_nonneg.mpr hab
      positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb : b ^ (d - 1) ≤ K ^ (d - 1) * S ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (ha.trans hab) hbK _
    have h1 : (d : ℝ) * b ^ (d - 1) * (b - a) ≤
        (d : ℝ) * (K ^ (d - 1) * S ^ (d - 1)) * (K' * H) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d)) hba
        (sub_nonneg.mpr hab) (by have := hS.le; positivity)
    refine (mul_le_mul_of_nonneg_right h1 hw0).trans_eq ?_
    rw [hm]
    ring
  have hsH : 0 ≤ s * H := mul_nonneg hs0 hH.le
  have hsS : s * H ≤ s * S := mul_le_mul_of_nonneg_left hHS hs0
  have hsub := cmp_strip_subset_shells z0 P B c ρ E (R := 6 * S) (δ := δ) (t := t) hE
    (by rw [hδ, hs]; exact hP)
  have hsig : cmpSigmaHPlus (eBall z0 (6 * S)) P H = cmpStrip (eBall z0 (6 * S)) P δ := rfl
  rw [hsig]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h1 : volume (eBall z0 (6 * S) \ eBall z0 (max (6 * S - δ) 0)) ≤ ENNReal.ofReal m := by
    refine hshell z0 _ _ (le_max_right _ _) (max_le (by linarith only [hδ0]) (by positivity))
      (mul_le_mul_of_nonneg_right (by rw [hK]; linarith only [hs0]) hS.le) ?_
    have h := le_max_left (6 * S - δ) 0
    have h' : K' * H = H + 20 * (s * H) := by rw [hK']; ring
    have h'' : δ = 10 * (s * H) := by rw [hδ]; ring
    linarith only [h, h', h'', hsH, hH]
  have h2 : volume (⋃ i ∈ B, eBall (c i) (ρ i + t + δ) \ eBall (c i) (max (ρ i - δ) 0)) ≤
      (B.card : ℝ≥0∞) * ENNReal.ofReal m := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    obtain ⟨hρ0, hρS⟩ := hρ i hi
    have h'' : δ = 10 * (s * H) := by rw [hδ]; ring
    refine hshell (c i) _ _ (le_max_right _ _)
      (max_le (by linarith only [hδ0, ht]) (by linarith only [hρ0, ht, hδ0])) ?_ ?_
    · have h' : K * S = 6 * S + 10 * (s * S) := by rw [hK]; ring
      linarith only [h', h'', hρS, htH, hHS, hsS, hS]
    · have h := le_max_left (ρ i - δ) 0
      have h' : K' * H = H + 20 * (s * H) := by rw [hK']; ring
      linarith only [h, h', h'', htH]
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [show w * ((d : ℝ) * K ^ (d - 1) * K') * ((B.card : ℝ) + 1) * H * S ^ (d - 1) =
      m + (B.card : ℝ) * m by rw [hm]; ring,
    ENNReal.ofReal_add hm0 (mul_nonneg (Nat.cast_nonneg _) hm0),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end IsotropicDrift.UpdateCompetitor
