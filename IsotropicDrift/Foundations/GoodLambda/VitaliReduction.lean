/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GoodLambda.MaximalLevel
import Mathlib.MeasureTheory.Covering.Vitali

/-! # Distribution inequality from the local density bound -/

public section

namespace IsotropicDrift.GoodLambda

open PDE MeasureTheory Set Metric
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The forcing maximal function of Section 8. -/
@[expose] noncomputable def forcingMaximal (U : Set (Vec d)) (H : Vec d → ℝ) (x : Vec d) : ℝ≥0∞ :=
  uncenteredBallMaximal (U.indicator (fun w => H w ^ 2)) x

private theorem preimage_hilbertBall (x : Vec d) (r : ℝ) :
    Internal.toHilbert ⁻¹' ball (Internal.toHilbert x) r = eBall x r := by
  ext y
  exact (show dist (Internal.toHilbert y) (Internal.toHilbert x) < r ↔
    vecEuclideanNorm (y - x) < r by rw [dist_toHilbert_eq])

private theorem eBall_subset_of_infDist_compl {U : Set (Vec d)} (z : Vec d) :
    eBall z (roundInfDist z Uᶜ) ⊆ U := by
  intro w hw
  by_contra hn
  have hd : roundInfDist z Uᶜ ≤ vecEuclideanNorm (w - z) := by
    rw [vecEuclideanNorm_sub_comm w z, ← dist_toHilbert_eq]
    exact infDist_le_dist_of_mem (mem_image_of_mem _ hn)
  exact (not_lt_of_ge hd) hw

private theorem roundInfDist_compl_pos {U : Set (Vec d)} (hU : IsOpen U)
    (hUc : Uᶜ.Nonempty) {z : Vec d} (hz : z ∈ U) :
    0 < roundInfDist z Uᶜ := by
  have hc : IsClosed (Internal.toHilbert '' Uᶜ) :=
    Internal.toHilbert.toHomeomorph.isClosedMap _ hU.isClosed_compl
  apply (hc.notMem_iff_infDist_pos (hUc.image _)).mp
  rintro ⟨w, hw, heq⟩
  exact hw (Internal.toHilbert.injective heq ▸ hz)

private theorem exists_disjoint_eBalls {T : Set (Vec d)} {r : Vec d → ℝ}
    (hr : ∀ z ∈ T, 0 < r z) {L : ℝ} (hL : ∀ z ∈ T, r z ≤ L) :
    ∃ J ⊆ T, J.Countable ∧ J.PairwiseDisjoint (fun z => eBall z (r z)) ∧
      T ⊆ ⋃ z ∈ J, eBall z (5 * r z) := by
  obtain ⟨J, hJT, hdis, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    T (Internal.toHilbert : Vec d → HilbertVec d) r L hL 5 (by norm_num)
  have hd : J.PairwiseDisjoint (fun z => eBall z (r z)) := by
    intro x hx y hy hxy
    change Disjoint (eBall x (r x)) (eBall y (r y))
    rw [← preimage_hilbertBall x (r x), ← preimage_hilbertBall y (r y)]
    exact (hdis hx hy hxy).preimage _
  have hm (z : Vec d) (hz : z ∈ J) : (eBall z (r z)).Nonempty := by
    refine ⟨z, ?_⟩
    rw [← preimage_hilbertBall z (r z)]
    exact mem_ball_self (hr z (hJT hz))
  refine ⟨J, hJT, hd.countable_of_isOpen (fun z _ => isOpen_eBall z (r z)) hm, hd, ?_⟩
  intro z hz
  obtain ⟨w, hw, hzw⟩ := hcover z hz
  refine mem_iUnion₂.mpr ⟨w, hw, ?_⟩
  rw [← preimage_hilbertBall w (5 * r w)]
  exact hzw (mem_ball_self (hr z hz))

private theorem local_coefficient_dilate (A : ℝ≥0) (hA : 0 < A) (z : Vec d)
    {r : ℝ} (hr : 0 < r) :
    (4 * ENNReal.ofReal ((5 : ℝ) ^ d) * (A : ℝ≥0∞) ^ (2 * d))⁻¹ *
        volume (eBall z (5 * r)) =
      (4 * (A : ℝ≥0∞) ^ (2 * d))⁻¹ * volume (eBall z r) := by
  let c := ENNReal.ofReal ((5 : ℝ) ^ d)
  let a := 4 * (A : ℝ≥0∞) ^ (2 * d)
  have hC : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hA₁ : a ≠ 0 := by
    dsimp [a]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hA.ne'))
  rw [volume_eBall_dilate z z hr (by norm_num)]
  change (4 * c * (A : ℝ≥0∞) ^ (2 * d))⁻¹ * (c * volume (eBall z r)) =
    a⁻¹ * volume (eBall z r)
  rw [show 4 * c * (A : ℝ≥0∞) ^ (2 * d) = a * c by dsimp [a]; ac_rfl,
    ENNReal.mul_inv (Or.inl hA₁) (Or.inr hC)]
  calc
    _ = a⁻¹ * (c⁻¹ * c) * volume (eBall z r) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hC ENNReal.ofReal_ne_top, mul_one]

private theorem measure_le_of_disjoint_cover
    {T W P : Set (Vec d)} {r : Vec d → ℝ} {K : ℝ≥0∞} {L : ℝ}
    (hr : ∀ z ∈ T, 0 < r z) (hmax : ∀ z ∈ T, r z ≤ L) (hTW : T ⊆ W)
    (hP : ∀ z ∈ T, eBall z (r z) ⊆ P)
    (hlocal : ∀ z ∈ T, volume (eBall z (5 * r z) ∩ W) ≤ K * volume (eBall z (r z))) :
    volume T ≤ K * volume P := by
  obtain ⟨J, hJT, hcount, hdis, hcover⟩ := exists_disjoint_eBalls hr hmax
  have : Countable J := hcount.to_subtype
  have htCover : T ⊆ ⋃ z : J, eBall (z : Vec d) (5 * r z) ∩ W := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hxz, hTW hx⟩
  calc
    volume T ≤ ∑' z : J, volume (eBall (z : Vec d) (5 * r z) ∩ W) :=
      (measure_mono htCover).trans (measure_iUnion_le _)
    _ ≤ ∑' z : J, K * volume (eBall (z : Vec d) (r z)) := by
      exact ENNReal.tsum_le_tsum fun z => hlocal z (hJT z.property)
    _ = K * volume (⋃ z : J, eBall (z : Vec d) (r z)) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion (hdis.subtype _ _)
        (fun z : J => (isOpen_eBall (z : Vec d) (r z)).measurableSet)]
    _ ≤ K * volume P :=
      mul_le_mul_right (measure_mono (iUnion_subset fun z : J => hP z (hJT z.property))) _

/-- Vitali reduction from `e.grad.local` to `e.grad.dist`,
Section 8. Here `r z` is the distance to the low superlevel's
complement. The local hypothesis uses its fivefold dilate. -/
theorem gradient_distribution_of_local
    (f : Vec d → Vec d) (l : Vec d → ℝ≥0) (H : Vec d → ℝ)
    (hf : Integrable (fun x => vecNormSq (f x)) volume)
    (hl : ∀ x y, |(l x : ℝ) - l y| ≤ vecEuclideanNorm (x - y) / 8)
    {y : Vec d} {R : ℝ} (hR : 0 < R)
    (hfzero : f =ᵐ[volume.restrict (eBall y (2 * R))ᶜ] 0)
    {sigma sigma' : ℝ} (_hleft : 3 / 2 ≤ sigma) (hs : sigma < sigma') (hright : sigma' ≤ 2)
    (A lam gamma : ℝ≥0) (hA : (3 : ℝ) ^ d < A) (_hgamma : gamma ∈ Ioc 0 1)
    (hlam : gradientLevel d sigma sigma' (ballEnergy f y (2 * R)) ≤ (lam : ℝ≥0∞)) :
    let N := truncatedBallMaximal f l
    let M := forcingMaximal (eBall y (2 * R)) H
    let V := {x | (lam : ℝ≥0∞) < N x}
    let W := {x | (A : ℝ≥0∞) * lam < N x}
    let r := fun z => roundInfDist z Vᶜ
    (∀ z ∈ eBall y (sigma * R), z ∈ W → M z ≤ (gamma : ℝ≥0∞) * lam →
      volume (eBall z (5 * r z) ∩ W) ≤
        (4 * ENNReal.ofReal ((5 : ℝ) ^ d) * (A : ℝ≥0∞) ^ (2 * d))⁻¹ *
          volume (eBall z (5 * r z))) →
    volume (eBall y (sigma * R) ∩ W) ≤
      (4 * (A : ℝ≥0∞) ^ (2 * d))⁻¹ * volume (eBall y (sigma' * R) ∩ V) +
        volume (eBall y (2 * R) ∩ {x | (gamma : ℝ≥0∞) * lam < M x}) := by
  classical
  dsimp only
  intro hlocal
  let N := truncatedBallMaximal f l
  let V := {x | (lam : ℝ≥0∞) < N x}
  let W := {x | (A : ℝ≥0∞) * lam < N x}
  let M := forcingMaximal (eBall y (2 * R)) H
  let T := {z ∈ eBall y (sigma * R) ∩ W | M z ≤ (gamma : ℝ≥0∞) * lam}
  let r := fun z => roundInfDist z Vᶜ
  let L := (sigma' - sigma) * R / 100
  let K := (4 * (A : ℝ≥0∞) ^ (2 * d))⁻¹
  change (∀ z ∈ eBall y (sigma * R), z ∈ W → M z ≤ (gamma : ℝ≥0∞) * lam →
    volume (eBall z (5 * r z) ∩ W) ≤
      (4 * ENNReal.ofReal ((5 : ℝ) ^ d) * (A : ℝ≥0∞) ^ (2 * d))⁻¹ *
        volume (eBall z (5 * r z))) at hlocal
  change volume (eBall y (sigma * R) ∩ W) ≤
    K * volume (eBall y (sigma' * R) ∩ V) +
      volume (eBall y (2 * R) ∩ {x | (gamma : ℝ≥0∞) * lam < M x})
  have hA₁ : 1 ≤ A := by
    have h := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := d)).trans hA.le
    exact_mod_cast h
  have hA₀ : 0 < A := zero_lt_one.trans_le hA₁
  have hWV : W ⊆ V := by
    intro z hz
    have h : (1 : ℝ≥0∞) ≤ (A : ℝ≥0∞) := by exact_mod_cast hA₁
    have hmul : (lam : ℝ≥0∞) ≤ (A : ℝ≥0∞) * lam := by
      simpa only [one_mul] using (mul_le_mul_left h (lam : ℝ≥0∞))
    exact hmul.trans_lt hz
  have hV : IsOpen V := isOpen_truncatedBallMaximal_gt f l hl lam
  have hnosub (z : Vec d) : ¬ eBall z L ⊆ V :=
    not_subset_truncatedBallMaximal_gt f l hf hR hfzero hs lam hlam z
  have hVc : Vᶜ.Nonempty := by
    obtain ⟨z, _, hz⟩ := not_subset.mp (hnosub y)
    exact ⟨z, hz⟩
  have hrpos (z : Vec d) (hz : z ∈ T) : 0 < r z :=
    roundInfDist_compl_pos hV hVc (hWV hz.1.2)
  have hBsub (z : Vec d) : eBall z (r z) ⊆ V := eBall_subset_of_infDist_compl z
  have hrmax (z : Vec d) (_hz : z ∈ T) : r z ≤ L := by
    by_contra! hr
    apply hnosub z
    exact (fun _ hw => hBsub z ((show vecEuclideanNorm (_ - z) < L from hw).trans hr))
  have hsubBig (z : Vec d) (hz : z ∈ T) :
      eBall z (r z) ⊆ eBall y (sigma' * R) ∩ V := by
    refine subset_inter ?_ (hBsub z)
    apply eBall_subset_of_norm_add_le
    have hzy : vecEuclideanNorm (z - y) < sigma * R := hz.1.1
    have hLR : L ≤ (sigma' - sigma) * R := by
      dsimp [L]
      linarith only [mul_pos (sub_pos.mpr hs) hR]
    linarith only [hzy, (hrmax z hz).trans hLR, sub_mul sigma' sigma R]
  have htMeasure : volume T ≤ K * volume (eBall y (sigma' * R) ∩ V) := by
    apply measure_le_of_disjoint_cover hrpos hrmax (fun z hz => hz.1.2) hsubBig
    intro z hz
    exact (hlocal z hz.1.1 hz.1.2 hz.2).trans_eq
      (local_coefficient_dilate A hA₀ z (hrpos z hz))
  have hsplit : eBall y (sigma * R) ∩ W ⊆
      T ∪ (eBall y (2 * R) ∩ {x | (gamma : ℝ≥0∞) * lam < M x}) := by
    intro z hz
    rcases le_or_gt (M z) ((gamma : ℝ≥0∞) * lam) with h | h
    · exact Or.inl ⟨hz, h⟩
    · have hzy : vecEuclideanNorm (z - y) < sigma * R := hz.1
      exact Or.inr ⟨hzy.trans_le (mul_le_mul_of_nonneg_right (hs.le.trans hright) hR.le), h⟩
  exact ((measure_mono hsplit).trans (measure_union_le _ _)).trans (add_le_add_left htMeasure _)

end IsotropicDrift.GoodLambda
