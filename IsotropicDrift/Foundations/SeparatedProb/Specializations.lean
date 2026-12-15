/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SeparatedProb.Counting
public import IsotropicDrift.Foundations.SeparatedProb.Generating
public import IsotropicDrift.Foundations.SeparatedProb.ScaleBounds
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators

/-! # Applying the numerical and generating estimates to lattice windows -/

public section

open MeasureTheory

namespace IsotropicDrift.SeparatedProb

variable {d : ℕ} {Ω : Type*}

private theorem count_bounds (A : Finset (Fin d → ℤ)) (r : ℝ)
    (F : (Fin d → ℤ) → Set Ω) (k : ℕ) (ω : Ω) :
    0 ≤ separatedSubsetCount A r F k ω ∧
      separatedSubsetCount A r F k ω ≤ (A.powersetCard k).card := by
  classical
  rw [separatedSubsetCount]
  have hn (w : Fin d → ℤ) : 0 ≤ (F w).indicator (fun _ => (1 : ℝ)) ω :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hu (w : Fin d → ℤ) : (F w).indicator (fun _ => (1 : ℝ)) ω ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) _
  let T := (A.powersetCard k).filter (fun (B : Finset (Fin d → ℤ)) => (B : Set (Fin d → ℤ)).Pairwise
    (fun w v => 64 * r ≤ dist (latticePoint w) (latticePoint v)))
  change (0 ≤ ∑ B ∈ T, ∏ w ∈ B, (F w).indicator (fun _ => (1 : ℝ)) ω) ∧
    (∑ B ∈ T, ∏ w ∈ B, (F w).indicator (fun _ => (1 : ℝ)) ω) ≤ _
  refine ⟨Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg fun w _ => hn w), ?_⟩
  calc
    _ ≤ ∑ _ ∈ T, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.prod_le_one₀ (fun w _ => hn w) (fun w _ => hu w)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

private theorem count_zero_of_card_lt (A : Finset (Fin d → ℤ)) (r : ℝ)
    (F : (Fin d → ℤ) → Set Ω) {k : ℕ} (hk : A.card < k) (ω : Ω) :
    separatedSubsetCount A r F k ω = 0 := by
  rw [separatedSubsetCount, Finset.powersetCard_eq_empty.mpr hk, Finset.filter_empty, Finset.sum_empty]

/-- The generating series for the counts in Section 14. -/
theorem expected_count_generating [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {lam η α : ℝ}
    (henv : IsRandomEnvironment a bs) (hscale : ScaleDecomposition P lam η α a bs)
    (A : Finset (Fin d → ℤ)) (m : ℕ) (r q v : ℝ)
    (hr : (3 : ℝ) ^ m < 4 * r) (hv : 0 ≤ v) (F : (Fin d → ℤ) → Set Ω)
    (hF : ∀ w ∈ A, MeasurableSet[fieldSigma a bs m (cube (latticePoint w) (60 * r))] (F w))
    (hq : ∀ w ∈ A, P.real (F w) ≤ q) :
    (∫ ω, separatedGenerating A.card v (separatedSubsetCount A r F) ω ∂P) ≤
      Real.exp (v * (A.card * q)) - 1 := by
  have h := fun k => expected_separated_subsets henv hscale A m r q k hr F hF hq
  apply expected_separated_generating _ _ _ _ hv _ _ (fun k => (h k).2)
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    · obtain ⟨w, hw⟩ := hA
      exact mul_nonneg (Nat.cast_nonneg _) (measureReal_nonneg.trans (hq w hw))
  · intro k
    refine (integrable_const ((A.powersetCard k).card : ℝ)).mono'
      (h k).1.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (count_bounds A r F k ω).1]
    exact (count_bounds A r F k ω).2

/-- The witness bound of Section 14 for the actual count, with no
restriction on R other than the printed positive-degree and binomial conditions. -/
theorem count_generating_ge_pow (A : Finset (Fin d → ℤ)) (r v : ℝ)
    (F : (Fin d → ℤ) → Set Ω) (ω : Ω) (R : ℕ) (hv : 0 ≤ v)
    (hR : 1 ≤ R) (hX : ∀ k, (R.choose k : ℝ) ≤ separatedSubsetCount A r F k ω) :
    v ^ R ≤ separatedGenerating A.card v (separatedSubsetCount A r F) ω := by
  have hcard : R ≤ A.card := by
    by_contra! hlt
    have h := hX R
    rw [count_zero_of_card_lt A r F hlt, Nat.choose_self, Nat.cast_one] at h
    exact (not_le_of_gt zero_lt_one) h
  exact separated_generating_ge_pow A.card R v (separatedSubsetCount A r F) ω hv hR hcard hX

private theorem lattice_card_le {R : ℕ} (hR : 0 < R) (z : Fin d → ℤ)
    (A : Finset (Fin d → ℤ))
    (hA : ∀ w ∈ A, latticePoint w ∈ cube (latticePoint z) (61 * (R : ℝ))) :
    (A.card : ℝ) ≤ (62 * (R : ℝ)) ^ d := by
  let B := Fintype.piFinset fun i : Fin d =>
    Finset.Ioo (z i - 31 * (R : ℤ)) (z i + 31 * (R : ℤ))
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hs : A ⊆ B := by
    intro w hw
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := hA w hw i (Set.mem_univ i)
    change (z i : ℝ) - (61 * (R : ℝ)) / 2 < (w i : ℝ) ∧
      (w i : ℝ) < (z i : ℝ) + (61 * (R : ℝ)) / 2 at hi
    apply Finset.mem_Ioo.mpr
    have hl : (z i : ℝ) - 31 * (R : ℝ) < (w i : ℝ) := by linarith only [hi.1, hR']
    have hu : (w i : ℝ) < (z i : ℝ) + 31 * (R : ℝ) := by linarith only [hi.2, hR']
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have hB : B.card ≤ (62 * R) ^ d := by
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _ : Fin d, 62 * R := by
        apply Finset.prod_le_prod
        intro i _
        rw [Int.card_Ioo]
        omega
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast (Finset.card_le_card hs).trans hB

/-- The separated intensity bound with the geometric premise of Section 14. -/
theorem separated_intensity_in_cube {K : DimensionalConstants d} {α : ℝ}
    (C : ℝ) (hC : 0 ≤ C) (hd : 3 ≤ d) (hα : 1 < α)
    (hD : 1 + 2.33 * d ≤ (K.upsilon α : ℝ) * K.delta1 α / 8) :
    ∃ M : ℕ, ∀ (S : ScaleParameters K α), M ≤ S.mBase → ∀ (u h : ℕ),
      h < u → u - 9 ≤ h → ∀ (z : Fin d → ℤ) (A : Finset (Fin d → ℤ)),
      (∀ w ∈ A, latticePoint w ∈ cube (latticePoint z) (61 * S.r u)) →
      (A.card : ℝ) * (Real.exp (-(S.m h : ℝ) ^ 2) +
        C * (2 : ℝ) ^ K.upsilon α * S.r h ^ ((d : ℝ) - K.upsilon α * K.delta1 α)) ≤
      S.r h ^ (-(7 * ((K.upsilon α : ℝ) * K.delta1 α)) / 8) := by
  obtain ⟨M, H⟩ := separated_intensity_bound C hC hd hα hD
  refine ⟨M, fun S hM u h hhu h9 z A hA => H S hM u h A.card hhu h9 ?_⟩
  have hR : 0 < (3 : ℕ) ^ S.m u := by positivity
  simpa only [Nat.cast_pow, Nat.cast_ofNat, ScaleParameters.r] using
    (lattice_card_le hR z A (by simpa only [Nat.cast_pow, Nat.cast_ofNat, ScaleParameters.r] using hA))

/-- The small-argument estimate in Section 14 after the scale
comparison on v. -/
theorem generating_contact_tail (D r v a L : ℝ) (hr : 0 < r)
    (_hv : 0 ≤ v) (ha : 0 ≤ a) (hv' : v ≤ r ^ (D / 8)) (ha' : a ≤ r ^ (-(7 * D) / 8))
    (hsmall : r ^ (-(3 * D) / 4) ≤ 1 / 2)
    (hL : L ≤ Real.exp (v * a) - 1) :
    L ≤ 2 * r ^ (-(3 * D) / 4) := by
  let x := r ^ (-(3 * D) / 4)
  have hx : 0 ≤ x := Real.rpow_nonneg hr.le _
  have hprod : v * a ≤ x := by
    refine (mul_le_mul hv' ha' ha (Real.rpow_nonneg hr.le _)).trans_eq ?_
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hx1 : x < 1 := hsmall.trans_lt (by norm_num)
  have hex := Real.exp_bound_div_one_sub_of_interval hx hx1
  have hfrac : 1 / (1 - x) ≤ 1 + 2 * x := by
    apply (div_le_iff₀ (sub_pos.mpr hx1)).mpr
    have hb := mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith only [hsmall])
    nlinarith only [hb]
  have hm := (Real.exp_le_exp.mpr hprod).trans (hex.trans hfrac)
  linarith only [hL, hm]

end IsotropicDrift.SeparatedProb
end
