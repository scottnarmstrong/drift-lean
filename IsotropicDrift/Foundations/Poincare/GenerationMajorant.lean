/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.GenerationPacking

/-!
# Pointwise majorant of the decreasing-generation current

Section 4 of an earlier version, `e.annular.3` and the argument after `e.annular.9`, expand the
triangular current update. The coefficients are products of factors in
[0,1]. At a point of a double the ratio of the current weight to each
older correction weight is bounded by the corresponding weighted marker.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d N : ℕ} {ι : Type*} [Fintype ι]

/-- At each point, the largest current-to-correction weight ratio among
the younger generations whose supports contain the point. -/
@[expose] noncomputable def generationMarker
    (U : Fin N → Set (Vec d)) (ω : Fin N → ℝ≥0∞) (k : Fin N) (x : Vec d) : ℝ≥0∞ := by
  classical
  exact (Finset.univ.filter fun j => j < k ∧ x ∈ U j).sup fun j => ω j / ω k

/-- Pointwise majorant on a generation support, for the explicit triangular
expansion. The input coefficients are the products of intervening cutoffs. -/
theorem enorm_generationExpansion_le
    (U : Fin N → Set (Vec d)) (ω : Fin N → ℝ≥0∞)
    (hω0 : ∀ k, ω k ≠ 0) (hω1 : ∀ k, ω k ≤ 1)
    (date : ι → Fin N) (J : Vec d → Vec d) (w : ι → Vec d → Vec d)
    (j : Fin N) (x : Vec d) (hx : x ∈ U j)
    (c₀ : ℝ) (c : ι → ℝ) (hc₀ : |c₀| ≤ 1) (hc : ∀ i, |c i| ≤ 1) :
    ω j * ENNReal.ofReal (vecEuclideanNorm
        (c₀ • J x + ∑ i ∈ Finset.univ.filter (fun i => j < date i), c i • w i x)) ≤
      ENNReal.ofReal (vecEuclideanNorm (J x)) +
        ∑ i, generationMarker U ω (date i) x *
          (ω (date i) * ENNReal.ofReal (vecEuclideanNorm (w i x))) := by
  classical
  let s := Finset.univ.filter fun i => j < date i
  have hnorm : ∀ (t : Finset ι), vecEuclideanNorm (∑ i ∈ t, c i • w i x) ≤
      ∑ i ∈ t, |c i| * vecEuclideanNorm (w i x) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [vecEuclideanNorm, vecNormSq, vecDot]
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (vecEuclideanNorm_add_le _ _).trans
        (add_le_add (by rw [vecEuclideanNorm_smul]) ih)
  have hpoint (i : ι) (hi : i ∈ s) :
      ω j * ENNReal.ofReal (|c i| * vecEuclideanNorm (w i x)) ≤
        generationMarker U ω (date i) x *
          (ω (date i) * ENNReal.ofReal (vecEuclideanNorm (w i x))) := by
    have hratio : ω j / ω (date i) ≤ generationMarker U ω (date i) x := by
      unfold generationMarker
      refine Finset.le_sup (f := fun k => ω k / ω (date i)) ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, hx⟩
    have hωfin : ω (date i) ≠ ∞ := ((hω1 _).trans_lt ENNReal.one_lt_top).ne
    have hj : ω j ≤ generationMarker U ω (date i) x * ω (date i) := by
      have h := mul_le_mul_left hratio (ω (date i))
      rwa [ENNReal.div_mul_cancel (hω0 _) hωfin] at h
    have hci : ENNReal.ofReal (|c i| * vecEuclideanNorm (w i x)) ≤
        ENNReal.ofReal (vecEuclideanNorm (w i x)) := ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (hc i))
    rw [← mul_assoc]
    exact mul_le_mul' hj hci
  have hν₀ : ENNReal.ofReal (vecEuclideanNorm (c₀ • J x)) ≤
      ENNReal.ofReal (vecEuclideanNorm (J x)) := by
    rw [vecEuclideanNorm_smul]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) hc₀)
  change ω j * ENNReal.ofReal (vecEuclideanNorm (c₀ • J x + ∑ i ∈ s, c i • w i x)) ≤ _
  calc
    _ ≤ ω j * (ENNReal.ofReal (vecEuclideanNorm (c₀ • J x)) +
        ∑ i ∈ s, ENNReal.ofReal (|c i| * vecEuclideanNorm (w i x))) := by
      apply mul_le_mul_right
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (vecEuclideanNorm_nonneg _)),
        ← ENNReal.ofReal_add (vecEuclideanNorm_nonneg _) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (abs_nonneg _) (vecEuclideanNorm_nonneg _))]
      exact ENNReal.ofReal_le_ofReal ((vecEuclideanNorm_add_le _ _).trans (add_le_add_right (hnorm s) _))
    _ ≤ _ := by
      rw [mul_add, Finset.mul_sum]
      refine add_le_add ?_ ((Finset.sum_le_sum hpoint).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ s)))
      exact (mul_le_mul' (hω1 _) hν₀).trans_eq (one_mul _)

end IsotropicDrift.Foundations.Poincare
