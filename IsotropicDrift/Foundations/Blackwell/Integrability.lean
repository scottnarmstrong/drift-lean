/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Measurability and integrability of the components of a realization (Section 6)

Every component of a realization is a.e. measurable; the drifts `b_k` are integrable on bounded
sets, and so are the entries of `a` when `Λ > 0`, since ellipticity then bounds them by `Λ`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {Lam : ℝ}

/-- The components of `b_k` agree a.e. with measurable functions on `ℝ^d`. -/
theorem aemeasurable_realization_b (ω : RealSpace d Lam) (k : ℕ) (i : Fin d) :
    AEMeasurable (fun x => ω.1.b k x i) volume := by
  have h : AEMeasurable (fun x => ω.1.b k x i)
      (volume.restrict (⋃ n : ℕ, Metric.closedBall (0 : PDE.Vec d) n)) :=
    AEMeasurable.iUnion fun n =>
      (ω.2.2.2 k _ (isCompact_closedBall _ _) i).aestronglyMeasurable.aemeasurable
  rwa [Metric.iUnion_closedBall_nat, Measure.restrict_univ] at h

/-- The entries of `a` agree a.e. with measurable functions on `ℝ^d`. -/
theorem aemeasurable_realization_a (ω : RealSpace d Lam) (i j : Fin d) :
    AEMeasurable (fun x => ω.1.a x i j) volume :=
  ((continuous_id.matrix_elem i j).comp_aestronglyMeasurable ω.2.1).aemeasurable

/-- The components of `b_k` are integrable on bounded sets. -/
theorem integrableOn_realization_b (ω : RealSpace d Lam) (k : ℕ) (i : Fin d)
    {E : Set (PDE.Vec d)} (hE : Bornology.IsBounded E) :
    IntegrableOn (fun x => ω.1.b k x i) E volume := by
  have hK : IsCompact (closure E) := hE.isCompact_closure
  have h := ω.2.2.2 k (closure E) hK i
  have : IsFiniteMeasure (volume.restrict (closure E)) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have h1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by have := i.pos; omega)
  exact IntegrableOn.mono_set (h.integrable h1) subset_closure

/-- For `Λ > 0` the ellipticity condition bounds every entry of the matrix. -/
private theorem blackwell_entry_bound (hLam : 0 < Lam) (A : PDE.Mat d)
    (hA : ∀ ξ : PDE.Vec d, PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul A ξ) ∧
      Lam⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul A⁻¹ ξ)) (i j : Fin d) :
    |A i j| ≤ Lam := by
  have hmul : ∀ ξ : PDE.Vec d, PDE.matVecMul A ξ = A.mulVec ξ := fun ξ => rfl
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 := (hA v).1
    rw [hmul, hAv] at h1
    have h2 : PDE.vecNormSq v ≤ 0 := by
      simpa [PDE.vecDot] using h1
    have h3 : ∑ k, v k * v k = 0 := le_antisymm h2 (PDE.vecNormSq_nonneg v)
    refine hv (funext fun k => ?_)
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (v k)).mp h3 k
        (Finset.mem_univ k))
  set η : PDE.Vec d := A.mulVec (Pi.single j 1) with hη
  have hinv : PDE.matVecMul A⁻¹ η = Pi.single j 1 := by
    change A⁻¹.mulVec η = _
    rw [hη, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hcol : ∀ k, η k = A k j := fun k => by
    rw [hη, Matrix.mulVec_single_one]
    rfl
  have h2 := (hA η).2
  rw [hinv] at h2
  have h3 : PDE.vecDot η (Pi.single j 1) = A j j := by
    unfold PDE.vecDot
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, mul_one, hcol]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  rw [h3] at h2
  have h4 : PDE.vecNormSq η ≤ Lam * A j j := by
    have := mul_le_mul_of_nonneg_left h2 hLam.le
    rwa [← mul_assoc, mul_inv_cancel₀ hLam.ne', one_mul] at this
  have h5 : ∀ k, A k j * A k j ≤ PDE.vecNormSq η := fun k => by
    rw [← hcol k]
    exact Finset.single_le_sum (fun l _ => mul_self_nonneg (η l)) (Finset.mem_univ k)
  have h6 : A j j ≤ Lam := by
    by_contra h
    rw [not_le] at h
    have h7 : Lam * A j j < A j j * A j j :=
      mul_lt_mul_of_pos_right h (hLam.trans h)
    exact absurd ((h5 j).trans h4) (not_le.mpr h7)
  have h8 : A i j * A i j ≤ Lam * Lam :=
    (h5 i).trans (h4.trans (mul_le_mul_of_nonneg_left h6 hLam.le))
  exact abs_le_of_sq_le_sq (by rw [sq, sq]; exact h8) hLam.le

/-- For `Λ > 0` the entries of `a` are integrable on bounded sets. -/
theorem integrableOn_realization_a (hLam : 0 < Lam) (ω : RealSpace d Lam) (i j : Fin d)
    {E : Set (PDE.Vec d)} (hE : Bornology.IsBounded E) :
    IntegrableOn (fun x => ω.1.a x i j) E volume := by
  refine IntegrableOn.of_bound hE.measure_lt_top
    (aemeasurable_realization_a ω i j).aestronglyMeasurable.restrict Lam ?_
  refine ae_restrict_of_ae (ω.2.2.1.mono fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact blackwell_entry_bound hLam _ hx i j

end IsotropicDrift.Construction

end
