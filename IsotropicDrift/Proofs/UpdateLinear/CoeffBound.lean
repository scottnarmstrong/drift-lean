/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Realization
public import PDEFoundation.Ambient.CoefficientField

/-!
# The coefficient `a_n = ρ_n a - h_n` is measurable with bounded entries on bounded sets
(Section 11: "`a_n` is locally bounded")
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The entries of an elliptic matrix are bounded by the ellipticity ratio. -/
theorem abs_entry_le_of_isElliptic {Λ : ℝ} {A : Mat d} (hA : IsEllipticMatrix 1 Λ A) (i j : Fin d) :
    |A i j| ≤ Λ := by
  have h1 := vecNormSq_matVecMul_le_of_isEllipticMatrix hA (basisVec j)
  have hΛ : 0 ≤ Λ := zero_le_one.trans hA.2.1
  have h2 : matVecMul A (basisVec j) i = A i j := by
    simp only [matVecMul, basisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have h3 : (matVecMul A (basisVec j) i) ^ 2 ≤ vecNormSq (matVecMul A (basisVec j)) := by
    rw [vecNormSq_eq_sum_sq]
    exact Finset.single_le_sum (f := fun k => (matVecMul A (basisVec j) k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 : vecNormSq (basisVec j) = 1 := vecNormSq_basisVec j
  rw [h4, mul_one] at h1
  rw [h2] at h3
  exact abs_le_of_sq_le_sq' (h3.trans h1) hΛ |> fun h => abs_le.mpr h

/-- The gauged coefficient of a continuous field pair is measurable, with bounded entries a.e. on
every bounded set. -/
theorem coeff_measurable_bounded {Λ : ℝ} (hΛ : 1 ≤ Λ) {ω : Realization d}
    (hω : InRealizationSpace Λ ω) {F : FieldPair d} (hF : F.IsRepresentative)
    {S : Set (Vec d)} (hS : Bornology.IsBounded S) :
    (∀ i j, AEStronglyMeasurable (fun x => gaugedCoeff ω.a F.rho F.h x i j) volume) ∧
      ∃ M : ℝ, ∀ᵐ x ∂volume, x ∈ S → ∀ i j, |gaugedCoeff ω.a F.rho F.h x i j| ≤ M := by
  refine ⟨?_, ?_⟩
  · intro i j
    have ha : AEStronglyMeasurable (fun x => ω.a x i j) volume :=
      (continuous_apply j).comp_aestronglyMeasurable
        ((continuous_apply i).comp_aestronglyMeasurable hω.1)
    have hh : Continuous fun x => F.h x i j :=
      (continuous_apply j).comp ((continuous_apply i).comp hF.2.1)
    have : (fun x => gaugedCoeff ω.a F.rho F.h x i j) =
        fun x => F.rho x * ω.a x i j - F.h x i j := by
      funext x
      simp only [gaugedCoeff, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [this]
    exact (hF.1.aestronglyMeasurable.mul ha).sub hh.aestronglyMeasurable
  · have hK : IsCompact (closure S) := hS.isCompact_closure
    obtain ⟨Mρ, hMρ⟩ := hK.exists_bound_of_continuousOn hF.1.continuousOn
    have hh : ∀ i j, ∃ M : ℝ, ∀ x ∈ closure S, |F.h x i j| ≤ M := fun i j => by
      have hc : Continuous fun x => F.h x i j :=
        (continuous_apply j).comp ((continuous_apply i).comp hF.2.1)
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
      exact ⟨M, fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx⟩
    choose Mh hMh using hh
    refine ⟨|Mρ| * Λ + ∑ i, ∑ j, |Mh i j|, ?_⟩
    filter_upwards [hω.2.1] with x hx hxS i j
    have hell : IsEllipticMatrix 1 Λ (ω.a x) :=
      ⟨zero_lt_one, hΛ, fun ξ => by rw [one_mul]; exact (hx ξ).1, fun ξ => (hx ξ).2⟩
    have hxK : x ∈ closure S := subset_closure hxS
    have e1 : |F.rho x * ω.a x i j| ≤ |Mρ| * Λ := by
      rw [abs_mul]
      refine mul_le_mul ?_ (abs_entry_le_of_isElliptic hell i j) (abs_nonneg _) (abs_nonneg _)
      have := hMρ x hxK
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self Mρ)
    have e2 : |F.h x i j| ≤ ∑ i, ∑ j, |Mh i j| := by
      refine (hMh i j x hxK).trans ((le_abs_self _).trans ?_)
      refine (Finset.single_le_sum (f := fun j => |Mh i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum (f := fun i => ∑ j, |Mh i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    change |(F.rho x • ω.a x - F.h x) i j| ≤ _
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (abs_sub _ _).trans (add_le_add e1 e2)

end IsotropicDrift.Construction

end
