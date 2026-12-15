/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.Additive
public import IsotropicDrift.Foundations.Truncation.Multiplicative

/-!
# Additive and multiplicative truncation

The two truncation estimates share a single dimensional constant.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem truncation_bound_mono {C C' lam V D : ℝ} (hC : C ≤ C') (Λ : ℝ≥0)
    (hV : 0 ≤ V) (hD : 0 ≤ D) (d : ℕ) :
    C * Λ * (Real.sqrt lam)⁻¹ * V ^ (1 / (2 * (d : ℝ))) * D ≤
      C' * Λ * (Real.sqrt lam)⁻¹ * V ^ (1 / (2 * (d : ℝ))) * D :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC Λ.coe_nonneg)
        (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (Real.rpow_nonneg hV _))
    hD

open PDE PDE.Ch4Infra IsotropicDrift.Foundations.Truncation in
/-- **Lemma `l.truncation`** (Section 8). Part (i) bounds the essential supremum of
the additive solution on a domain without holes. Part (ii) bounds the logarithmic
oscillation of the positive multiplicative solution outside the compact holes, with
either prescribed boundary interval. The same dimensional bound serves both parts.
The nonnegative Sobolev constant is `Λ` and `fluxMagnitude` represents
`|σ⁻¹ᐟ² F|` for the symmetric part `σ` of `a`. -/
theorem l_truncation (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    (
      ∀ (U E Z : Set (Vec d)), IsOpen U → Bornology.IsBounded U →
        MeasurableSet E → MeasurableSet Z → Z ⊆ E → E ⊆ U →
      ∀ (a : Vec d → Mat d) (c lam : ℝ) (Λ : ℝ≥0), 0 < c → 0 < lam →
        AEMeasurable a (volume.restrict U) →
        (∃ B : ℝ, ∀ᵐ x ∂volume.restrict U, ∀ v,
          vecEuclideanNorm (matVecMul (a x) v) ≤ B * vecEuclideanNorm v) →
        (∀ᵐ x ∂volume.restrict U, ∀ v,
          c * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
        (∀ᵐ x ∂volume.restrict E, ∀ v,
          lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
        (∀ w : H10Function U,
          (eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict Z)).toReal ≤
            Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict E)).toReal) →
      ∀ (F : Vec d → Vec d), AEStronglyMeasurable F (volume.restrict U) →
        MemLp (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict U) →
        (∀ᵐ x ∂volume.restrict (U \ Z), F x = 0) →
      ∀ (u : H1Function U), IsWeakDivergenceFormH10SolutionOn a U u 0 F →
      ∀ M : ℝ, MemH10 U (fun x => max (u x - M) 0) →
        ∀ᵐ x ∂volume.restrict U, u x ≤ M +
          C * Λ * (Real.sqrt lam)⁻¹ * (volume Z).toReal ^ (1 / (2 * (d : ℝ))) *
            (eLpNorm (fun x => fluxMagnitude (a x) (F x)) (ENNReal.ofReal (2 * (d : ℝ)))
              (volume.restrict Z)).toReal) ∧
      ∀ (m : ℕ) (U : Set (Vec d)) (H : Fin m → Set (Vec d)),
        IsOpen U → Bornology.IsBounded U →
        (∃ x : Vec d, ∃ r > 0, U = euclideanBall x r ∨ U = centeredAxisCube x r) →
        (∀ j, IsCompact (H j)) → (∀ j, H j ⊆ U) →
        (Pairwise fun i j => Disjoint (H i) (H j)) →
      ∀ Z : Set (Vec d), MeasurableSet Z → Z ⊆ exterior U H →
      ∀ (a : Vec d → Mat d) (c lam : ℝ) (Λ : ℝ≥0), 0 < c → 0 < lam →
        AEMeasurable a (volume.restrict U) →
        (∃ B : ℝ, ∀ᵐ x ∂volume.restrict U, ∀ v,
          vecEuclideanNorm (matVecMul (a x) v) ≤ B * vecEuclideanNorm v) →
        (∀ᵐ x ∂volume.restrict U, ∀ v,
          c * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
        (∀ᵐ x ∂volume.restrict Z, ∀ v,
          lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
        (∀ w : H10Function U, IsConstantNearHoles U H w.toFun →
          (eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict Z)).toReal ≤
            Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict Z)).toReal) →
      ∀ (D : Vec d → Vec d), AEStronglyMeasurable D (volume.restrict U) →
        MemLp (fun x => vecEuclideanNorm (D x)) (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict U) →
        (∀ᵐ x ∂volume.restrict (exterior U H \ Z), D x = 0) →
      ∀ (h : H1Function U), ContinuousOn h.toFun U →
        (∃ hmin hmax : ℝ, 0 < hmin ∧ ∀ x ∈ U, hmin ≤ h x ∧ h x ≤ hmax) →
        IsWeakDivergenceFormH10SolutionOn a U h 0 (fun x => h x • D x) →
      ∀ I₀ : Set ℝ,
        ((ContinuousOn h.toFun (closure U) ∧ I₀ = boundaryLogInterval h.toFun U) ∨
          (MemH10 U (fun x => h x - 1) ∧ I₀ = {0})) →
        sSup ((Real.log ∘ h.toFun) '' exterior U H) -
          sInf ((Real.log ∘ h.toFun) '' exterior U H) ≤
          (volume (I₀ ∪ ⋃ j, boundaryLogInterval h.toFun (H j))).toReal +
            C * Λ * (Real.sqrt lam)⁻¹ * (volume Z).toReal ^ (1 / (2 * (d : ℝ))) *
              (eLpNorm (fun x => fluxMagnitude (a x) (D x)) (ENNReal.ofReal (2 * (d : ℝ)))
                (volume.restrict Z)).toReal := by
  obtain ⟨Ca, hCa, ha⟩ := additive d hd
  obtain ⟨Cm, _, hm⟩ := multiplicative d hd
  refine ⟨max Ca Cm, hCa.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro U E Z hU hUB hE hZ hZE hEU a c lam Λ hc hlam hmeas hbound hell hellE hSob
      F hFm hF hFzero u hsol M hM
    filter_upwards [ha U E Z hU hUB hE hZ hZE hEU a c lam Λ hc hlam hmeas hbound
      hell hellE hSob F hFm hF hFzero u hsol M hM] with x hx
    exact hx.trans (add_le_add_right
      (truncation_bound_mono (le_max_left _ _) Λ ENNReal.toReal_nonneg ENNReal.toReal_nonneg d) M)
  · intro m U H hU hUB hshape hH hHU hdisj Z hZ hZE a c lam Λ hc hlam hmeas hbound
      hell hellZ hSob D hDm hD hDzero h hcont hrange hsol I₀ hI₀
    refine (hm m U H hU hUB hshape hH hHU hdisj Z hZ hZE a c lam Λ hc hlam hmeas hbound
      hell hellZ hSob D hDm hD hDzero h hcont hrange hsol I₀ hI₀).trans
        (add_le_add_right
          (truncation_bound_mono (le_max_right _ _) Λ ENNReal.toReal_nonneg ENNReal.toReal_nonneg d) _)

end IsotropicDrift.Construction

end
