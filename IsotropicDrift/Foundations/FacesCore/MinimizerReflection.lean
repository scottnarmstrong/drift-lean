/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.FacesCore.ReflectionEquation
public import IsotropicDrift.Foundations.CoarseGrained.EnergyForm
public import IsotropicDrift.Frozen.Defs.VecPair
import IsotropicDrift.Foundations.CoarseGrainedMore.Potentials
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.H1.MeanEnergyOperator

/-!
# Normalized minimizing potentials and their reflected solution

The normalizing trace in Section 8 and the construction of
`U` in the paper.
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

/-- Choose the representative of the second minimizing potential so that
the difference from the trial boundary value has exactly zero trace. -/
theorem exists_faceNormalizedMinimizer {y : Vec d} {h : ℝ} (hh : 0 < h)
    {a : Vec d → Mat d} {μ M : ℝ} (ha : EllipticOn (cube y h) a μ M)
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : IsCoarseGrained (cube y h) a A)
    (p q : Vec d) (w : H1Function (cube y h)) (φ : H10Function (cube y h))
    (hw : ∀ x, w.grad x = p + φ.grad x) :
    let Q := cube y h
    ∃ (ψ : H10Function Q) (g : Vec d → Vec d), IsSolenoidalZero Q g ∧
      (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) =
        (⨍ x in Q, (1 / 2 : ℝ) *
          (vec2 (p + ψ.grad x) (q + g x) ⬝ᵥ (blockMatrix (a x) *ᵥ vec2 (p + ψ.grad x) (q + g x)))) ∧
      ∃ (u v : H1Function Q) (η : H10Function Q),
        (∀ᵐ x ∂volumeOn Q, p + ψ.grad x = u.grad x + v.grad x) ∧
        (∀ᵐ x ∂volumeOn Q, q + g x = a x *ᵥ u.grad x - (a x)ᵀ *ᵥ v.grad x) ∧
        (∀ ζ : H10Function Q, ∫ x in Q, vecDot (a x *ᵥ u.grad x) (ζ.grad x) = 0) ∧
        (∀ ζ : H10Function Q, ∫ x in Q, vecDot ((a x)ᵀ *ᵥ v.grad x) (ζ.grad x) = 0) ∧
        (∀ x, u x + v x - w x = η x) ∧
        (∀ x, u.grad x + v.grad x - w.grad x = η.grad x) := by
  have hQ := PoincareForms.isOpenBoundedConvexDomain_cube y h
  have hb : Bornology.IsBounded (cube y h) := by
    rw [PoincareForms.cube_eq_metric_ball y hh]
    exact Metric.isBounded_ball
  have hn := nonempty_of_mem (PoincareForms.center_mem_cube y hh)
  obtain ⟨ψ, g, hg, he, u, v, huv, hflux, hu, hv, _⟩ :=
    coarseGrained_minimizer_potentials hQ.1 hb hQ.2.2 hn ha hA p q
  obtain ⟨η, hη⟩ := exists_h10_sub ψ φ
  have hηg (x : Vec d) : η.grad x = ψ.grad x - φ.grad x := by
    rw [hη]
    rfl
  have h : ∀ᵐ x ∂volumeOn (cube y h), u.grad x + v.grad x = w.grad x + η.grad x := huv.mono fun x hx => by
    rw [← hx, hw, hηg]
    abel
  obtain ⟨v', hv', hval, hgr⟩ := exists_normalized_faces_potential u v w η h
  refine ⟨ψ, g, hg, he, u, v', η, ?_, ?_, hu, ?_, hval, hgr⟩
  · filter_upwards [huv, hv'] with x hx hy
    exact hx.trans (congrArg (u.grad x + ·) hy.symm)
  · filter_upwards [hflux, hv'] with x hx hy
    rw [hy]
    exact hx
  · intro ζ
    rw [← hv ζ]
    apply integral_congr_ae
    filter_upwards [hv'] with x hx
    rw [hx]

private theorem isSolenoidalZero_sub {Q : Set (Vec d)} {F G : Vec d → Vec d}
    (hF : IsSolenoidalZero Q F) (hG : IsSolenoidalZero Q G) :
    IsSolenoidalZero Q (fun x => F x - G x) := by
  refine ⟨fun i => (hF.1 i).sub (hG.1 i), ?_⟩
  intro ψ
  have h (x : Vec d) : vecDot (F x - G x) (ψ.grad x) =
      vecDot (F x) (ψ.grad x) - vecDot (G x) (ψ.grad x) := sub_dotProduct _ _ _
  simp_rw [h]
  rw [integral_sub (integrableOn_vecDot_of_memVectorL2On hF.1 ψ.gradMemL2)
    (integrableOn_vecDot_of_memVectorL2On hG.1 ψ.gradMemL2), hF.2, hG.2, sub_zero]

/-- Equations on `Q` and the common trial trace give the Sobolev solution
on `3Q` with the gradient specified in Section 8. -/
theorem exists_faceReflectedMinimizerSolution (hd : 0 < d) {y : Vec d} {h : ℝ} (hh : 0 < h)
    {a : Vec d → Mat d} {μ M : ℝ} (ha : EllipticOn (cube y h) a μ M)
    (u v w : H1Function (cube y h)) (η : H10Function (cube y h))
    (hη : ∀ x, u.grad x + v.grad x - w.grad x = η.grad x)
    (hu : ∀ ψ : H10Function (cube y h), ∫ x in cube y h,
      vecDot (a x *ᵥ u.grad x) (ψ.grad x) = 0)
    (hv : ∀ ψ : H10Function (cube y h), ∫ x in cube y h,
      vecDot ((a x)ᵀ *ᵥ v.grad x) (ψ.grad x) = 0)
    (q : Vec d) {g Y : Vec d → Vec d} (hg : IsSolenoidalZero (cube y h) g)
    (hY : IsSolenoidalZero (cube y h) (fun x => Y x - q))
    (hflux : ∀ᵐ x ∂volumeOn (cube y h), q + g x = a x *ᵥ u.grad x - (a x)ᵀ *ᵥ v.grad x) :
    ∃ U : H1Function (cube y (3 * h)),
      (∀ ε, ∀ x ∈ faceTile y h ε, let z := reflectPoint y h ε x
        U.grad x = faceTileMatrix ε *ᵥ (if faceTileParity ε = 1 then
          u.grad z - (1 / 2 : ℝ) • w.grad z else -v.grad z + (1 / 2 : ℝ) • w.grad z)) ∧
      ∀ φ : WeakTestFunction (cube y (3 * h)),
        (∫ x in cube y (3 * h), vecDot (faceReflectedCoeff y h a x *ᵥ U.grad x +
          faceReflectedForcing y h a w.grad Y x) (φ.grad x)) = 0 := by
  let Q := cube y h
  let uE : H1Function Q := u - (1 / 2 : ℝ) • w
  obtain ⟨U, hU⟩ := exists_h1_faceReflection hd y hh uE η
  have hGrad : ∀ ε, ∀ x ∈ faceTile y h ε, let z := reflectPoint y h ε x
      U.grad x = faceTileMatrix ε *ᵥ (if faceTileParity ε = 1 then
        u.grad z - (1 / 2 : ℝ) • w.grad z else -v.grad z + (1 / 2 : ℝ) • w.grad z) := by
    intro ε x hx
    dsimp only
    rw [(hU ε x hx).2]
    by_cases hπ : faceTileParity ε = 1
    · simp only [hπ, ite_true]
      rfl
    · simp only [hπ, ite_false, H1Function.sub_grad, uE, H1Function.smul_grad]
      rw [← hη]
      congr 1
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hBound : ∀ᵐ x ∂volumeOn Q, ∀ ξ, vecEuclideanNorm (matVecMul (a x) ξ) ≤ max 0 M * vecEuclideanNorm ξ :=
    ha.bound.mono fun _ hx ξ => (hx ξ).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (vecEuclideanNorm_nonneg _))
  have hMem (z : H1Function Q) : MemVectorL2On Q (fun x => a x *ᵥ z.grad x) :=
    memVectorL2On_matVecMul_of_ae_operator_bound z.gradMemL2
      (fun i j => (continuous_id.matrix_elem i j).comp_aestronglyMeasurable ha.aestronglyMeasurable)
      (le_max_left _ _) hBound
  have hMemT (z : H1Function Q) : MemVectorL2On Q (fun x => (a x)ᵀ *ᵥ z.grad x) :=
    memVectorL2On_matVecMul_of_ae_operator_bound z.gradMemL2
      (fun i j => (continuous_id.matrix_elem j i).comp_aestronglyMeasurable ha.aestronglyMeasurable)
      (le_max_left _ _) (hBound.mono fun _ hx => RoughGradient.vecEuclideanNorm_matVecMul_transpose_le (le_max_left _ _) hx)
  have hJ := isSolenoidalZero_sub hg hY
  have hEq : ∀ᵐ x ∂volumeOn Q, g x - (Y x - q) = a x *ᵥ u.grad x - (a x)ᵀ *ᵥ v.grad x - Y x := by
    filter_upwards [hflux] with x hx
    rw [← hx]
    abel
  have hJT : IsSolenoidalZero Q (fun x => a x *ᵥ u.grad x - (a x)ᵀ *ᵥ v.grad x - Y x) := by
    refine ⟨fun i => (hJ.1 i).ae_eq (hEq.mono fun x hx => congrFun hx i), ?_⟩
    intro ψ
    rw [← hJ.2 ψ]
    apply integral_congr_ae
    filter_upwards [hEq] with x hx
    rw [← hx]
  exact ⟨U, hGrad, faceReflected_weakEquation hh u v w U Y hGrad hu hv (hMem u) (hMemT v) hJT⟩

end IsotropicDrift.Foundations.FacesCore
