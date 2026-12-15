/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FieldAction
public import IsotropicDrift.Proofs.Fill.AnnularProjection
import IsotropicDrift.Proofs.Fill.CutoffCovariance
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Covariance of the annular weak equations

Solving the transformed equation amounts to transporting the
original solution. The integral identity uses the inverse
transport for every test of the moved domain.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Neumann

variable {d : ℕ} {O : Mat d}
variable (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)

/-- A weak Neumann solution transports with its scalar source and flux. -/
theorem fillAction_weakSolution {U : Set (Vec d)}
    {u : H1Function U} {v : H1Function (fillAction hO z '' U)}
    (hg : ∀ x, v.grad (fillAction hO z x) = matVecMul O (u.grad x))
    {f : Vec d → ℝ} {Y : Vec d → Vec d} (hs : IsWeakSolution u f Y) :
    IsWeakSolution v (actScalar O z f) (actVec O z Y) := by
  refine ⟨fillAction_memLp_scalar hO z hs.1, fillAction_memLp_field hO z hs.2.1, ?_⟩
  intro w
  let e := fillAction hO z
  have he := e.toMeasurableEquiv.measurableEmbedding
  have hm := fillAction_measurePreserving hO z
  obtain ⟨φ, hφ, hφg⟩ := exists_fillAction_h1_symm hO z w
  have h1 : (fun x => vecDot (v.grad (e x)) (w.grad (e x))) =
      fun x => vecDot (u.grad x) (φ.grad x) := by
    funext x
    rw [hg x, ← hφg x, fillAction_dot hO]
  have h2 : (fun x => actScalar O z f (e x) * w (e x)) = fun x => f x * φ x := by
    funext x
    rw [fillAction_actScalar, ← hφ]
  have h3 : (fun x => vecDot (actVec O z Y (e x)) (w.grad (e x))) =
      fun x => vecDot (Y x) (φ.grad x) := by
    funext x
    rw [fillAction_actVec, ← hφg, fillAction_dot hO]
  rw [hm.setIntegral_image_emb he, hm.setIntegral_image_emb he, hm.setIntegral_image_emb he,
    h1, h2, h3]
  exact hs.2.2 φ

/-- The center normalization is invariant under the action. -/
theorem fillAction_meanZero {U : Set (Vec d)} {u v : Vec d → ℝ}
    (hu : MeanZeroOn U u) (hv : ∀ x, v (fillAction hO z x) = u x) :
    MeanZeroOn (fillAction hO z '' U) v := by
  have he := (fillAction hO z).toMeasurableEquiv.measurableEmbedding
  change (∫ x in fillAction hO z '' U, v x) = 0
  rw [(fillAction_measurePreserving hO z).setIntegral_image_emb he]
  exact (integral_congr_ae (Eventually.of_forall hv)).trans hu

/-- The moved Neumann annulus is its affine image. -/
theorem fillAction_roundAnnulus (c : Vec d) (a b : ℝ) :
    fillAction hO z '' roundAnnulus c a b = roundAnnulus (fillAction hO z c) a b :=
  fillAction_eAnnulus hO z c a b

/-- The chosen mean-zero flux potential commutes with the action
up to equality on the moved annulus. -/
theorem annularFluxPotential_act (hd : 2 ≤ d) (c : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y : Vec d → Vec d}
    (hY : GradMemLpOn (roundAnnulus c a b) 2 Y)
    (hY' : GradMemLpOn (roundAnnulus (fillAction hO z c) a b) 2 (actVec O z Y)) :
    (annularFluxPotential hd (fillAction hO z c) ha hab hY').toFun =ᵐ[volumeOn (roundAnnulus (fillAction hO z c) a b)]
      actScalar O z (annularFluxPotential hd c ha hab hY).toFun := by
  let A := roundAnnulus c a b
  let e := fillAction hO z
  let u := annularFluxPotential hd c ha hab hY
  obtain ⟨v, hV, hGrad⟩ := exists_fillAction_h1 hO z u
  obtain ⟨hU₀, hSol⟩ := annularFluxPotential_spec hd c ha hab hY
  have hV₀ := fillAction_meanZero hO z hU₀ hV
  have hSol' := fillAction_weakSolution hO z hGrad hSol
  have he : actScalar O z (0 : Vec d → ℝ) = 0 := rfl
  rw [he] at hSol'
  have hv : v.toFun = actScalar O z u.toFun := by
    funext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (hV x).trans (fillAction_actScalar hO z u.toFun x).symm
  have hdom := fillAction_roundAnnulus hO z c a b
  have hFinish {V : Set (Vec d)} (hV : V = roundAnnulus (e c) a b)
      (w : H1Function V) (hw : w.toFun = actScalar O z u.toFun)
      (hm : MeanZeroOn V w) (hs : IsWeakSolution w 0 (actVec O z Y)) :
      (annularFluxPotential hd (e c) ha hab hY').toFun =ᵐ[volumeOn (roundAnnulus (e c) a b)]
        actScalar O z u.toFun := by
    subst V
    rw [← hw]
    exact annularFluxPotential_ae_eq hd (e c) ha hab hY' w hm hs
  exact hFinish hdom v hv hV₀ hSol'

end IsotropicDrift.Construction

end
