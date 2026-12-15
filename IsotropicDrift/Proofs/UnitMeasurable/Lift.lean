/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Foundations.RoughDrift.Adjoint
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.H1.Pairing

/-!
# From smooth test functions to the `H¹` adjoint solution (Section 13)

A function `u = 1 + v`, `v ∈ H¹₀(W)`, with weak gradient `∇v`, which satisfies the flux
equation `∇·(aᵀ∇u + u F) = 0` against smooth compactly supported test functions, has the
representative `U = 1 + v` in `H¹(W)` which is a weak adjoint solution for all `H¹₀` test
functions (`IsWeakAdjointSol`), for `a` bounded and coercive and `F ∈ L^{2d}`.  This is the
statement of the private `unitTrace_lift` of `Proofs/Unit/Trace.lean`, in the form needed by
`Foundations.MeasFields.hasMeasVersion_adjointSol`.
-/

public section

open PDE MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Proofs.UnitMeasurable

open IsotropicDrift.Foundations IsotropicDrift.Foundations.RoughDrift

variable {d : ℕ}

private theorem unitMeas_flux_test_h10 {W : Set (Vec d)} {F : Vec d → Vec d}
    (hF : MemVectorL2On W F)
    (hsol : ∀ φ : WeakTestFunction W, ∫ x in W, vecDot (F x) (φ.grad x) = 0)
    (v : H10Function W) :
    ∫ x in W, vecDot (F x) (v.grad x) = 0 := by
  let φ := v.toWeakTestFunction
  have hlim := tendsto_setIntegral_vecDot_of_tendsto_coordinate_eLpNorm hF
    (fun n => (φ n).grad_memVectorL2On) v.gradMemL2 v.tendsto_approx_grad
  rw [show (fun n => ∫ x in W, vecDot (F x) ((φ n).grad x)) =
    (fun _ : ℕ => 0) from funext fun n => hsol (φ n)] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **The unit-trace solution as an `H¹` adjoint solution.** -/
theorem unitMeas_lift {W : Set (Vec d)} (hd : 3 ≤ d) (hW : IsOpen W)
    (hWb : Bornology.IsBounded W) {a : CoeffField d} {F : Vec d → Vec d} {κ M : ℝ}
    (ha : IsBoundedCoercive a W κ M) (hF : MemDriftLpOn W F)
    {u : Vec d → ℝ} {du : Vec d → Vec d} (v : H10Function W)
    (hval : u =ᵐ[volumeOn W] fun x => 1 + v x) (hgrad : du =ᵐ[volumeOn W] v.grad)
    (heq : ∀ φ : WeakTestFunction W, ∫ x in W,
      vecDot (matVecMul (a x).transpose (du x) + u x • F x) (φ.grad x) = 0) :
    ∃ U : H1Function W,
      u =ᵐ[volumeOn W] U.toFun ∧ du =ᵐ[volumeOn W] U.grad ∧
      (∃ z : H10Function W, (∀ᵐ x ∂volumeOn W, U x - 1 = z x) ∧
        ∀ᵐ x ∂volumeOn W, U.grad x = z.grad x) ∧
      IsWeakAdjointSol a F W U := by
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hWb.measure_lt_top.ne
  let U := H1Function.const (U := W) 1 + v.toH1Function
  have hUval (x) : U.toFun x = 1 + v x := rfl
  have hUgrad (x) : U.grad x = v.grad x := by
    change 0 + v.grad x = v.grad x
    exact zero_add _
  have hU : u =ᵐ[volumeOn W] U.toFun := hval.mono fun x hx => hx.trans (hUval x).symm
  have hDU : du =ᵐ[volumeOn W] U.grad := hgrad.mono fun x hx => hx.trans (hUgrad x).symm
  have htest : MemLp U.toFun (testExponent d) (volumeOn W) :=
    (memLp_const (1 : ℝ)).add (memLp_h10_testExponent hd hW hWb v)
  let J := fun x => matVecMul (a x).transpose (U.grad x) + U x • F x
  have hJ : MemVectorL2On W J := fun i =>
    (memVectorL2On_matVecMul_transpose ha U.gradMemL2 i).add
      (memVectorL2On_smul_drift hd hF htest i)
  have hflux : ∀ φ : H10Function W,
      IntegrableOn (fun x => vecDot (J x) (φ.grad x)) W ∧
        ∫ x in W, vecDot (J x) (φ.grad x) = 0 := by
    intro φ
    refine ⟨integrableOn_vecDot_of_memVectorL2On hJ φ.gradMemL2, ?_⟩
    apply unitMeas_flux_test_h10 hJ _ φ
    intro ψ
    refine (integral_congr_ae ?_).trans (heq ψ)
    filter_upwards [hU, hDU] with x hx hg
    change vecDot (matVecMul (a x).transpose (U.grad x) + U x • F x) (ψ.grad x) = _
    rw [← hg, ← hx]
  refine ⟨U, hU, hDU, ⟨v, Eventually.of_forall (fun x => ?_), Eventually.of_forall hUgrad⟩,
    fun φ => ?_⟩
  · rw [show U x = 1 + v x from hUval x, add_sub_cancel_left]
  · have hsplit (x : Vec d) :
        vecDot (J x) (φ.grad x) =
          vecDot (matVecMul (a x).transpose (U.grad x)) (φ.grad x) +
            vecDot (F x) (φ.grad x) * U x := by
      change vecDot (_ + _) (φ.grad x) = vecDot _ (φ.grad x) + vecDot _ (φ.grad x) * U x
      simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h1 : IntegrableOn (fun x => vecDot (matVecMul (a x).transpose (U.grad x))
        (φ.grad x)) W :=
      integrableOn_vecDot_of_memVectorL2On (memVectorL2On_matVecMul_transpose ha U.gradMemL2)
        φ.gradMemL2
    have h2 : IntegrableOn (fun x => vecDot (F x) (φ.grad x) * U x) W := by
      refine ((hflux φ).1.sub h1).congr_fun (fun x _ => ?_) hW.measurableSet
      have := hsplit x
      simp only [Pi.sub_apply]
      linarith only [this]
    refine ⟨h1, h2, ?_⟩
    rw [← integral_add h1 h2]
    exact (integral_congr_ae (Eventually.of_forall fun x => (hsplit x).symm)).trans
      (hflux φ).2

end IsotropicDrift.Proofs.UnitMeasurable

end
