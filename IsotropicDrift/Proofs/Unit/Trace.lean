/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Foundations.RoughDrift.Adjoint
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import IsotropicDrift.Proofs.FixedObstacle.Decision
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.H1.Pairing

/-!
# Weak formulations of the unit-trace problem

Connects the representative-level formulation of Section 13 to the Sobolev
formulation used to prove uniqueness at Section 13.
-/

public section

open PDE MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.RoughDrift

variable {d : ℕ}

private theorem repairBall_isBounded (γ : GroupBall d) : Bornology.IsBounded (repairBall γ) :=
  Metric.isBounded_ball.subset (t := Metric.ball γ.center (2 * γ.radius)) fun _ hx =>
    Metric.mem_ball.mpr ((dist_eq_norm _ _).trans_le (norm_le_vecEuclideanNorm _)
      |>.trans_lt hx)

private theorem flux_test_h10 {W : Set (Vec d)} {F : Vec d → Vec d}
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

private theorem unitTrace_lift {W : Set (Vec d)} (hd : 3 ≤ d) (hW : IsOpen W)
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
      ∀ φ : H10Function W,
        IntegrableOn (fun x => vecDot (matVecMul (a x).transpose (U.grad x) + U x • F x)
          (φ.grad x)) W ∧
        ∫ x in W, vecDot (matVecMul (a x).transpose (U.grad x) + U x • F x)
          (φ.grad x) = 0 := by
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
  refine ⟨U, hU, hDU, ⟨v, Eventually.of_forall (fun x => ?_),
    Eventually.of_forall hUgrad⟩, fun φ => ⟨?_, ?_⟩⟩
  · rw [show U x = 1 + v x from hUval x, add_sub_cancel_left]
  · exact integrableOn_vecDot_of_memVectorL2On hJ φ.gradMemL2
  · apply flux_test_h10 hJ _ φ
    intro ψ
    refine (integral_congr_ae ?_).trans (heq ψ)
    filter_upwards [hU, hDU] with x hx hg
    change vecDot (matVecMul (a x).transpose (U.grad x) + U x • F x) (ψ.grad x) = _
    rw [← hg, ← hx]

/-- Two solutions of the representative-level unit-trace problem agree a.e.
under the coefficient and drift conditions used at Section 13. -/
theorem RepairCtx.unitSolution_ae_eq (c : RepairCtx d) (n : ℕ) (γ : GroupBall d)
    (hd : 3 ≤ d) {κ M : ℝ} (hκ : 0 < κ)
    (ha : AEStronglyMeasurable (c.aNew n) (volume.restrict (repairBall γ)))
    (hM : ∀ᵐ x ∂volume.restrict (repairBall γ), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (c.aNew n x) ξ) ≤ M * vecEuclideanNorm ξ)
    (hEll : ∀ᵐ x ∂volume.restrict (repairBall γ), ∀ ξ : Vec d,
      κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (c.aNew n x) ξ))
    (hF : ∀ i : Fin d, MemLp (fun x => (c.theta n γ x • c.eNew n x) i) (2 * d : ℕ)
      (volume.restrict (repairBall γ)))
    {u u' : Vec d → ℝ} {du du' : Vec d → Vec d}
    (hu : c.IsUnitSolution n γ u du) (hu' : c.IsUnitSolution n γ u' du') :
    u =ᵐ[volume.restrict (repairBall γ)] u' ∧ du =ᵐ[volume.restrict (repairBall γ)] du' := by
  let W := repairBall γ
  let F : Vec d → Vec d := fun x => c.theta n γ x • c.eNew n x
  have hW : IsOpen W := isOpen_eBall _ _
  have hWb : Bornology.IsBounded W := repairBall_isBounded γ
  have lift (v : Vec d → ℝ) (dv : Vec d → Vec d) (hv : c.IsUnitSolution n γ v dv) :
      ∃ U : H1Function W, v =ᵐ[volumeOn W] U.toFun ∧ dv =ᵐ[volumeOn W] U.grad ∧
        (∃ z : H10Function W, (∀ᵐ x ∂volumeOn W, U x - 1 = z x) ∧
          ∀ᵐ x ∂volumeOn W, U.grad x = z.grad x) ∧
        ∀ φ : H10Function W,
          IntegrableOn (fun x => vecDot (matVecMul (c.aNew n x).transpose (U.grad x) +
            U x • F x) (φ.grad x)) W ∧
          ∫ x in W, vecDot (matVecMul (c.aNew n x).transpose (U.grad x) +
            U x • F x) (φ.grad x) = 0 := by
    obtain ⟨⟨z, hz, hDz⟩, heq⟩ := hv
    exact unitTrace_lift hd hW hWb (isBoundedCoercive_of ha hM hEll)
      (memDriftLpOn_of_components hF) z (ae_restrict_of_forall_mem hW.measurableSet hz) hDz
      (F := F) (fun φ => by
        change (∫ x in repairBall γ, vecDot
          (matVecMul (c.aNew n x).transpose (dv x) + v x • (c.theta n γ x • c.eNew n x))
          (fun i => φ.partialDeriv i x)) = 0
        simpa only [smul_smul] using (heq φ).2)
  obtain ⟨U, hU, hDU, hUT, hUE⟩ := lift u du hu
  obtain ⟨V, hV, hDV, hVT, hVE⟩ := lift u' du' hu'
  obtain ⟨_, huniq⟩ := existsUnique_adjointSol hd hW hWb ha hκ hM hEll (e := F) hF
  have he := huniq U V ⟨hUT, hUE⟩ ⟨hVT, hVE⟩
  exact ⟨hU.trans (he.trans hV.symm), hDU.trans ((grad_ae_eq_of_ae_eq hW U V he).trans hDV.symm)⟩

/-- A bundled adjoint solution with unit trace satisfies the representative-level
problem of Section 13. -/
theorem RepairCtx.isUnitSolution_of_h1 (c : RepairCtx d) (n : ℕ) (γ : GroupBall d)
    {u : H1Function (repairBall γ)} (htrace : MemH10 (repairBall γ) (fun x => u x - 1))
    (hu : IsWeakAdjointSol (c.aNew n) (fun x => c.theta n γ x • c.eNew n x)
      (repairBall γ) u) : c.IsUnitSolution n γ u.toFun u.grad := by
  let W := repairBall γ
  have hW : IsOpen W := isOpen_eBall _ _
  have hWb : Bornology.IsBounded W := repairBall_isBounded γ
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hWb.measure_lt_top.ne
  obtain ⟨v, hval⟩ := htrace
  have hval' (x : Vec d) : v x = u x - 1 := congrFun hval x
  have hgrad := grad_ae_eq_of_ae_eq hW (u - H1Function.const 1) v.toH1Function
    (Eventually.of_forall (fun x => (hval' x).symm))
  refine ⟨⟨v, fun x _ => ?_, hgrad.mono fun x hx => ?_⟩, fun φ => ?_⟩
  · rw [hval']
    ring
  · change u.grad x - 0 = v.grad x at hx
    simpa only [sub_zero] using hx
  let ψ := H10Function.ofContDiff hW φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨ha, hb, heq⟩ := hu ψ
  have hflux (x : Vec d) :
      vecDot (matVecMul (c.aNew n x).transpose (u.grad x) +
        (u x * c.theta n γ x) • c.eNew n x) (φ.grad x) =
        vecDot (matVecMul (c.aNew n x).transpose (u.grad x)) (ψ.grad x) +
          vecDot (c.theta n γ x • c.eNew n x) (ψ.grad x) * u x := by
    change vecDot (_ + _) (φ.grad x) = vecDot _ (φ.grad x) + vecDot _ (φ.grad x) * u x
    rw [← smul_smul]
    simp only [vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  change IntegrableOn (fun x => vecDot _ (φ.grad x)) W ∧
    (∫ x in W, vecDot _ (φ.grad x)) = 0
  simp_rw [hflux]
  exact ⟨ha.add hb, (integral_add ha hb).trans heq⟩

end IsotropicDrift.Construction

end
