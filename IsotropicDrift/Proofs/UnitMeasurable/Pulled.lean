/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Proofs.UnitMeasurable.Affine
public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Proofs.Unit.Trace
import IsotropicDrift.Foundations.MeasFields.DirichletDomains
import IsotropicDrift.Proofs.UnitMeasurable.Lift
import IsotropicDrift.Proofs.UnitMeasurable.PullData
import IsotropicDrift.Proofs.UnitMeasurable.PullEq

/-!
# The unit solution of one group, pulled back to the unit ball (Section 13)

For a group `γ` with `R = γ.radius > 0` and a witness `w₁` of `d.install`, the pull-back of the unit
solution `(u_γ, ∇u_γ)` to the unit ball under `T y = x_γ + 2R y` is an `H¹(B_1)` adjoint solution
with unit trace for the pulled-back coefficient `a'_t ∘ T` and drift `2R (θ_γ e'_t) ∘ T`, and it
agrees a.e. with the pull-back of every witness (uniqueness of the unit solution, Section 13).
-/

public section

open PDE MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift
open scoped ENNReal

namespace IsotropicDrift.Proofs.UnitMeasurable

variable {d : ℕ}

/-- **The pulled-back unit solution.** -/
theorem exists_pulled_solution (hd : 3 ≤ d) (c : RepairCtx d) (n : ℕ) (γ : GroupBall d)
    (hR : 0 < γ.radius) {κ M : ℝ} (hκ : 0 < κ)
    (ha : AEStronglyMeasurable (c.aNew n) (volume.restrict (repairBall γ)))
    (hM : ∀ᵐ x ∂volume.restrict (repairBall γ), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (c.aNew n x) ξ) ≤ M * vecEuclideanNorm ξ)
    (hEll : ∀ᵐ x ∂volume.restrict (repairBall γ), ∀ ξ : Vec d,
      κ * vecNormSq ξ ≤ vecDot ξ (matVecMul (c.aNew n x) ξ))
    (hF : ∀ i : Fin d, MemLp (fun x => (c.theta n γ x • c.eNew n x) i) (2 * d : ℕ)
      (volume.restrict (repairBall γ)))
    {w₁ : InstallWitness d} (hw₁ : c.IsWitness n γ w₁) :
    ∃ (M' : ℝ) (U : H1Function (eBall (0 : Vec d) 1)),
      IsBoundedCoercive (fun y => c.aNew n (affMap γ.center (2 * γ.radius) y))
        (eBall (0 : Vec d) 1) κ M' ∧
      MemDriftLpOn (eBall (0 : Vec d) 1) (fun y => (2 * γ.radius) •
          (c.theta n γ (affMap γ.center (2 * γ.radius) y) •
            c.eNew n (affMap γ.center (2 * γ.radius) y))) ∧
      (∃ w : H10Function (eBall (0 : Vec d) 1),
        (∀ᵐ y ∂(volume.restrict (eBall (0 : Vec d) 1)), U.toFun y - 1 = w.toFun y) ∧
        ∀ᵐ y ∂(volume.restrict (eBall (0 : Vec d) 1)), U.grad y = w.grad y) ∧
      IsWeakAdjointSol (fun y => c.aNew n (affMap γ.center (2 * γ.radius) y))
        (fun y => (2 * γ.radius) •
          (c.theta n γ (affMap γ.center (2 * γ.radius) y) •
            c.eNew n (affMap γ.center (2 * γ.radius) y)))
        (eBall (0 : Vec d) 1) U ∧
      ∀ w₀ : InstallWitness d, c.IsWitness n γ w₀ →
        (∀ᵐ y ∂(volume.restrict (eBall (0 : Vec d) 1)),
          U.toFun y = w₀.u (affMap γ.center (2 * γ.radius) y)) ∧
        ∀ᵐ y ∂(volume.restrict (eBall (0 : Vec d) 1)),
          U.grad y = (2 * γ.radius) • w₀.du (affMap γ.center (2 * γ.radius) y) := by
  set z := γ.center with hz
  set s := 2 * γ.radius with hs_def
  have hs : 0 < s := by positivity
  have hW : repairBall γ = eBall z s := rfl
  rw [hW] at ha hM hEll hF
  have hF' : MemDriftLpOn (eBall z s) (fun x => c.theta n γ x • c.eNew n x) :=
    memDriftLpOn_of_components hF
  have hbc := isBoundedCoercive_of ha hM hEll
  have hbc' := isBoundedCoercive_affMap z hs hbc
  have hF'' := memDriftLpOn_affMap z hs hF'
  obtain ⟨hu1, hcont, hW1, -⟩ := hw₁
  have hsol : (∃ v : H10Function (eBall z s), (∀ x ∈ eBall z s, w₁.u x = 1 + v.toH1Function.toFun x) ∧
        ∀ᵐ x ∂(volume.restrict (eBall z s)), w₁.du x = v.toH1Function.grad x) ∧
      ∀ φ : WeakTestFunction (eBall z s),
        IntegrableOn (fun x => vecDot (matVecMul (c.aNew n x).transpose (w₁.du x) +
          w₁.u x • (c.theta n γ x • c.eNew n x)) (fun i => φ.partialDeriv i x)) (eBall z s) ∧
        ∫ x in eBall z s, vecDot (matVecMul (c.aNew n x).transpose (w₁.du x) +
          w₁.u x • (c.theta n γ x • c.eNew n x)) (fun i => φ.partialDeriv i x) = 0 := by
    obtain ⟨hv, htest⟩ := hu1
    refine ⟨hv, fun φ => ?_⟩
    have h := htest φ
    simp only [smul_smul] at h ⊢
    exact h
  obtain ⟨⟨w, hw1, hw2⟩, htest⟩ := unit_pull_back z hs hsol
  have hval : (fun y => w₁.u (affMap z s y)) =ᵐ[volumeOn (eBall (0 : Vec d) 1)]
      fun y => 1 + w.toH1Function.toFun y :=
    ae_restrict_of_forall_mem (unitMeas_isOpen_eBall 0 1).measurableSet hw1
  obtain ⟨U, hU, hDU, htr, hsolU⟩ := unitMeas_lift hd (unitMeas_isOpen_eBall 0 1)
    (Foundations.MeasFields.isBounded_eBall 0 1) hbc' hF'' (u := fun y => w₁.u (affMap z s y))
    (du := fun y => s • w₁.du (affMap z s y)) w hval hw2 (fun φ => (htest φ).2)
  refine ⟨_, U, hbc', hF'', htr, hsolU, fun w₀ hw₀ => ?_⟩
  obtain ⟨huu, hdd⟩ := c.unitSolution_ae_eq n γ hd hκ ha hM hEll hF hw₀.1 hu1
  have h1 := (ae_affMap_iff (P := fun x => w₀.u x = w₁.u x) z hs).2 huu
  have h2 := (ae_affMap_iff (P := fun x => w₀.du x = w₁.du x) z hs).2 hdd
  refine ⟨?_, ?_⟩
  · filter_upwards [hU, h1] with y hy1 hy2
    rw [← hy1, hy2]
  · filter_upwards [hDU, h2] with y hy1 hy2
    rw [← hy1, hy2]

end IsotropicDrift.Proofs.UnitMeasurable

end
