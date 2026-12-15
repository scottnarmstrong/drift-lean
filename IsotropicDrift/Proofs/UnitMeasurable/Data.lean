/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Proofs.UnitMeasurable.Affine
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Foundations.MeasFields.DirichletDomains
import IsotropicDrift.Proofs.UnitMeasurable.Junk
import IsotropicDrift.Proofs.UnitMeasurable.Pulled

/-!
# The data of the unit-ball solves, for every parameter (Section 13)

For a family of repair contexts `c ω`, a listing `ℓ i ω` of groups and the set `S ω` of indices of
the admitted groups, the problem on the unit ball has, at the parameter `ω`,

* `i ∈ S ω`: the coefficient `a'_t ∘ T`, the drift `2R (θ_γ e'_t) ∘ T`, `T y = x_γ + 2R y`;
* `i ∉ S ω`: the trivial data `1`, `0`.

For every parameter these are bounded, coercive and `L^{2d}` data of a unit-trace adjoint
solution which, at the parameters with `i ∈ S ω`, agrees a.e. with the pull-back of every witness.
-/

public section

open PDE MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift
open scoped ENNReal

namespace IsotropicDrift.Proofs.UnitMeasurable

variable {d : ℕ} {Ω : Type*} {I : Type*}

open Classical in
/-- The centre of the affine map of the parameter `ω`. -/
@[expose] noncomputable def umCenter (ℓ : I → Ω → GroupBall d) (S : Ω → Set I) (i : I) (ω : Ω) :
    Vec d :=
  if i ∈ S ω then (ℓ i ω).center else 0

open Classical in
/-- The scale of the affine map of the parameter `ω`. -/
@[expose] noncomputable def umScale (ℓ : I → Ω → GroupBall d) (S : Ω → Set I) (i : I) (ω : Ω) :
    ℝ :=
  if i ∈ S ω then 2 * (ℓ i ω).radius else 1

open Classical in
/-- The pulled-back coefficient. -/
@[expose] noncomputable def umCoeff (n : ℕ) (c : Ω → RepairCtx d) (ℓ : I → Ω → GroupBall d)
    (S : Ω → Set I) (i : I) (ω : Ω) : Vec d → Mat d :=
  fun y => if i ∈ S ω then (c ω).aNew n (affMap (umCenter ℓ S i ω) (umScale ℓ S i ω) y) else 1

open Classical in
/-- The pulled-back drift. -/
@[expose] noncomputable def umDrift (n : ℕ) (c : Ω → RepairCtx d) (ℓ : I → Ω → GroupBall d)
    (S : Ω → Set I) (i : I) (ω : Ω) : Vec d → Vec d :=
  fun y => if i ∈ S ω then umScale ℓ S i ω •
    ((c ω).theta n (ℓ i ω) (affMap (umCenter ℓ S i ω) (umScale ℓ S i ω) y) •
      (c ω).eNew n (affMap (umCenter ℓ S i ω) (umScale ℓ S i ω) y)) else 0

theorem umScale_pos {ℓ : I → Ω → GroupBall d} {S : Ω → Set I} {i : I} {ω : Ω}
    (h : i ∈ S ω → 0 < (ℓ i ω).radius) : 0 < umScale ℓ S i ω := by
  unfold umScale
  split_ifs with hi
  · have := h hi
    positivity
  · exact one_pos

/-- **The solution on the unit ball, parameter by parameter.** -/
theorem um_exists_solution (hd : 3 ≤ d) (n : ℕ) (c : Ω → RepairCtx d)
    (ℓ : I → Ω → GroupBall d) (S : Ω → Set I) (i : I) (ω : Ω)
    (hdata : i ∈ S ω → 0 < (ℓ i ω).radius ∧
      (∃ w : InstallWitness d, (c ω).IsWitness n (ℓ i ω) w) ∧ ∃ κ M : ℝ, 0 < κ ∧
      AEStronglyMeasurable ((c ω).aNew n) (volume.restrict (repairBall (ℓ i ω))) ∧
      (∀ᵐ x ∂volume.restrict (repairBall (ℓ i ω)), ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul ((c ω).aNew n x) ξ) ≤ M * vecEuclideanNorm ξ) ∧
      (∀ᵐ x ∂volume.restrict (repairBall (ℓ i ω)), ∀ ξ : Vec d,
        κ * vecNormSq ξ ≤ vecDot ξ (matVecMul ((c ω).aNew n x) ξ)) ∧
      ∀ k : Fin d, MemLp (fun x => ((c ω).theta n (ℓ i ω) x • (c ω).eNew n x) k) (2 * d : ℕ)
        (volume.restrict (repairBall (ℓ i ω)))) :
    ∃ (κ M : ℝ) (U : H1Function (eBall (0 : Vec d) 1)), 0 < κ ∧
      IsBoundedCoercive (umCoeff n c ℓ S i ω) (eBall (0 : Vec d) 1) κ M ∧
      MemDriftLpOn (eBall (0 : Vec d) 1) (umDrift n c ℓ S i ω) ∧
      (∃ w : H10Function (eBall (0 : Vec d) 1),
        (∀ᵐ y ∂(volume.restrict (eBall (0 : Vec d) 1)), U.toFun y - 1 = w.toFun y) ∧
        ∀ᵐ y ∂(volume.restrict (eBall (0 : Vec d) 1)), U.grad y = w.grad y) ∧
      IsWeakAdjointSol (umCoeff n c ℓ S i ω) (umDrift n c ℓ S i ω) (eBall (0 : Vec d) 1) U ∧
      (i ∈ S ω → ∀ w₀ : InstallWitness d, (c ω).IsWitness n (ℓ i ω) w₀ →
        (∀ᵐ y ∂(volume.restrict (eBall (0 : Vec d) 1)),
          U.toFun y = w₀.u (affMap (umCenter ℓ S i ω) (umScale ℓ S i ω) y)) ∧
        ∀ᵐ y ∂(volume.restrict (eBall (0 : Vec d) 1)),
          U.grad y = umScale ℓ S i ω • w₀.du (affMap (umCenter ℓ S i ω) (umScale ℓ S i ω) y)) := by
  by_cases hi : i ∈ S ω
  · obtain ⟨hR, ⟨w₁, hw₁⟩, κ, M, hκ, ha, hM, hEll, hF⟩ := hdata hi
    obtain ⟨M', U, hbc, hdr, htr, hsol, hid⟩ :=
      exists_pulled_solution hd (c ω) n (ℓ i ω) hR hκ ha hM hEll hF hw₁
    have hcoef : umCoeff n c ℓ S i ω = fun y => (c ω).aNew n
        (affMap (ℓ i ω).center (2 * (ℓ i ω).radius) y) := by
      funext y
      simp [umCoeff, umCenter, umScale, hi]
    have hdrift : umDrift n c ℓ S i ω = fun y => (2 * (ℓ i ω).radius) •
        ((c ω).theta n (ℓ i ω) (affMap (ℓ i ω).center (2 * (ℓ i ω).radius) y) •
          (c ω).eNew n (affMap (ℓ i ω).center (2 * (ℓ i ω).radius) y)) := by
      funext y
      simp [umDrift, umCenter, umScale, hi]
    rw [hcoef, hdrift]
    refine ⟨κ, M', U, hκ, hbc, hdr, htr, hsol, fun _ w₀ hw₀ => ?_⟩
    simpa [umCenter, umScale, hi] using hid w₀ hw₀
  · have hcoef : umCoeff n c ℓ S i ω = fun _ => (1 : Mat d) := by
      funext y
      simp [umCoeff, hi]
    have hdrift : umDrift n c ℓ S i ω = fun _ => (0 : Vec d) := by
      funext y
      simp [umDrift, hi]
    rw [hcoef, hdrift]
    obtain ⟨U, htr, hsol⟩ := exists_trivial_solution hd (unitMeas_isOpen_eBall (0 : Vec d) 1)
      (Foundations.MeasFields.isBounded_eBall 0 1)
    exact ⟨1, 1, U, one_pos, isBoundedCoercive_one _, memDriftLpOn_zero _, htr, hsol,
      fun h => absurd h hi⟩

end IsotropicDrift.Proofs.UnitMeasurable

end
