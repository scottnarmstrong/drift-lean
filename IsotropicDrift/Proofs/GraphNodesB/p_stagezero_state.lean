/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Proofs.GraphNodesB.d_face

/-!
# Graph node `p.stagezero#state`

Section 10: the state at stage zero is `(1, 0, σ₀, (∅, ∅))`.  So `a_0 = a`,
`e_0 = b_{m_0}`, `ℋ_0 = 𝒫_0 = ∅`, and `𝒰_0` and `𝒟_0` are empty; Definition `d.face` has no
detector pairs, so `a_0^{∂Q} = a` for every cube `Q`.

The state is `Construction.State.initial`, the reference scalar `σ₀` is `run.sigma 0`, and every
run starts there (`Construction.IsRunUpTo.state_zero`).
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction

variable {d : ℕ}

private theorem graphNodeB_holes_empty (p : ConstructionParams d) :
    holes p (∅ : Set (Label d)) = ∅ := by
  have hempty (n k : ℕ) : insertionSteps 2.50 (∅ : Set (LBall d)) n k = ∅ := by
    induction k with
    | zero => rfl
    | succ k ih => simp [insertionSteps, ih]
  simp [holes, holeSet, rootedComponents, obstacleBalls, retained, holeList,
    insertionFrom, hempty, IsRootIn]

/-- **`p.stagezero#state`** (Section 10).  The stage-zero state has `ρ = 1`, `h = 0`,
no labels and no pending entries; `a_0 = a`, `e_0 = b_{m_0}`; the removed set `𝒰_0` and the holes
`𝒟_0` are empty; there are no detector pairs; and `a_0^{∂Q} = a` for every set `Q` and every
scalar `σ` (in particular `σ = σ₀` and `Q` a cube). -/
theorem graphNodeB_p_stagezero_state (p : ConstructionParams d) (ω : Realization d) :
    (State.initial : State d).fields.rho = (fun _ => 1) ∧
      (State.initial : State d).fields.h = (fun _ => 0) ∧
      (State.initial : State d).labels = ∅ ∧
      (State.initial : State d).pending = ∅ ∧
      State.coeff State.initial ω = ω.a ∧
      State.residual State.initial ω (p.S.m 0) = ω.b (p.S.m 0) ∧
      removedSet p 0 (State.initial : State d).labels = ∅ ∧
      holes p (State.initial : State d).labels = ∅ ∧
      graphNodeBDetectorPairs p.K (State.initial : State d).labels
        (holes p (State.initial : State d).labels) (State.initial : State d).pending = ∅ ∧
      ∀ (σ : ℝ) (Q : Set (Vec d)),
        cubeCoeff p.K (holes p (State.initial : State d).labels) State.initial ω σ Q = ω.a := by
  have hl : (State.initial : State d).labels = ∅ := rfl
  have hP : (State.initial : State d).pending = ∅ := rfl
  have hholes : holes p (State.initial : State d).labels = ∅ := by
    rw [hl]
    exact graphNodeB_holes_empty p
  refine ⟨rfl, rfl, hl, hP, ?_, ?_, ?_, hholes, ?_, fun σ Q => ?_⟩
  · funext x
    simp [State.coeff, State.initial, FieldPair.one, gaugedCoeff]
  · funext x i
    simp [State.residual, State.initial, FieldPair.one, gaugedDrift, matVecMul]
  · rw [hl]
    simp [removedSet, removedBalls, ballsUnion]
  · rw [hholes, hl, hP]
    simp [graphNodeBDetectorPairs]
  · funext x
    rw [hholes]
    simp [cubeCoeff, State.initial, pendingMaterial, faceModified, State.coeff, FieldPair.one,
      gaugedCoeff]

/-- Every run starts in the stage-zero state with the reference scalar of the mean matrix, so
`a_0^{∂Q} = a` along every run. -/
theorem graphNodeB_p_stagezero_state_run {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {N : ℕ}
    (hRun : IsRunUpTo p kit P X run N) (ω : Realization d) :
    run.state 0 ω = State.initial ∧
      IsMeanReferenceScalar P (triadicCube d (p.S.m 0)) (fun ω => (X ω).a) (run.sigma 0) ∧
      ∀ Q : Set (Vec d), cubeCoeff p.K (holes p (run.state 0 ω).labels) (run.state 0 ω) ω
        (run.sigma 0) Q = ω.a := by
  refine ⟨hRun.state_zero ω, hRun.sigma_zero, fun Q => ?_⟩
  rw [hRun.state_zero ω]
  exact (graphNodeB_p_stagezero_state p ω).2.2.2.2.2.2.2.2.2 (run.sigma 0) Q

end IsotropicDrift.GraphNodesB

end
