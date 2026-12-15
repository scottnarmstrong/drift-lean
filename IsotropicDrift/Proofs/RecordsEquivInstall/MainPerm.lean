/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivInstall.CorePerm
public import IsotropicDrift.Proofs.RecordsEquivariant.PermOutputs
public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.RunExists.Perm

/-!
# `p.records`(v), signed permutations, from the data of the step (Section 13)

The two conjuncts of `records_perm_equivariant`, for a run through stage `n + 1`, from: the
signed-permutation covariance of the updated pairs of the steps `h ≤ n` (`p.update`(a)), the
admissibility of the sweep data of the groups at step `n` and the uniqueness of the installation.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal Matrix
open IsotropicDrift.UpdateCovariance

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem recinst_perm_perm (ω : Realization d) {R : Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) : (ω.perm R).perm R.transpose = ω := by
  have hRR : R * R.transpose = 1 := hR.mul_transpose_self
  have hRy (x : Vec d) : matVecMul R (matVecMul R.transpose x) = x := matVecMul_transpose_self hR x
  obtain ⟨a, b⟩ := ω
  change (⟨fun x => R.transpose.transpose * (R.transpose * a (matVecMul R (matVecMul R.transpose x)) * R)
      * R.transpose, fun m x => matVecMul R.transpose.transpose
        (matVecMul R.transpose (b m (matVecMul R (matVecMul R.transpose x))))⟩ : Realization d) =
    ⟨a, b⟩
  simp only [hRy, Matrix.transpose_transpose]
  have ha : (fun x => R * (R.transpose * a x * R) * R.transpose) = a := by
    funext x
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR, Matrix.one_mul, Matrix.mul_assoc, hRR,
      Matrix.mul_one]
  rw [ha]

theorem recinst_not_inSpace_perm {Lam : ℝ} {ω : Realization d} (h : ¬ InRealizationSpace Lam ω)
    {R : Mat d} (hR : Homogenization.IsSignedPermutationMatrix R) :
    ¬ InRealizationSpace Lam (ω.perm R) := fun h' => by
  have := existsrun_inRealizationSpace_perm h' (R := R.transpose) hR.transpose
  rw [recinst_perm_perm ω hR] at this
  exact h this

/-- **`p.records`(v), signed permutations** from the data of the step `n` (Section 13). -/
theorem recequiv_perm_main (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    {κ : KitConstants d} (hstand : κ.Standing p) (hkit : SweepSpec κ p kit.sweepQ kit.sweepTheta)
    (hrun : IsRunUpTo p kit P X run (n + 1))
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i)
    (hcov : ∀ h ≤ n, ∀ R : Mat d, Homogenization.IsSignedPermutationMatrix R →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        (run.upd h (ω.perm R)).rho = actScalar R.transpose 0 (run.upd h ω).rho ∧
          (run.upd h (ω.perm R)).h = actMat R.transpose 0 (run.upd h ω).h)
    (hpair : ∀ ω : Realization d, InRealizationSpace p.Lam ω → 8 ≤ n →
      ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        IsIncreasingPairBalls p n (c.instUs n) (c.instVs n))
    (hS : ∀ ω : Realization d, InRealizationSpace p.Lam ω → 8 ≤ n →
      ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ γ ∈ c.admitted n, ∀ w, c.IsWitness n γ w →
          SweepInput (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
            (SweepDomain.inward (1.8 * γ.radius))
            (activeUnion (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
              (SweepDomain.inward (1.8 * γ.radius)) (c.current n γ w)) (c.current n γ w))
    (hU : ∀ ω : Realization d, InRealizationSpace p.Lam ω → 8 ≤ n →
      ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ f f' : FieldPair d, c.InstallRel kit n f → c.InstallRel kit n f' →
          f.rho = f'.rho ∧ f.h = f'.h) :
    IsPermCovariantState (run.state (n + 1)) ∧
      ∀ (R : Mat d), Homogenization.IsSignedPermutationMatrix R →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam (ω.perm R) →
          let c := RepairCtx.ofRun p (good p kit run) run ω
          let cR := RepairCtx.ofRun p (good p kit run) run (ω.perm R)
          let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
          cR.newLabels n = (output.perm R).labels ∧ cR.pendingNext n = (output.perm R).pending ∧
          ∀ next next' : FieldPair d, c.InstallRel kit n next → cR.InstallRel kit n next' →
            (next'.rho =ᵐ[volume] (next.perm R).rho) ∧
            (next'.h =ᵐ[volume] (next.perm R).h) := by
  have hd1 : 1 ≤ d := by omega
  have second : ∀ (R : Mat d), Homogenization.IsSignedPermutationMatrix R →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam (ω.perm R) →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let cR := RepairCtx.ofRun p (good p kit run) run (ω.perm R)
        let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
        cR.newLabels n = (output.perm R).labels ∧ cR.pendingNext n = (output.perm R).pending ∧
        ∀ next next' : FieldPair d, c.InstallRel kit n next → cR.InstallRel kit n next' →
          (next'.rho =ᵐ[volume] (next.perm R).rho) ∧
          (next'.h =ᵐ[volume] (next.perm R).h) := by
    intro R hR ω hω hωR c cR output
    have hupd : ∀ h ≤ n, (run.upd h (ω.perm R)).rho = actScalar R.transpose 0 (run.upd h ω).rho ∧
        (run.upd h (ω.perm R)).h = actMat R.transpose 0 (run.upd h ω).h :=
      fun h hh => hcov h hh R hR ω hω
    obtain ⟨hl, hp⟩ : cR.newLabels n = (output.perm R).labels ∧
        cR.pendingNext n = (output.perm R).pending :=
      records_perm_labels_pending hd1 hrun hI hω R hR hupd
    refine ⟨hl, hp, ?_⟩
    intro next next' h h'
    have hupd' : ∀ h ≤ n, (run.upd h (ω.perm R)).rho = ((run.upd h ω).perm R).rho ∧
        (run.upd h (ω.perm R)).h = ((run.upd h ω).perm R).h := fun h hh =>
      ⟨by rw [(hupd h hh).1, actScalar_transpose_zero]; rfl,
        by rw [(hupd h hh).2, actMat_transpose_zero]; rfl⟩
    by_cases hn8 : n < 8
    · exact installRel_perm_lt_eight hd hn8 R (hrun.upd_representative n (by omega) ω)
        (hrun.upd_representative n (by omega) (ω.perm R)) (hupd' n le_rfl).1
        (hupd' n le_rfl).2 h h'
    · have hn : 8 ≤ n := by omega
      have hm := instMoved_perm hd1 hrun hI hω hR hupd
      exact installRel_perm_ge_eight hd hR hm hstand hkit (hpair ω hω hn _ rfl)
        (hpair _ hωR hn _ rfl) (hS ω hω hn _ rfl) (hS _ hωR hn _ rfl) (hU _ hωR hn _ rfl) h h'
  refine ⟨?_, second⟩
  intro R hR ω
  by_cases hω : InRealizationSpace p.Lam ω
  · have hωR := existsrun_inRealizationSpace_perm hω hR
    obtain ⟨-, hlab, hpend, hinst⟩ := hrun.step n (Nat.lt_succ_self n) ω hω
    obtain ⟨-, hlab', hpend', hinst'⟩ := hrun.step n (Nat.lt_succ_self n) (ω.perm R) hωR
    obtain ⟨hl, hp, hf⟩ := second R hR ω hω hωR
    have hq := hf _ _ hinst hinst'
    have hrepR := (hrun.state_representative (n + 1) le_rfl ω).perm hd1 hR
    obtain ⟨e1, e2, -, -⟩ := (hrun.state_representative (n + 1) le_rfl (ω.perm R)).eq_of_ae_eq
      hrepR hd hq.1 hq.2
    have hs := (hI n le_rfl).h1_state.2.2 R hR ω
    refine ⟨e1, e2, ?_, ?_⟩
    · change (run.state (n + 1) (ω.perm R)).labels = (fun β : Label d =>
        (⟨matVecMul R.transpose β.center, β.radius, β.generation⟩ : Label d)) ''
          (run.state (n + 1) ω).labels
      rw [hlab', hlab, image_union, hs.2.2.1]
      exact congrArg _ hl
    · change (run.state (n + 1) (ω.perm R)).pending =
        PendingEntry.perm R '' (run.state (n + 1) ω).pending
      rw [hpend', hpend]
      exact hp
  · have hωR := recinst_not_inSpace_perm hω hR
    obtain ⟨h1, -, -⟩ := hrun.off n (Nat.lt_succ_self n) ω hω
    obtain ⟨h2, -, -⟩ := hrun.off n (Nat.lt_succ_self n) (ω.perm R) hωR
    rw [h1, h2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext x
      rfl
    · funext x
      change (0 : Mat d) = R.transpose * 0 * R
      rw [Matrix.mul_zero, Matrix.zero_mul]
    · simp [State.initial, State.perm]
    · simp [State.initial, State.perm]

end IsotropicDrift.Construction

end
