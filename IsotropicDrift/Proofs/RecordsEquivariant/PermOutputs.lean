/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.UpdPerm
public import IsotropicDrift.Construction.KitNotation

/-!
# `p.records`(v), signed permutations: the new labels and the pending family (Section 13)

The first two printed clauses of the second conjunct of `records_perm_equivariant`. The updated
pairs of the steps `h ≤ n` at `ω^R` and at `ω` are related by `p.update`(a) (their values, in the
form `actScalar Rᵗ 0`, `actMat Rᵗ 0`), written out as a hypothesis.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem actScalar_transpose_zero (R : PDE.Mat d) (f : PDE.Vec d → ℝ) :
    actScalar R.transpose 0 f = fun x => f (PDE.matVecMul R x) := by
  funext x
  have h0 : latticePoint (0 : Fin d → ℤ) = 0 := by
    funext i
    simp [latticePoint]
  simp [actScalar, h0, Matrix.transpose_transpose]

theorem actMat_transpose_zero (R : PDE.Mat d) (m : PDE.Vec d → PDE.Mat d) :
    actMat R.transpose 0 m = fun x => R.transpose * m (PDE.matVecMul R x) * R := by
  funext x
  have h0 : latticePoint (0 : Fin d → ℤ) = 0 := by
    funext i
    simp [latticePoint]
  simp [actMat, h0, Matrix.transpose_transpose]

/-- The new labels and the pending family at `ω^R` are the permuted ones at `ω`. -/
theorem records_perm_labels_pending (hd : 1 ≤ d) {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d}
    {n : ℕ} (hrun : IsRunUpTo p kit P X run (n + 1))
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (R : PDE.Mat d)
    (hR : Homogenization.IsSignedPermutationMatrix R)
    (hupd : ∀ h ≤ n,
      (run.upd h (ω.perm R)).rho = actScalar R.transpose 0 (run.upd h ω).rho ∧
        (run.upd h (ω.perm R)).h = actMat R.transpose 0 (run.upd h ω).h) :
    let c := RepairCtx.ofRun p (good p kit run) run ω
    let cR := RepairCtx.ofRun p (good p kit run) run (ω.perm R)
    let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
    cR.newLabels n = (output.perm R).labels ∧ cR.pendingNext n = (output.perm R).pending :=
  perm_outputs hI hω R hR fun h hh =>
    normMoved_perm hd hR h (hrun.upd_representative h (by omega) ω)
      (hrun.upd_representative h (by omega) (ω.perm R))
      (by rw [(hupd h hh).1, actScalar_transpose_zero]; rfl)
      (by rw [(hupd h hh).2, actMat_transpose_zero]; rfl)

end IsotropicDrift.Construction

end
