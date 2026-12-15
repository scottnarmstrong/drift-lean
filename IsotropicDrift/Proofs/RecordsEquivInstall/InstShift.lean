/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivInstall.Unit
public import IsotropicDrift.Proofs.RecordsEquivariant.UpdShift
import IsotropicDrift.Proofs.Cover.Stationary

/-!
# The installation data under a translation (`p.records`(v), Section 13)

The history of `ω(· + z)` is the history of `ω` moved by `x ↦ x - z` as far as the data of the
installation at step `n` are concerned, when the updated pairs of the steps `h ≤ n` are
translated (`p.update`(a)).
-/

@[expose] public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.UpdateCovariance

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem recinst_signed_one : Homogenization.IsSignedPermutationMatrix (1 : Mat d) :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun _ _ => Matrix.one_apply⟩

/-- The translation `x ↦ x - z` as a motion of the covariance of the update. -/
noncomputable def shiftMo (z : Fin d → ℤ) : UpdCovMotion d := ⟨1, -z, recinst_signed_one⟩

theorem shiftMo_T (z : Fin d → ℤ) (y : Vec d) : (shiftMo z).T y = y + -latticePoint z := by
  have hlp : latticePoint (-z) = -latticePoint z := by
    funext i
    change (((-z) i : ℤ) : ℝ) = -((z i : ℤ) : ℝ)
    rw [Pi.neg_apply, Int.cast_neg]
  rw [(shiftMo z).T_eq_add]
  change Matrix.mulVec (1 : Mat d) y + latticePoint (-z) = _
  rw [Matrix.one_mulVec, hlp]

theorem shiftMo_conj (z : Fin d → ℤ) (M : Mat d) :
    (shiftMo z).O * M * (shiftMo z).O.transpose = M := by
  change (1 : Mat d) * M * (1 : Mat d).transpose = M
  rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem shiftMo_vec (z : Fin d → ℤ) (v : Vec d) : matVecMul (shiftMo z).O v = v :=
  Matrix.one_mulVec v

/-- The incoming residual at `ω(· + z)` is the translate of that at `ω`, as a vector. -/
theorem eNew_shift_ae (hd : 1 ≤ d) {p : ConstructionParams d}
    {good : ℕ → (Fin d → ℤ) → Realization d → Prop} {run : Run d} {ω : Realization d}
    (z : Fin d → ℤ) (h : ℕ)
    (hF : (run.upd h ω).IsRepresentative) (hFz : (run.upd h (ω.shift z)).IsRepresentative)
    (hρ : (run.upd h (ω.shift z)).rho = shiftField z (run.upd h ω).rho)
    (hh : (run.upd h (ω.shift z)).h = shiftField z (run.upd h ω).h) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      (RepairCtx.ofRun p good run (ω.shift z)).eNew h (x + -latticePoint z) =
        (RepairCtx.ofRun p good run ω).eNew h x := by
  obtain ⟨hdr, hdh⟩ := fieldPair_shift_gradients hd z hF hFz hρ hh
  have hmp := (measurePreserving_add_right volume (-latticePoint z) :
    MeasurePreserving (fun x : Vec d => x + -latticePoint z) volume volume).quasiMeasurePreserving
  have h1 := hmp.ae hdr
  have h2 := hmp.ae (ae_all_iff.2 fun i => ae_all_iff.2 fun j => hdh i j)
  filter_upwards [h1, h2] with x hx1 hx2
  funext j
  have ha : (ω.shift z).a = shiftField z ω.a := rfl
  have hb : ∀ m, (ω.shift z).b m = shiftField z (ω.b m) := fun _ => rfl
  simp only [RepairCtx.eNew, FieldPair.residual, gaugedDrift, RepairCtx.ofRun,
    ha, hb, hx1, hx2, hρ, shiftField_apply_neg]

/-- The history of `ω(· + z)` is the history of `ω` moved by `x ↦ x - z`, for the data of the
installation at step `n` (Section 13). -/
theorem instMoved_shift (hd : 1 ≤ d) {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hrun : IsRunUpTo p kit P X run (n + 1))
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (z : Fin d → ℤ)
    (hupd : ∀ h ≤ n,
      (run.upd h (ω.shift z)).rho = shiftField z (run.upd h ω).rho ∧
        (run.upd h (ω.shift z)).h = shiftField z (run.upd h ω).h) :
    (RepairCtx.ofRun p (good p kit run) run ω).InstMoved (shiftMo z) (Motion.shift z)
      (RepairCtx.ofRun p (good p kit run) run (ω.shift z)) n := by
  have hnorm : ∀ h ≤ n, RepairCtx.NormMoved (Motion.shift z)
      (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run (ω.shift z)) h := fun h hh =>
    normMoved_shift hd z h (hrun.upd_representative h (by omega) ω)
      (hrun.upd_representative h (by omega) (ω.shift z)) (hupd h hh).1 (hupd h hh).2
  have hmv := movedThrough_shift hI hω z hnorm
  have hnn := hupd n le_rfl
  have ha : (ω.shift z).a = shiftField z ω.a := rfl
  refine ⟨fun x => (shiftMo_T z x).trans rfl, rfl, (hmv.stage n le_rfl).labels,
    RepairCtx.newLabels_move hmv, RepairCtx.admitted_move hmv, fun y => ?_, ?_, fun y => ?_,
    fun y => ?_⟩
  · rw [shiftMo_conj, shiftMo_T]
    simp only [RepairCtx.aNew, gaugedCoeff, RepairCtx.ofRun, hnn.1, hnn.2, ha,
      shiftField_apply_neg]
  · filter_upwards [eNew_shift_ae (p := p) (good := good p kit run) hd z n
      (hrun.upd_representative n (by omega) ω)
      (hrun.upd_representative n (by omega) (ω.shift z)) hnn.1 hnn.2] with y hy
    rw [shiftMo_T, shiftMo_vec]
    exact hy
  · rw [shiftMo_T]
    change (run.upd n (ω.shift z)).rho _ = _
    rw [hnn.1, shiftField_apply_neg]
    rfl
  · rw [shiftMo_conj, shiftMo_T]
    change (run.upd n (ω.shift z)).h _ = _
    rw [hnn.2, shiftField_apply_neg]
    rfl

end IsotropicDrift.Construction

end
