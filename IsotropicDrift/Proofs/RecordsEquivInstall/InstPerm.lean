/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivInstall.InstShift
public import IsotropicDrift.Proofs.RecordsEquivariant.PermOutputs
import IsotropicDrift.Proofs.RecordsEquivariant.PermAlgebra
import IsotropicDrift.Proofs.RunExists.Perm

/-!
# The installation data under a signed permutation (`p.records`(v), Section 13)

The history of `ω^R` is the history of `ω` moved by `x ↦ Rᵗ x` as far as the data of the
installation at step `n` are concerned, when the updated pairs of the steps `h ≤ n` are permuted
(`p.update`(a)).
-/

@[expose] public section

open MeasureTheory Set PDE
open scoped ENNReal Matrix
open IsotropicDrift.UpdateCovariance

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The signed permutation `x ↦ Rᵗ x` as a motion of the covariance of the update. -/
noncomputable def permMo (R : Mat d) (hR : Homogenization.IsSignedPermutationMatrix R) :
    UpdCovMotion d := ⟨R.transpose, 0, hR.transpose⟩

theorem permMo_T (R : Mat d) (hR : Homogenization.IsSignedPermutationMatrix R) (y : Vec d) :
    (permMo R hR).T y = matVecMul R.transpose y := by
  have h0 : latticePoint (0 : Fin d → ℤ) = (0 : Vec d) := by
    funext i
    exact Int.cast_zero
  rw [(permMo R hR).T_eq_add]
  change matVecMul R.transpose y + latticePoint (0 : Fin d → ℤ) = _
  rw [h0, add_zero]

/-- The incoming residual at `ω^R` is `Rᵗ` of that at `ω`, composed with `R`, as a vector. -/
theorem eNew_perm_ae (hd : 1 ≤ d) {p : ConstructionParams d}
    {good : ℕ → (Fin d → ℤ) → Realization d → Prop} {run : Run d} {ω : Realization d}
    {R : Mat d} (hR : Homogenization.IsSignedPermutationMatrix R) (h : ℕ)
    (hF : (run.upd h ω).IsRepresentative) (hFz : (run.upd h (ω.perm R)).IsRepresentative)
    (hρ : (run.upd h (ω.perm R)).rho = ((run.upd h ω).perm R).rho)
    (hh : (run.upd h (ω.perm R)).h = ((run.upd h ω).perm R).h) :
    ∀ᵐ x ∂(volume : Measure (Vec d)),
      (RepairCtx.ofRun p good run (ω.perm R)).eNew h (matVecMul R.transpose x) =
        matVecMul R.transpose ((RepairCtx.ofRun p good run ω).eNew h x) := by
  obtain ⟨hdr, hdh⟩ := fieldPair_perm_gradients hd hR hF hFz hρ hh
  have hmp := (Homogenization.measurePreserving_matVecMul_signedPermutation
    hR.transpose).quasiMeasurePreserving
  have h1 := hmp.ae hdr
  have h2 := hmp.ae (ae_all_iff.2 fun i => ae_all_iff.2 fun j => hdh i j)
  filter_upwards [h1, h2] with x hx1 hx2
  change (run.upd h (ω.perm R)).drho (matVecMul R.transpose x) =
    ((run.upd h ω).perm R).drho (matVecMul R.transpose x) at hx1
  change ∀ i j, (run.upd h (ω.perm R)).dh i j (matVecMul R.transpose x) =
    ((run.upd h ω).perm R).dh i j (matVecMul R.transpose x) at hx2
  have hRR : R * R.transpose = 1 := hR.mul_transpose_self
  have hRy : matVecMul R (matVecMul R.transpose x) = x := matVecMul_transpose_self hR x
  funext j
  have ha : (ω.perm R).a (matVecMul R.transpose x) = R.transpose * ω.a x * R := by
    change R.transpose * ω.a (matVecMul R (matVecMul R.transpose x)) * R = _
    rw [hRy]
  have hb : ∀ m, (ω.perm R).b m (matVecMul R.transpose x) =
      matVecMul R.transpose (ω.b m x) := by
    intro m
    change matVecMul R.transpose (ω.b m (matVecMul R (matVecMul R.transpose x))) = _
    rw [hRy]
  have hr : (run.upd h (ω.perm R)).rho (matVecMul R.transpose x) = (run.upd h ω).rho x := by
    rw [hρ]
    change (run.upd h ω).rho (matVecMul R (matVecMul R.transpose x)) = _
    rw [hRy]
  have hg : (run.upd h (ω.perm R)).drho (matVecMul R.transpose x) =
      matVecMul R.transpose ((run.upd h ω).drho x) := by
    rw [hx1]
    change matVecMul R.transpose ((run.upd h ω).drho (matVecMul R (matVecMul R.transpose x))) = _
    rw [hRy]
  have hw : ∀ i j, (run.upd h (ω.perm R)).dh i j (matVecMul R.transpose x) =
      ∑ k, ∑ l, (R k i * R l j) • matVecMul R.transpose ((run.upd h ω).dh k l x) := by
    intro i j
    rw [hx2 i j]
    change ∑ k, ∑ l, (R k i * R l j) •
      matVecMul R.transpose ((run.upd h ω).dh k l (matVecMul R (matVecMul R.transpose x))) = _
    rw [hRy]
  simp only [RepairCtx.eNew, FieldPair.residual, gaugedDrift, RepairCtx.ofRun]
  rw [ha, hb, hr, hg]
  simp only [hw]
  exact perm_residual_eq hRR (ω.a x) ((run.upd h ω).drho x) (ω.b (p.S.m (h + 1)) x)
    ((run.upd h ω).rho x) (fun k l => (run.upd h ω).dh k l x) j

/-- The history of `ω^R` is the history of `ω` moved by `x ↦ Rᵗ x`, for the data of the
installation at step `n` (Section 13). -/
theorem instMoved_perm (hd : 1 ≤ d) {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hrun : IsRunUpTo p kit P X run (n + 1))
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) {R : Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R)
    (hupd : ∀ h ≤ n,
      (run.upd h (ω.perm R)).rho = actScalar R.transpose 0 (run.upd h ω).rho ∧
        (run.upd h (ω.perm R)).h = actMat R.transpose 0 (run.upd h ω).h) :
    (RepairCtx.ofRun p (good p kit run) run ω).InstMoved (permMo R hR) (Motion.perm R hR)
      (RepairCtx.ofRun p (good p kit run) run (ω.perm R)) n := by
  have hupd' : ∀ h ≤ n,
      (run.upd h (ω.perm R)).rho = ((run.upd h ω).perm R).rho ∧
        (run.upd h (ω.perm R)).h = ((run.upd h ω).perm R).h := fun h hh =>
    ⟨by rw [(hupd h hh).1, actScalar_transpose_zero]; rfl,
      by rw [(hupd h hh).2, actMat_transpose_zero]; rfl⟩
  have hnorm : ∀ h ≤ n, RepairCtx.NormMoved (Motion.perm R hR)
      (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run (ω.perm R)) h := fun h hh =>
    normMoved_perm hd hR h (hrun.upd_representative h (by omega) ω)
      (hrun.upd_representative h (by omega) (ω.perm R)) (hupd' h hh).1 (hupd' h hh).2
  have hmv := movedThrough_perm hI hω R hR hnorm
  have hnn := hupd n le_rfl
  have hRy (y : Vec d) : matVecMul R (matVecMul R.transpose y) = y :=
    matVecMul_transpose_self hR y
  have hr (y : Vec d) : (run.upd n (ω.perm R)).rho (matVecMul R.transpose y) =
      (run.upd n ω).rho y := by
    rw [hnn.1, actScalar_transpose_zero]
    change (run.upd n ω).rho (matVecMul R (matVecMul R.transpose y)) = _
    rw [hRy]
  have hh (y : Vec d) : (run.upd n (ω.perm R)).h (matVecMul R.transpose y) =
      R.transpose * (run.upd n ω).h y * R := by
    rw [hnn.2, actMat_transpose_zero]
    change R.transpose * (run.upd n ω).h (matVecMul R (matVecMul R.transpose y)) * R = _
    rw [hRy]
  refine ⟨fun x => (permMo_T R hR x).trans rfl, rfl, (hmv.stage n le_rfl).labels,
    RepairCtx.newLabels_move hmv, RepairCtx.admitted_move hmv, fun y => ?_, ?_, fun y => ?_,
    fun y => ?_⟩
  · rw [permMo_T]
    have ha : (ω.perm R).a (matVecMul R.transpose y) = R.transpose * ω.a y * R := by
      change R.transpose * ω.a (matVecMul R (matVecMul R.transpose y)) * R = _
      rw [hRy]
    change (run.upd n (ω.perm R)).rho (matVecMul R.transpose y) • (ω.perm R).a (matVecMul R.transpose y) -
      (run.upd n (ω.perm R)).h (matVecMul R.transpose y) = _
    rw [hr, hh, ha]
    change _ = R.transpose * ((run.upd n ω).rho y • ω.a y - (run.upd n ω).h y) *
      R.transpose.transpose
    rw [Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  · filter_upwards [eNew_perm_ae (p := p) (good := good p kit run) hd hR n
      (hrun.upd_representative n (by omega) ω)
      (hrun.upd_representative n (by omega) (ω.perm R)) (hupd' n le_rfl).1
      (hupd' n le_rfl).2] with y hy
    rw [permMo_T]
    exact hy
  · rw [permMo_T]
    exact hr y
  · rw [permMo_T]
    change _ = R.transpose * (run.upd n ω).h y * R.transpose.transpose
    rw [Matrix.transpose_transpose]
    exact hh y

end IsotropicDrift.Construction

end
