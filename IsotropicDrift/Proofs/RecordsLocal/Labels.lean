/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Proofs.RecordsLocal.Motion
import IsotropicDrift.Proofs.RecordsLocal.MotionAdmission
import IsotropicDrift.Proofs.RecordsLocal.ResidualMotion
import IsotropicDrift.Proofs.ContractionStep2.Combine

/-!
# `p.records`(v): the labels and the pending family under translations and signed permutations

The step `n → n + 1` commutes with integer translations and signed permutations on its
combinatorial output (Section 13). Besides the run prefix and `𝒮(i)`, `i ≤ n`, the step reads the
updated pairs `(ρ'_{k+1}, h'_{k+1})`, `k ≤ n`, through the tests (T2) and (T3). Their covariance
is a clause of `p.update`(a) and is not part of `𝒮`; the theorems here take that clause of the
statement `update_a`, written out, as a hypothesis.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem recLoc_runUpTo_of_le {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {N M : ℕ}
    (h : IsRunUpTo p kit P X run N) (hM : M ≤ N) : IsRunUpTo p kit P X run M where
  state_zero := h.state_zero
  sigma_zero := h.sigma_zero
  sigma_succ := fun i hi => h.sigma_succ i (hi.trans_le hM)
  step := fun i hi => h.step i (hi.trans_le hM)
  off := fun i hi => h.off i (hi.trans_le hM)
  state_representative := fun i hi => h.state_representative i (hi.trans hM)
  upd_representative := fun i hi => h.upd_representative i (hi.trans_le hM)

private theorem recLoc_generation_le {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n k : ℕ}
    (hRun : IsRunUpTo p kit P X run n) (hk : k ≤ n)
    (hInd : InductionHypothesis p kit P X run k) (ω : Realization d) :
    ∀ β ∈ (run.state k ω).labels, β.generation ≤ k := by
  intro β hβ
  by_cases hω : InRealizationSpace p.Lam ω
  · exact ((hInd.h2 ω hω).1.1.1 β hβ).2.2
  · have hinit : run.state k ω = State.initial := by
      cases k with
      | zero => exact hRun.state_zero ω
      | succ m => exact (hRun.off m (Nat.lt_of_succ_le hk) ω hω).1
    rw [hinit] at hβ
    exact (notMem_empty _ hβ).elim

private theorem recLoc_latticePoint_zsub (w z : Fin d → ℤ) :
    latticePoint (w - z) = latticePoint w + -latticePoint z := by
  funext i
  change ((w i - z i : ℤ) : ℝ) = (w i : ℝ) + -(z i : ℝ)
  rw [Int.cast_sub, sub_eq_add_neg]

/-- The history at `ω(· + z)` is the history at `ω` translated by `-z` (Section 13), given the
covariance of the updated pairs at `ω`. -/
theorem recLoc_motion_shift (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P X run (n + 1))
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i) (ω : Realization d) (z : Fin d → ℤ)
    (hupd : ∀ k ≤ n, (run.upd k (ω.shift z)).rho = shiftField z (run.upd k ω).rho ∧
      (run.upd k (ω.shift z)).h = shiftField z (run.upd k ω).h) :
    RecordsMotion n (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run (ω.shift z))
      (Homeomorph.addRight (-latticePoint z)) where
  p := rfl
  norm x y := congrArg PDE.vecEuclideanNorm (add_sub_add_right_eq_sub x y (-latticePoint z))
  image_cube x r := by
    ext y
    obtain ⟨y, rfl⟩ := (Homeomorph.addRight (-latticePoint z)).surjective y
    rw [(Homeomorph.addRight (-latticePoint z)).injective.mem_set_image]
    change y ∈ cube x r ↔ y + -latticePoint z ∈ cube (x + -latticePoint z) r
    simp only [cube, Set.mem_pi, mem_univ, forall_const, mem_Ioo, Pi.add_apply]
    exact forall_congr' fun i => ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
      fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩
  preserving := measurePreserving_add_right volume (-latticePoint z)
  lattice w := ⟨w - z, recLoc_latticePoint_zsub w z⟩
  lattice_symm w' := ⟨w' + z, by
    change latticePoint w' = latticePoint (w' + z) + -latticePoint z
    rw [← recLoc_latticePoint_zsub, add_sub_cancel_right]⟩
  good k hk w w' hw := by
    have hw' : w' = w - z := by
      have h : latticePoint w' = latticePoint (w - z) :=
        hw.trans (recLoc_latticePoint_zsub w z).symm
      funext i
      exact Int.cast_injective (α := ℝ) (congrFun h i)
    have h := (hInd k hk).h1_events.2.1 z w' ω
    rw [hw', sub_add_cancel] at h
    rw [hw']
    exact h
  labels k hk := ((hInd k hk).h1_state.2.1 z ω).2.2.1
  pending k hk := by
    refine ((hInd k hk).h1_state.2.1 z ω).2.2.2.trans ?_
    have he : (fun x : PDE.Vec d => x - latticePoint z) =
        Homeomorph.addRight (-latticePoint z) :=
      funext fun x => sub_eq_add_neg _ _
    change PendingEntry.mapCenters (fun x => x - latticePoint z) '' _ = _
    rw [he]
    rfl
  rho k hk x := by
    have h := congrFun ((hInd k hk).h1_state.2.1 z ω).1 (x + -latticePoint z)
    refine h.trans ?_
    change (run.state k ω).fields.rho (x + -latticePoint z + latticePoint z) = _
    rw [neg_add_cancel_right]
    rfl
  generation k hk := recLoc_generation_le hRun (hk.trans (Nat.le_succ n)) (hInd k hk) ω
  residual k hk := by
    have hk' : k < n + 1 := Nat.lt_succ_of_le hk
    have h := recLoc_residual_shift (by omega : 1 ≤ d) z (hRun.upd_representative k hk' ω)
      (hRun.upd_representative k hk' (ω.shift z)) (hupd k hk).1 (hupd k hk).2 ω (p.S.m (k + 1))
    filter_upwards [h] with x hx
    change PDE.vecEuclideanNorm ((run.upd k (ω.shift z)).residual (ω.shift z) (p.S.m (k + 1))
        (x + -latticePoint z)) =
      PDE.vecEuclideanNorm ((run.upd k ω).residual ω (p.S.m (k + 1)) x)
    rw [← sub_eq_add_neg, hx]

private theorem recLoc_signed_coord {R : PDE.Mat d} {π : Equiv.Perm (Fin d)} {s : Fin d → ℝ}
    (hR : ∀ i j, R i j = if i = π j then s j else 0) (x : PDE.Vec d) (i : Fin d) :
    PDE.matVecMul R x (π i) = s i * x i := by
  classical
  change ∑ j, R (π i) j * x j = _
  rw [Finset.sum_eq_single i]
  · rw [hR, ite_eq_left rfl]
  · intro j _ hji
    rw [hR, ite_eq_right (fun h => hji (π.injective h.symm)), zero_mul]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

private theorem recLoc_signed_cube_mem {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (x y : PDE.Vec d) (r : ℝ) :
    PDE.matVecMul R y ∈ cube (PDE.matVecMul R x) r ↔ y ∈ cube x r := by
  obtain ⟨π, s, hs, hπ⟩ := hR
  simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo]
  refine (π.surjective.forall (p := fun i =>
    PDE.matVecMul R x i - r / 2 < PDE.matVecMul R y i ∧
      PDE.matVecMul R y i < PDE.matVecMul R x i + r / 2)).trans ?_
  apply forall_congr'
  intro i
  rw [recLoc_signed_coord hπ x i, recLoc_signed_coord hπ y i]
  rcases hs i with h | h
  · rw [h, one_mul, one_mul]
  · rw [h, neg_one_mul, neg_one_mul]
    exact ⟨fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩,
      fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩⟩

private theorem recLoc_signed_lattice {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (z : Fin d → ℤ) :
    ∃ z' : Fin d → ℤ, latticePoint z' = PDE.matVecMul R (latticePoint z) := by
  classical
  obtain ⟨π, s, hs, hπ⟩ := hR
  refine ⟨fun i => if s (π.symm i) = 1 then z (π.symm i) else -z (π.symm i), ?_⟩
  funext i
  obtain ⟨j, rfl⟩ := π.surjective i
  rw [recLoc_signed_coord hπ (latticePoint z) j]
  change ((if s (π.symm (π j)) = 1 then z (π.symm (π j))
    else -z (π.symm (π j)) : ℤ) : ℝ) = s j * (z j : ℝ)
  rw [π.symm_apply_apply]
  rcases hs j with h | h
  · simp only [h, ite_true, one_mul]
  · simp only [h, neg_one_mul]
    norm_num

private theorem recLoc_signed_norm {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (x : PDE.Vec d) :
    PDE.vecEuclideanNorm (PDE.matVecMul R x) = PDE.vecEuclideanNorm x := by
  obtain ⟨π, s, hs, hπ⟩ := hR
  simp only [PDE.vecEuclideanNorm, PDE.vecNormSq_eq_sum_sq]
  congr 1
  calc
    _ = ∑ i, (PDE.matVecMul R x (π i)) ^ 2 := (Equiv.sum_comp π _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [recLoc_signed_coord hπ x i]
      rcases hs i with h | h <;> simp only [h, one_mul, neg_one_mul, neg_sq]

/-- The history at `ω^R` is the history at `ω` moved by `Rᵗ` (Section 13), given the covariance
of the updated pairs at `ω`. -/
theorem recLoc_motion_perm (hd : 3 ≤ d) {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P X run (n + 1))
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i) {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) (ω : Realization d)
    (hupd : ∀ k ≤ n, (run.upd k (ω.perm R)).rho = actScalar R.transpose 0 (run.upd k ω).rho ∧
      (run.upd k (ω.perm R)).h = actMat R.transpose 0 (run.upd k ω).h) :
    RecordsMotion n (RepairCtx.ofRun p (good p kit run) run ω)
      (RepairCtx.ofRun p (good p kit run) run (ω.perm R))
      (Homogenization.signedPermutationHomeomorph R hR).symm := by
  have hRt : Homogenization.IsSignedPermutationMatrix R.transpose := hR.transpose
  have hRR : R.transpose * R = 1 := hR.transpose_mul_self
  have hRR' : R * R.transpose = 1 := hR.mul_transpose_self
  set e := (Homogenization.signedPermutationHomeomorph R hR).symm with hedef
  have he (x : PDE.Vec d) : e x = PDE.matVecMul R.transpose x := rfl
  have hback (x : PDE.Vec d) : PDE.matVecMul R (e x) = x :=
    (Homogenization.signedPermutationHomeomorph R hR).apply_symm_apply x
  have hnorm (x y : PDE.Vec d) :
      PDE.vecEuclideanNorm (e x - e y) = PDE.vecEuclideanNorm (x - y) := by
    have h : e x - e y = PDE.matVecMul R.transpose (x - y) :=
      (Matrix.mulVec_sub R.transpose x y).symm
    rw [h, recLoc_signed_norm hRt]
  refine
    { p := rfl
      norm := hnorm
      image_cube := ?_
      preserving := Homogenization.measurePreserving_matVecMul_signedPermutation hRt
      lattice := fun w => recLoc_signed_lattice hRt w
      lattice_symm := ?_
      good := ?_
      labels := fun k hk => ((hInd k hk).h1_state.2.2 R hR ω).2.2.1
      pending := fun k hk => ((hInd k hk).h1_state.2.2 R hR ω).2.2.2
      rho := ?_
      generation := fun k hk =>
        recLoc_generation_le hRun (hk.trans (Nat.le_succ n)) (hInd k hk) ω
      residual := ?_ }
  · intro x r
    ext y
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image]
    exact (recLoc_signed_cube_mem hRt x y r).symm
  · intro w'
    obtain ⟨w, hw⟩ := recLoc_signed_lattice hR w'
    refine ⟨w, ?_⟩
    rw [hw]
    exact ((Homogenization.signedPermutationHomeomorph R hR).symm_apply_apply _).symm
  · intro k hk w w' hw
    refine (hInd k hk).h1_events.2.2 R hR w' w ?_ ω
    rw [hw, hback]
  · intro k hk x
    have h := congrFun ((hInd k hk).h1_state.2.2 R hR ω).1 (e x)
    refine h.trans ?_
    change (run.state k ω).fields.rho (PDE.matVecMul R (e x)) = _
    rw [hback]
    rfl
  · intro k hk
    have hk' : k < n + 1 := Nat.lt_succ_of_le hk
    have h := recLoc_residual_perm (by omega : 1 ≤ d) hR (hRun.upd_representative k hk' ω)
      (hRun.upd_representative k hk' (ω.perm R)) (hupd k hk).1 (hupd k hk).2 ω (p.S.m (k + 1))
    filter_upwards [h] with x hx
    change PDE.vecEuclideanNorm ((run.upd k (ω.perm R)).residual (ω.perm R) (p.S.m (k + 1))
        (PDE.matVecMul R.transpose x)) =
      PDE.vecEuclideanNorm ((run.upd k ω).residual ω (p.S.m (k + 1)) x)
    rw [hx, recLoc_signed_norm hRt]

/-- **`p.records`(v), translations: labels and pending family** (Section 13), from the translation
covariance of the updated pairs (the second clause of the statement `update_a`). The conclusion is
the labels and pending part of the statement `records_equivariant`. -/
theorem records_labels_shift_of_update_cov (hd : 3 ≤ d)
    (h_update_shift :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
          (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
          (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ (ω : Realization d) (z : Fin d → ℤ),
        InRealizationSpace p.Lam ω → InRealizationSpace p.Lam (ω.shift z) →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let cz := RepairCtx.ofRun p (good p kit run) run (ω.shift z)
        let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
        cz.newLabels n = (output.shift z).labels ∧
          cz.pendingNext n = (output.shift z).pending := by
  refine h_update_shift.mono ?_
  intro p kit Ω _ P X h run n hRun hInd ω z hω _
  have hupd : ∀ k ≤ n, (run.upd k (ω.shift z)).rho = shiftField z (run.upd k ω).rho ∧
      (run.upd k (ω.shift z)).h = shiftField z (run.upd k ω).h := by
    intro k hk
    have hk' : k < n + 1 := Nat.lt_succ_of_le hk
    exact h run k (recLoc_runUpTo_of_le hRun hk'.le) (fun i hi => hInd i (hi.trans hk))
      (fun ω' hω' => (hRun.step k hk' ω' hω').1) z ω hω
  have M := recLoc_motion_shift hd hRun hInd ω z hupd
  refine ⟨(M.newLabels_eq le_rfl).trans rfl, (M.pendingNext_eq le_rfl).trans ?_⟩
  have he : (fun x : PDE.Vec d => x - latticePoint z) =
      Homeomorph.addRight (-latticePoint z) :=
    funext fun x => sub_eq_add_neg _ _
  change _ = PendingEntry.mapCenters (fun x => x - latticePoint z) '' _
  rw [he]

/-- **`p.records`(v), signed permutations: labels and pending family** (Section 13), from the
permutation covariance of the updated pairs (the third clause of the statement `update_a`). The
conclusion is the labels and pending part of the statement `records_perm_equivariant`. -/
theorem records_labels_perm_of_update_cov (hd : 3 ≤ d)
    (h_update_perm :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
            (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
            (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ (R : PDE.Mat d), Homogenization.IsSignedPermutationMatrix R →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam (ω.perm R) →
          let c := RepairCtx.ofRun p (good p kit run) run ω
          let cR := RepairCtx.ofRun p (good p kit run) run (ω.perm R)
          let output : State d := ⟨FieldPair.one, c.newLabels n, c.pendingNext n⟩
          cR.newLabels n = (output.perm R).labels ∧
            cR.pendingNext n = (output.perm R).pending := by
  refine h_update_perm.mono ?_
  intro p kit Ω _ P X h run n hRun hInd R hR ω hω _
  have hupd : ∀ k ≤ n, (run.upd k (ω.perm R)).rho = actScalar R.transpose 0 (run.upd k ω).rho ∧
      (run.upd k (ω.perm R)).h = actMat R.transpose 0 (run.upd k ω).h := by
    intro k hk
    have hk' : k < n + 1 := Nat.lt_succ_of_le hk
    exact h run k (recLoc_runUpTo_of_le hRun hk'.le) (fun i hi => hInd i (hi.trans hk))
      (fun ω' hω' => (hRun.step k hk' ω' hω').1) R hR ω hω
  have M := recLoc_motion_perm hd hRun hInd hR ω hupd
  exact ⟨M.newLabels_eq le_rfl, M.pendingNext_eq le_rfl⟩

end IsotropicDrift.Construction

end
