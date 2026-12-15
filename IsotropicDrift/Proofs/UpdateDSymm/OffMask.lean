/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDSymm.MoveData
public import IsotropicDrift.Proofs.RecordsEquivariant.Outputs
import IsotropicDrift.Proofs.RecordsEquivariant.Moved

/-!
# The mask `𝒫_n^-` off the realization space moves with the realization (Section 13)

For a realization `ω` outside the realization space the states of the run are the initial state
and the updated pairs of the steps `h < n` are `(1, 0)`; the mask `𝒫_n^-` is then a function of the
good events of the dates `≤ n` and of the drift `b_{m_{h+1}}`, `h < n`, through the records of the
repair. `mask_move_of_off`: it moves with a motion `g` when the stage data of the run move at
every stage `h ≤ n` (`RunMoved`). The incoming residual of the stage `n` itself is not read by
`𝒫_n^-`, so no hypothesis on `run.upd n` is needed (`mask_move_lt`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance PDE

variable {d : ℕ}

/-- The motion `g` as a motion of the records. -/
@[expose] noncomputable def _root_.IsotropicDrift.UpdateCovariance.UpdCovMotion.toMotion
    (g : UpdCovMotion d) : Motion d :=
  ⟨g.T, g.norm_T_sub, g.image_cube, g.measurePreserving⟩

theorem toMotion_e (g : UpdCovMotion d) (x : Vec d) : g.toMotion.e x = g.T x := rfl

variable {M : Motion d} {ℓ : (Fin d → ℤ) → (Fin d → ℤ)} {c cz : RepairCtx d} {n : ℕ}

/-- The mask at stage `n` moves with the history if the stages `≤ n` and the residuals of the
steps `< n` do (the residual of the step `n` is not read by `𝒫_n^-`). -/
theorem mask_move_lt (hp : cz.p = c.p) (hl : LatticeMap M ℓ)
    (hst : ∀ h ≤ n, c.MovedAt M ℓ cz h)
    (hgen : ∀ h ≤ n, ∀ β ∈ (c.st h).labels, β.generation ≤ h)
    (hnorm : ∀ h < n, RepairCtx.NormMoved M c cz h) : cz.mask n = M.e '' c.mask n := by
  have hT : ∀ m < n, c.MovedThrough M ℓ cz m := fun m hm =>
    ⟨hp, hl, fun h hh => hst h (by omega), fun h hh => hgen h (by omega),
      fun h hh => hnorm h (by omega)⟩
  have hact : ∀ m ≤ n, cz.activeAfter m = M.moveRecord '' c.activeAfter m := by
    intro m
    induction m with
    | zero => intro _; exact RepairCtx.recordsOfDate_eq hp hl (hst 0 (Nat.zero_le _))
    | succ m ih =>
      intro hm
      rw [RepairCtx.activeAfter, RepairCtx.activeAfter, ih (Nat.le_of_succ_le hm),
        RepairCtx.admittedWith_move (hT m (by omega)),
        RepairCtx.recordsOfDate_eq hp hl (hst (m + 1) hm), image_union, RepairCtx.staysFrom_move]
  have hm := hst n le_rfl
  ext x
  obtain ⟨x, rfl⟩ := M.e.surjective x
  rw [M.e.injective.mem_set_image]
  unfold RepairCtx.mask
  simp only [mem_ofPred_eq, hact n le_rfl, exists_mem_image]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨B', hB', hx⟩
    obtain ⟨B, rfl, hB⟩ := (RepairCtx.isBase_move_iff hp q _ B').1 hB'
    exact ⟨B, hB, by rwa [RepairCtx.regionAt_move hm.holes, M.e.injective.mem_set_image] at hx⟩
  · rintro ⟨B, hB, hx⟩
    exact ⟨_, (RepairCtx.isBase_move hp q _ B).2 hB, by
      rw [RepairCtx.regionAt_move hm.holes, M.e.injective.mem_set_image]; exact hx⟩

theorem residual_one_apply (ω : Realization d) (m : ℕ) (x : Vec d) :
    FieldPair.residual FieldPair.one ω m x = ω.b m x := by
  funext j
  simp only [FieldPair.residual, gaugedDrift, FieldPair.one, matVecMul, Pi.zero_apply,
    mul_zero, one_mul, Finset.sum_const_zero, sub_zero, zero_add]

/-- Off the realization space the states of the run are initial. -/
theorem state_eq_initial_of_off {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hrun : IsRunUpTo p kit P X run n) {ω : Realization d} (hω : ¬ InRealizationSpace p.Lam ω)
    {h : ℕ} (hh : h ≤ n) : run.state h ω = State.initial := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · exact hrun.state_zero ω
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    exact (hrun.off m (by omega) ω hω).1

/-- **The mask off the realization space moves with the realization** (Section 13). -/
theorem mask_move_of_off {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hrun : IsRunUpTo p kit P X run n) {g : UpdCovMotion d} {ω ω' : Realization d}
    (hω : ¬ InRealizationSpace p.Lam ω) (hω' : ¬ InRealizationSpace p.Lam ω')
    (hM : ∀ h ≤ n, RunMoved p kit run h g ω ω') :
    (RepairCtx.ofRun p (good p kit run) run ω').mask n =
      g.T '' (RepairCtx.ofRun p (good p kit run) run ω).mask n := by
  have hgen : ∀ h ≤ n, ∀ β ∈ (run.state h ω).labels, β.generation ≤ h := by
    intro h hh β hβ
    rw [state_eq_initial_of_off hrun hω hh] at hβ
    exact (Set.notMem_empty _ hβ).elim
  refine mask_move_lt (M := g.toMotion) (ℓ := g.lat) (c := RepairCtx.ofRun p (good p kit run) run ω)
    (cz := RepairCtx.ofRun p (good p kit run) run ω') rfl
    ⟨g.lat.surjective, fun y => g.latticePoint_lat y⟩ (fun h hh => ?_) hgen (fun h hh => ?_)
  · have hMh := hM h hh
    refine ⟨?_, ?_, hMh.labels, hMh.rho, hMh.good⟩
    · change holes p (run.state h ω').labels = _
      rw [hMh.labels]
      exact moveHole_holes p g.toMotion _ h (hgen h hh)
    · refine hMh.pending.trans (image_congr fun e _ => ?_)
      rw [g.pentry_eq_mapCenters, g.toMotion.movePending_eq_mapCenters]
      rfl
  · refine Filter.Eventually.of_forall fun x => ?_
    have h1 : (RepairCtx.ofRun p (good p kit run) run ω).upd h = FieldPair.one :=
      (hrun.off h (by omega) ω hω).2.1
    have h2 : (RepairCtx.ofRun p (good p kit run) run ω').upd h = FieldPair.one :=
      (hrun.off h (by omega) ω' hω').2.1
    change vecEuclideanNorm (((RepairCtx.ofRun p (good p kit run) run ω').upd h).residual ω'
        (p.S.m (h + 1)) (g.T x)) =
      vecEuclideanNorm (((RepairCtx.ofRun p (good p kit run) run ω).upd h).residual ω
        (p.S.m (h + 1)) x)
    rw [h1, h2, residual_one_apply, residual_one_apply, (hM 0 (Nat.zero_le _)).b, g.norm_O]

end IsotropicDrift.Construction

end
