/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.InstallI.Outside
import IsotropicDrift.Proofs.InductionStep.EventsLocal

/-!
# `p.records`, step 1: the outputs `t ≤ 8` (Section 13)

For `t = n + 1 ≤ 8` there are no holes and no groups, so `I_n(B) = B = I_t(B)`, no record expires,
and `𝒫_n^- = ⋃𝒫_t`; `𝒩_t = ∅` (Section 13). The facts are deterministic statements about the history
`c`, with the hypothesis that the hierarchies at stages `n` and `n + 1` are empty.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- No labels, no holes. -/
theorem recordsSeal_holes_empty (p : ConstructionParams d) : holes p (∅ : Set (Label d)) = ∅ := by
  have hempty (n k : ℕ) : insertionSteps 2.50 (∅ : Set (LBall d)) n k = ∅ := by
    induction k with
    | zero => rfl
    | succ k ih => simp [insertionSteps, ih]
  simp [holes, holeSet, rootedComponents, obstacleBalls, retained, holeList,
    insertionFrom, hempty, IsRootIn]

/-- At outputs `t ≤ 8` no group is admitted (Section 13). -/
theorem recordsSeal_admitted_empty (c : RepairCtx d) {n : ℕ} (hn : n + 1 ≤ 8) :
    c.admitted n = ∅ := by
  refine eq_empty_of_forall_notMem fun γ hγ => ?_
  have := hγ.1
  omega

theorem recordsSeal_newRegion_empty (c : RepairCtx d) {n : ℕ} (hn : n + 1 ≤ 8) :
    c.newRegion n = ∅ := by
  simp [RepairCtx.newRegion, recordsSeal_admitted_empty c hn]

theorem recordsSeal_newLabels_empty (c : RepairCtx d) {n : ℕ} (hn : n + 1 ≤ 8) :
    c.newLabels n = ∅ := by
  simp [RepairCtx.newLabels, recordsSeal_admitted_empty c hn]

theorem recordsSeal_stays_eq (c : RepairCtx d) {n : ℕ} (hn : n + 1 ≤ 8) :
    c.stays n = c.activeAfter n := by
  ext q
  simp only [RepairCtx.stays, staysFrom, recordsSeal_admitted_empty c hn, mem_empty_iff_false,
    false_imp_iff, implies_true, and_true, mem_ofPred_eq, and_iff_left_iff_imp]
  intro _
  omega

theorem recordsSeal_omissions_empty (c : RepairCtx d) {n : ℕ} (hn : n + 1 ≤ 8) :
    c.omissions n = ∅ := by
  refine eq_empty_of_forall_notMem fun e he => ?_
  have := he.1
  omega

/-- `region ∅ B = B`. -/
theorem recordsSeal_region_empty (B : Set (PDE.Vec d)) : region (∅ : Set (Hole d)) B = B := by
  simp [region]

/-- For `t ≤ 8` the mask is the pending material (`𝒫_n^- = ⋃𝒫_t`). -/
theorem recordsSeal_mask_eq_pending (c : RepairCtx d) {n : ℕ} (hn : n + 1 ≤ 8)
    (h0 : c.holes n = ∅) (h1 : c.holes (n + 1) = ∅) :
    c.mask n = pendingMaterial (c.holes (n + 1)) (c.pendingNext n) := by
  ext x
  simp only [RepairCtx.mask, RepairCtx.regionAt, h0, recordsSeal_region_empty, mem_ofPred_eq,
    pendingMaterial, h1, mem_iUnion, exists_prop, RepairCtx.pendingNext,
    recordsSeal_omissions_empty c hn, union_empty, RepairCtx.continuing, recordsSeal_stays_eq c hn]
  constructor
  · rintro ⟨q, hq, B, ⟨y, r, hy, rfl⟩, hx⟩
    exact ⟨_, ⟨q, hq, y, r, hy, rfl⟩, hx⟩
  · rintro ⟨e, ⟨q, hq, y, r, hy, rfl⟩, hx⟩
    exact ⟨q, hq, _, ⟨y, r, hy, rfl⟩, hx⟩

/-- With no admitted group the installed pair has residual `e'_t` a.e. -/
theorem recordsSeal_residual_of_no_group (hd : 3 ≤ d) (c : RepairCtx d) (kit : Kit d) {n : ℕ}
    (hn : n + 1 ≤ 8) (hUpd : (c.upd n).IsRepresentative) {next : FieldPair d}
    (hs : c.InstallRel kit n next) :
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      gaugedDrift c.ω.a (c.ω.b (c.p.S.m (n + 1))) next.rho next.drho next.dh x = c.eNew n x := by
  obtain ⟨hnext, w, -, hρ, hh⟩ := hs
  filter_upwards [c.residual_off_balls hd kit n hUpd hnext w hρ hh] with x hx
  exact hx (by simp [recordsSeal_admitted_empty c hn])

/-- The normalized norm of the residual is unchanged by an a.e. change of the function. -/
theorem recordsSeal_avgLpNorm_congr {U : Set (PDE.Vec d)} {q : ENNReal} {f g : PDE.Vec d → ℝ}
    (h : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), f x = g x) : avgLpNorm q U f = avgLpNorm q U g :=
  eLpNorm_congr_ae (Measure.ae_smul_measure (ae_restrict_of_ae h) _)

/-- (H4)(b) at stage `m` from the bound for an a.e. equal field `e'` (Section 13). -/
theorem recordsSeal_residualBound_of_ae (p : ConstructionParams d) (D : Set (Hole d)) (m : ℕ)
    (st : State d) (ω : Realization d) (z : Fin d → ℤ) (e' : PDE.Vec d → PDE.Vec d)
    (hres : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), st.residual ω (p.S.m m) x = e' x)
    (hbound : ∀ x : PDE.Vec d, cube x (p.S.r m) ⊆ cube (latticePoint z) (4 * p.S.r m) →
      ENNReal.ofReal (p.S.r m) * avgLpNorm (2 * d : ℕ) (cube x (p.S.r m))
          ((pendingMaterial D st.pending)ᶜ.indicator fun y => PDE.vecEuclideanNorm (e' y)) ≤
        ENNReal.ofReal (p.S.eps m * p.S.bigL m ^ (-(5 / 4 : ℝ)))) :
    ResidualBoundAt p D m st ω z := by
  intro x hx
  refine le_of_eq_of_le ?_ (hbound x hx)
  congr 1
  refine recordsSeal_avgLpNorm_congr ?_
  filter_upwards [hres] with y hy
  by_cases hy' : y ∈ pendingMaterial D st.pending <;> simp [hy', hy]

end IsotropicDrift.Construction.RecordsSeal

end
