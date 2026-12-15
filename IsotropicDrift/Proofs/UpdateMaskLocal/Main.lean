/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMaskLocal.Meeting
public import IsotropicDrift.Construction.Events
import IsotropicDrift.Proofs.RunUnique.Mask
import IsotropicDrift.Proofs.RunUnique.AEEq

/-!
# Deterministic locality of the update inputs (Section 11)

On a run with the induction prefix, the mask `𝒫_n^-`, the selection, `E' = ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)`,
`f_0 = 1_{E'} e_n` and the records meeting an open set `U` are determined by the stage states and
good events on `U^{(C₁ N_{n+8} r_n)}`, `C₁ = 1300 √d` (`update_inputs_local`).

`maskLoc_truncated_mask_eq` is the agreement of the mask of `substepAt` (good events of dates
`≤ n` only) with the mask `RepairCtx.ofRun p (good p kit run) run ω` of `UpdateRel`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **The two masks agree** (Section 13): the mask `𝒫_n^-` of the history with the good events of dates
`j ≤ n` given by `G` (as in `substepAt`) is the mask of the history with the good events of the
run, whenever `G j` is the good event of date `j`. The mask reads the states through `n`, the
updates before `n` and the good events of dates `≤ n` only (`RepairCtx.PrefixAEEq.mask_eq`). -/
theorem maskLoc_truncated_mask_eq (p : ConstructionParams d) (kit : Kit d) (run : Run d) (n : ℕ)
    (G : ∀ j, j ≤ n → (Fin d → ℤ) → Realization d → Prop)
    (hG : ∀ j (hj : j ≤ n) w ω', G j hj w ω' ↔ good p kit run j w ω') (ω : Realization d) :
    (RepairCtx.ofRun p (fun j w ω' => if h : j ≤ n then G j h w ω' else False) run ω).mask n =
      (RepairCtx.ofRun p (good p kit run) run ω).mask n := by
  refine RepairCtx.PrefixAEEq.mask_eq ⟨rfl, rfl, fun j _ => State.AEEq.rfl _, fun j hj => ?_,
    fun j _ => FieldPair.AEEq.rfl _⟩
  funext w
  simp only [RepairCtx.ofRun, dite_eq_left hj]
  exact propext (hG j hj w ω)

/-- The mask used by `substepAt` is the mask of `UpdateRel` for the run (`G = good`). -/
theorem maskLoc_substepAt_mask_eq (p : ConstructionParams d) (kit : Kit d) (run : Run d) (n : ℕ)
    (ω : Realization d) :
    (RepairCtx.ofRun p
      (fun j w ω' => if h : j ≤ n then (fun j (_ : j ≤ n) => good p kit run j) j h w ω'
        else False) run ω).mask n = (RepairCtx.ofRun p (good p kit run) run ω).mask n :=
  maskLoc_truncated_mask_eq p kit run n _ (fun _ _ _ _ => Iff.rfl) ω

/-- **Deterministic locality of the update inputs** (Section 11). Two realizations of a run with
the induction prefix whose stage states, good events and `a`, `b_m` (`m ≤ m_n`) agree on
`V = U^{(R)}`, `R = 1300 √d N_{n+8} r_n`, have on the open set `U`:
(1) the same records of date `n` and the same records active after output `n` meeting `U`;
(2) the same mask `𝒫_n^-`;
(3) the same set `E' = ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)`;
(4) the same selected holes meeting `U`;
(5) the same `f_0 = 1_{E'} e_n`, almost everywhere on `U`;
(6) the same passing holes meeting `U`, if `b_{m_{n+1}}` also agrees almost everywhere on `V`. -/
theorem update_inputs_local (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω ω' : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let c' := RepairCtx.ofRun p (good p kit run) run ω'
        ∀ U : Set (PDE.Vec d), IsOpen U →
          c.AgreeBelow c'
            (thicken (1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n) U) n →
          ({q ∈ c.recordsOfDate n | (c.cluster q ∩ U).Nonempty} =
            {q ∈ c'.recordsOfDate n | (c'.cluster q ∩ U).Nonempty} ∧
          {q ∈ c.activeAfter n | (c.cluster q ∩ U).Nonempty} =
            {q ∈ c'.activeAfter n | (c'.cluster q ∩ U).Nonempty}) ∧
          c.mask n ∩ U = c'.mask n ∩ U ∧
          (∀ x ∈ U, x ∈ (c.mask n ∪ holeUnion p (c.st n))ᶜ ↔
            x ∈ (c'.mask n ∪ holeUnion p (c'.st n))ᶜ) ∧
          (∀ D : Hole d, (D.carrier ∩ U).Nonempty →
            (IsSelectedHole p n (c.mask n) (c.st n) c.ω D ↔
              IsSelectedHole p n (c'.mask n) (c'.st n) c'.ω D)) ∧
          vecIndicator (c.mask n ∪ holeUnion p (c.st n))ᶜ
              ((c.st n).residual c.ω (p.S.m n)) =ᵐ[volume.restrict U]
            vecIndicator (c'.mask n ∪ holeUnion p (c'.st n))ᶜ
              ((c'.st n).residual c'.ω (p.S.m n)) ∧
          ((∀ᵐ x ∂(volume.restrict
              (thicken (1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n) U)),
              c.ω.b (p.S.m (n + 1)) x = c'.ω.b (p.S.m (n + 1)) x) →
            ∀ D : Hole d, (D.carrier ∩ U).Nonempty →
              (IsPassingHole p n (c.mask n) (c.st n) c.ω D ↔
                IsPassingHole p n (c'.mask n) (c'.st n) c'.ω D)) := by
  refine forConstructionsK_of_recLocScales hd ?_
  intro p hs kit Ω _ P X run n hRun hInd ω ω' hω hω' c c' U hU hag
  have A : MaskAgree c c' U (1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n) n :=
    maskAgree_of_agreeBelow hs hRun hInd hω hω' hU hag
  have hR : 1300 * c.maskUnit n ≤ 1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n :=
    have hmu : c.maskUnit n = Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n := rfl
    le_of_eq (by rw [hmu]; ring)
  refine ⟨⟨A.recordsOfDate_meeting_eq (by linarith only [hR, A.maskUnit_pos (n := n)]),
    A.activeAfter_meeting_eq (by linarith only [hR, A.maskUnit_pos (n := n)])⟩,
    A.mask_inter_eq (by linarith only [hR, A.maskUnit_pos (n := n)]),
    fun x hx => A.mem_trialSet_iff (by linarith only [hR, A.maskUnit_pos (n := n)]) hx,
    fun D hD => A.isSelectedHole_iff hR hag hD,
    A.f0_ae_eq hU.measurableSet (by linarith only [hR, A.maskUnit_pos (n := n)]) hag,
    fun hb D hD => A.isPassingHole_iff hR hag hb hD⟩

end IsotropicDrift.Construction

end
