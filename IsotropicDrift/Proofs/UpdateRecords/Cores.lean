/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateRecords.Prefix
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Proofs.UpdateRecords.History
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.UpdateRecords.Clusters
import IsotropicDrift.Proofs.UpdateRecords.Records
import IsotropicDrift.Proofs.UpdateRecords.Pending
import IsotropicDrift.Proofs.UpdateRecords.Mask
import IsotropicDrift.Proofs.UpdateRecords.Sizes
import IsotropicDrift.Proofs.ContractionStep.Stopping
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Repair.InputScales

/-!
# The records along a run, at parameters satisfying the thresholds (Section 11)

(R1)–(R4), (R6) and (R7) for one set of parameters with `Facts`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction.UpdateRecords

open IsotropicDrift.Construction

variable {d : ℕ}

section Cores

variable {p : ConstructionParams d} {kit : Kit d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Realization d} {run : Run d} {n : ℕ} (hF : Facts p)
  (hRun : IsRunUpTo p kit P X run n) (hInd : InductionHypothesis p kit P X run n)
include hF hRun hInd

theorem holes_at (ω : Realization d) {h : ℕ} (hh : h ≤ n) :
    HoleFacts p h (run.state h ω) :=
  hF.holeFacts h _ (admissible_at hRun hInd ω hh).1

theorem r1 (ω : Realization d) :
    pendingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending ⊆
      (RepairCtx.ofRun p (good p kit run) run ω).mask n := by
  let c := RepairCtx.ofRun p (good p kit run) run ω
  have hempty : run.state n ω = State.initial →
      pendingMaterial (holes p (run.state n ω).labels) (run.state n ω).pending ⊆ c.mask n := by
    intro h x hx
    rw [h] at hx
    obtain ⟨e, he, _⟩ := mem_iUnion₂.mp hx
    exact (notMem_empty e he).elim
  by_cases hω : InRealizationSpace p.Lam ω
  swap
  · exact hempty (state_off hRun hω le_rfl)
  cases n with
  | zero => exact hempty (hRun.state_zero ω)
  | succ m =>
    refine iUnion₂_subset fun e he => ?_
    rw [(hRun.step m (Nat.lt_succ_self m) ω hω).2.2.1] at he
    change c.regionAt (m + 1) (eBall e.baseCenter e.baseRadius) ⊆ c.mask (m + 1)
    rcases (show e ∈ c.continuing m ∨ e ∈ c.omissions m from he) with he | he
    · exact region_continuing_subset_mask he
    have hm := admissible_at hRun hInd ω (Nat.le_succ m)
    have hholes := holes_at hF hRun hInd ω (Nat.le_succ m)
    have ht := p.K.tau_pos p.S.one_lt_alpha
    refine region_omission_subset_mask (c := c)
      (ρ := 3 * (p.S.r (m - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r m))
      (by have := hF.dim; omega) hm.1 (fun h => hierarchy_radius_pos p.S h)
      hholes.disjoint (fun E hE => (hholes.hole E hE).2.2.2.1)
      (fun E hE => (hholes.hole E hE).2.2.2.2.2.1)
      (mul_nonneg (by norm_num) (mul_nonneg
        (Real.rpow_nonneg (hierarchy_radius_pos p.S _).le _) (hierarchy_radius_pos p.S _).le))
      (fun h9 α hα h hh hhm => ?_) he
    have hm8 : 8 ≤ m := by omega
    have hα' := hF.candidates c rfl m hm8 hm.1 hm.2 α hα
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
    have hpro := omission_protrusion p.S hF.base hF.const (by have := hF.dim; omega) j
    have hjh : p.S.r j ≤ p.S.r h := hierarchy_radius_mono p.S (by omega)
    have hcR : 0 ≤ cRad d := by linarith only [two_le_cRad d]
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα' hcR)
      (by norm_num : (0 : ℝ) ≤ 12)
    have h₂ : 66 * Real.sqrt d * p.S.r j ≤ 66 * Real.sqrt d * p.S.r h :=
      mul_le_mul_of_nonneg_left hjh (by positivity)
    rw [show j + 3 - 1 = j + 2 by omega]
    change _ ≤ 0.01 * (66 * Real.sqrt d * p.S.r h)
    linarith only [h₁, h₂, hpro]

theorem r2_witness (ω : Realization d) {h : ℕ} (hh : h ≤ n) :
    ∀ x ∈ (RepairCtx.ofRun p (good p kit run) run ω).failureSites h,
      ∃ w : Fin d → ℤ, dist (latticePoint w) x ≤ 1 / 2 ∧
        failure p run h (good p kit run h) w ω := by
  intro x hx
  have hholes := holes_at hF hRun hInd ω hh
  exact witness_of_failureSite (three_le_r p.S h)
    (fun D hD => ⟨(hholes.hole D hD).2.2.2.2.1, (hholes.hole D hD).2.2.1⟩) hx

theorem r3 (ω : Realization d) (z : Fin d → ℤ)
    (hC : capEvent p run (n + 1) (fun j _ => good p kit run j) z ω) {h : ℕ} (hh : h ≤ n)
    (hh8 : n ≤ h + 8) :
    (∀ S, (RepairCtx.ofRun p (good p kit run) run ω).IsRawSites h S →
      ((RepairCtx.ofRun p (good p kit run) run ω).clusterSet h S ∩
        cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty →
      ∃ δ < (RepairCtx.ofRun p (good p kit run) run ω).aRad h,
        ∀ y ∈ (RepairCtx.ofRun p (good p kit run) run ω).clusterSet h S,
          ∀ y' ∈ (RepairCtx.ofRun p (good p kit run) run ω).clusterSet h S,
            vecEuclideanNorm (y - y') ≤ δ) ∧
    {S | (RepairCtx.ofRun p (good p kit run) run ω).IsRawSites h S ∧
      ((RepairCtx.ofRun p (good p kit run) run ω).clusterSet h S ∩
        cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty}.encard < p.S.capN (h + 8) := by
  have hd : 3 ≤ d := hF.dim
  let c := RepairCtx.ofRun p (good p kit run) run ω
  exact raw_clusters_capped (c := c) (h := h) (N := p.S.capN (h + 8)) (z := z)
    (T := p.S.r (n + 1)) (F := fun w => failure p run h (good p kit run h) w ω)
    (by omega) ((by norm_num : (1 : ℝ) ≤ 3).trans (three_le_r p.S h))
    (capN_pos hd p.S (h + 8)) (capN_le_r p.S hd hF.cap h) rfl
    (cluster_sizes c hd hF.cap hF.base hh).1 (r2_witness hF hRun hInd ω hh)
    (hC h (Nat.lt_succ_of_le hh) (by omega))

theorem r4 (ω : Realization d) (z : Fin d → ℤ)
    (hG : good p kit run (n + 1) z ω) :
    ∀ x ∈ (RepairCtx.ofRun p (good p kit run) run ω).failureSites n,
      x ∈ cube (latticePoint z) (58 * p.S.r (n + 1)) →
      ∃ (q : Record d) (B : Set (Vec d)),
        q ∈ (RepairCtx.ofRun p (good p kit run) run ω).recordsOfDate n ∧
        q ∈ (RepairCtx.ofRun p (good p kit run) run ω).activeAfter n ∧ x ∈ q.sites ∧
        (RepairCtx.ofRun p (good p kit run) run ω).IsBase q (n + 1) B ∧
        eBall x ((RepairCtx.ofRun p (good p kit run) run ω).bRad n) ⊆
          (RepairCtx.ofRun p (good p kit run) run ω).cluster q ∧
        (RepairCtx.ofRun p (good p kit run) run ω).cluster q ⊆ B ∧
        B ⊆ (RepairCtx.ofRun p (good p kit run) run ω).mask n := by
  intro x hx hxz
  have hd : 3 ≤ d := hF.dim
  have hC := ((good_succ p kit run n z ω).mp hG).2.2
  exact failure_ball_subset_mask (c := RepairCtx.ofRun p (good p kit run) run ω) (n := n)
    (z := z) (T := p.S.r (n + 1)) (by omega) (hierarchy_radius_pos p.S n)
    (holes_at hF hRun hInd ω le_rfl).finite
    (r3 hF hRun hInd ω z hC le_rfl (Nat.le_add_right n 8)).1 hx hxz

theorem r6 (ω : Realization d) (z : Fin d → ℤ) (hG : good p kit run (n + 1) z ω)
    (w : Fin d → ℤ) (hw : latticePoint w ∈ cube (latticePoint z) (57 * p.S.r (n + 1)))
    (hmask : ¬ eBall (latticePoint w) ((RepairCtx.ofRun p (good p kit run) run ω).bRad n) ⊆
      (RepairCtx.ofRun p (good p kit run) run ω).mask n) :
    good p kit run n w ω := by
  by_contra hbad
  have hT := hierarchy_radius_pos p.S (n + 1)
  have hw58 : latticePoint w ∈ cube (latticePoint z) (58 * p.S.r (n + 1)) := by
    refine (mem_cube_iff_dist (by positivity)).mpr ?_
    have h := (mem_cube_iff_dist (show 0 < 57 * p.S.r (n + 1) by positivity)).mp hw
    linarith only [h, hT]
  obtain ⟨_, _, _, _, _, _, hsub, hKB, hBm⟩ :=
    r4 hF hRun hInd ω z hG (latticePoint w) (Or.inl ⟨w, rfl, hbad⟩) hw58
  exact hmask (hsub.trans (hKB.trans hBm))

theorem r7 (ω : Realization d) (z : Fin d → ℤ) (hG : good p kit run (n + 1) z ω)
    (D : Hole d) (hD : D ∈ holes p (run.state n ω).labels)
    (hmeet : (D.carrier ∩ cube (latticePoint z) (56 * p.S.r (n + 1))).Nonempty)
    (hdisj : Disjoint D.carrier ((RepairCtx.ofRun p (good p kit run) run ω).mask n)) :
    IsSelectedHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω
      D := by
  have hd : 3 ≤ d := hF.dim
  let c := RepairCtx.ofRun p (good p kit run) run ω
  by_cases hω : InRealizationSpace p.Lam ω
  swap
  · have hinit := state_off hRun hω (le_refl n)
    obtain ⟨β, hβ, _⟩ := ((holes_at hF hRun hInd ω le_rfl).hole D hD).2.2.2.2.2.2
    rw [hinit] at hβ
    exact (notMem_empty β hβ).elim
  have hholes := holes_at hF hRun hInd ω (le_refl n)
  have hDf := hholes.hole D hD
  exact selected_of_disjoint_mask (c := c) (T := p.S.r (n + 1)) (z := z) (by omega) rfl rfl
    (three_le_r p.S n) (cluster_sizes c hd hF.cap hF.base (le_refl n)).2.2 hD hDf.1
    hDf.2.2.2.2.1 hDf.2.1 hDf.2.2.1 (r1 hF hRun hInd ω)
    (fun x hx hxz => by
      obtain ⟨_, _, _, _, _, _, hsub, hKB, hBm⟩ := r4 hF hRun hInd ω z hG x hx hxz
      exact hsub.trans (hKB.trans hBm))
    (fun w hw => (hInd.h4 ω hω w hw).1) (hInd.h3 ω hω).2.2.1 hmeet hdisj

end Cores

end IsotropicDrift.Construction.UpdateRecords
