/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Proofs.RecordsBuild.Incidence
import IsotropicDrift.Proofs.RecordsBuild.Stages
import IsotropicDrift.Proofs.RecordsBuild.HoleFacts
import IsotropicDrift.Proofs.RecordsBuild.PendingCore
import IsotropicDrift.Proofs.RecordsBuild.PendingScales
import IsotropicDrift.Proofs.RepairConseq.Sizes
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# `p.records`(i): the pending family of stage `t` (Section 4, Section 13)

`⋃𝒫_t ⊆ 𝒫_t^-` and every pending region lies within `r_t` of the raw cluster of its owner.
The hypotheses are those of `records_and_sealing`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The deterministic inputs of `records_pending`, at one set of parameters. -/
def PendingFacts (p : ConstructionParams d) : Prop :=
  NewGenFact p ∧
  (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
    (∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, (D.carrier ∩ D'.carrier).Nonempty → D = D') ∧
    ∀ D ∈ holeSet H, D.carrier ⊆ eBall D.rootCenter (1.85 * D.rootRadius)) ∧
  (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H → ∀ D ∈ holeSet H,
    D.rootRadius ≤ 3 * (p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n)) ∧
  (∀ (c : RepairCtx d), c.p = p → ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
    LabelCountFive p.S (c.st n).labels →
    ∀ α ∈ c.candidates (c.activeAfter n) n, α.radius ≤ p.S.r n ^ (1 - 1.76 * p.K.tau p.α)) ∧
  (∀ (c : RepairCtx d), c.p = p → ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
    LabelCountFive p.S (c.st n).labels →
    ∀ γ ∈ c.admitted n, ∀ q ∈ groupRecords γ, q.date + 5 ≤ n + 1) ∧
  (∀ n : ℕ, 3 ≤ n →
    12 * (cRad d * p.S.r n ^ (1 - 1.76 * p.K.tau p.α)) +
        3.7 * (3 * (p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n)) ≤
      0.01 * (66 * Real.sqrt d * p.S.r (n - 3))) ∧
  ∀ n : ℕ, 3.2 * (262 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n) +
      3.7 * (3 * (p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1))) ≤ p.S.r (n + 1)

theorem forParameters_pendingFacts (hd : 3 ≤ d) : ForParameters (fun p : ConstructionParams d =>
    PendingFacts p) := by
  have hsizes : ForParameters fun (p : ConstructionParams d) =>
      ∀ (c : RepairCtx d), c.p = p → ∀ n : ℕ, 8 ≤ n →
        IsAdmissibleHierarchy p.S n (c.st n).labels → LabelCountFive p.S (c.st n).labels →
        ∀ α ∈ c.candidates (c.activeAfter n) n,
          α.radius ≤ p.S.r n ^ (1 - 1.76 * p.K.tau p.α) :=
    forParameters_imp repair_sizes fun p h c hc n hn hH hcount α hα =>
      ((h c hc n hn hH hcount).2.1 α hα).2.1
  refine forParameters_imp₂ forParameters_newGenFact
    (forParameters_imp₂ (holes_disjoint_screen hd).toParameters
      (forParameters_imp₂ (hole_root_radius_le hd).toParameters
        (forParameters_imp₂ hsizes (forParameters_imp₂ group_record_date pending_scales
          fun _ => And.intro) fun _ => And.intro) fun _ => And.intro) fun _ => And.intro)
    fun _ => And.intro

/-- **`p.records`(i)** (Section 4; Section 13): `⋃𝒫_t ⊆ 𝒫_t^-` and every pending region lies within
`r_t` of the raw cluster of its owner. The statement and the hypotheses are those of the part (i)
of `records_and_sealing`. -/
theorem records_pending (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          (pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ⊆ c.mask (n + 1) ∧
            ∀ e ∈ (run.state (n + 1) ω).pending,
              ∀ x ∈ region (c.holes (n + 1)) (eBall e.baseCenter e.baseRadius),
                ∀ ε : ℝ, 0 < ε → ∃ y ∈ c.cluster e.owner,
                  PDE.vecEuclideanNorm (x - y) < p.S.r (n + 1) + ε) := by
  refine recordsBuild_forConstructionsK_of_forParameters (forParameters_pendingFacts hd) _ ?_
  intro p kit Ω _ P X hfacts run n hrun hI ω hω c hc
  obtain ⟨hnew, hgeo, hrad, hsizes, hgroups, hveto, hreach⟩ := hfacts
  subst hc
  set c := RepairCtx.ofRun p (good p kit run) run ω with hcdef
  have hadm := stage_admissible hrun hI hnew hω
  have hd0 : 0 < d := by omega
  have hpend : (run.state (n + 1) ω).pending = c.pendingNext n :=
    (hrun.step n (Nat.lt_succ_self n) ω hω).2.2.1
  have hcore := pending_mask_and_reach (c := c) hd0 (n := n)
    (ρ := 3 * (p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n))
    (ρ' := 3 * (p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1)))
    (hgeo n _ (hadm n (Nat.le_succ n)).1).1 (hgeo n _ (hadm n (Nat.le_succ n)).1).2
    (hrad n _ (hadm n (Nat.le_succ n)).1)
    (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg (hierarchy_radius_pos p.S _).le _)
      (hierarchy_radius_pos p.S _).le))
    (hgeo (n + 1) _ (hadm (n + 1) le_rfl).1).2
    (fun E hE => by simpa only [Nat.add_sub_cancel] using hrad (n + 1) _ (hadm (n + 1) le_rfl).1 E hE)
    (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg (hierarchy_radius_pos p.S _).le _)
      (hierarchy_radius_pos p.S _).le))
    ?_ ?_ ?_
  · rw [hpend]
    refine ⟨fun x hx => ?_, fun e he x hx ε hε => ?_⟩
    · obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
      exact (hcore e he).1 hx
    · obtain ⟨y, hy, hlt⟩ := (hcore e he).2 x hx
      exact ⟨y, hy, hlt.trans (lt_add_of_pos_right _ hε)⟩
  · intro h9 α hα h hh
    have hn8 : 8 ≤ n := by omega
    have hα' := hsizes c rfl n hn8 (hadm n (Nat.le_succ n)).1 (hadm n (Nat.le_succ n)).2 α hα
    have h1 := hveto n (by omega)
    have h2 : p.S.r (n - 3) ≤ p.S.r h := holeScale_radius_mono p.S (by omega)
    have h3 : 12 * (cRad d * α.radius) ≤ 12 * (cRad d * p.S.r n ^ (1 - 1.76 * p.K.tau p.α)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα' (by unfold cRad; positivity))
        (by norm_num)
    have h4 : 0 ≤ 0.01 * (66 * Real.sqrt d) := by positivity
    change _ ≤ 0.01 * (66 * Real.sqrt d * p.S.r h)
    nlinarith only [h1, h3, mul_le_mul_of_nonneg_left h2 h4]
  · intro γ hγ q hq
    by_cases h8 : 8 ≤ n
    · exact hgroups c rfl n h8 (hadm n (Nat.le_succ n)).1 (hadm n (Nat.le_succ n)).2 γ hγ q hq
    · have := hγ.1
      omega
  · intro h hh
    refine le_trans ?_ (hreach n)
    have h1 := c.aRad_mono hh
    have h2 : c.aRad n = 262 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n := rfl
    change 3.2 * c.aRad h + _ ≤ _
    linarith only [h1, h2]

end IsotropicDrift.Construction

end
