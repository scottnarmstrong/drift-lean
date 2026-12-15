/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Frozen.Defs.ShiftField
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.RecordsBuild.PendingMain
import IsotropicDrift.Proofs.RecordsCount.Clusters
import IsotropicDrift.Proofs.RecordsBuild.CompleteIncidence
import IsotropicDrift.Proofs.RecordsBuild.Rebuilding
import IsotropicDrift.Proofs.UpdateRecords.Items
import IsotropicDrift.Proofs.InstallI.Outside
import IsotropicDrift.Proofs.InductionStep.Prefix
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.RecordsBuild.Stages
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.RecordsSeal.SmallT
import IsotropicDrift.Proofs.RecordsSeal.Sealed
import IsotropicDrift.Proofs.RepairConseq.Isolation
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import IsotropicDrift.Proofs.RecordsSeal.Lift
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.RecordsSeal.Data
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.RecordsSeal.ScalesMerge
import IsotropicDrift.Proofs.RecordsSeal.ScalesWindow
import IsotropicDrift.Proofs.RecordsSeal.ScalesCand
import IsotropicDrift.Proofs.RecordsSeal.CoreInvariant
import IsotropicDrift.Proofs.Repair.AbsorptionInputs
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.Merge.Repair
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.RecordsSeal.IncludeMask
import IsotropicDrift.Proofs.RecordsSeal.SealH4s
import IsotropicDrift.Proofs.RecordsSeal.H4bPoint
import IsotropicDrift.Proofs.RecordsSeal.H4bWrap
import IsotropicDrift.Proofs.RecordsSeal.AdmitT1
import IsotropicDrift.Proofs.RecordsSeal.AdmitT2
import IsotropicDrift.Proofs.RecordsSeal.AdmitT3a
import IsotropicDrift.Proofs.RecordsSeal.AdmitT3b
import IsotropicDrift.Proofs.RecordsSeal.ThetaSupport
import IsotropicDrift.Proofs.RecordsSeal.ThetaFacts
import IsotropicDrift.Proofs.RecordsSeal.Geom
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.RecordsSeal.NoRejCand
import IsotropicDrift.Proofs.RecordsSeal.NoRejGroup
import IsotropicDrift.Proofs.RecordsSeal.Meas
import IsotropicDrift.Proofs.RecordsSeal.NumH4b
import IsotropicDrift.Proofs.RecordsSeal.InstallFacts
import IsotropicDrift.Proofs.SweepInstall.WeakGradUnique
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.RepairConseq.Sizes
import IsotropicDrift.Proofs.RepairConseq.OldRadii
import IsotropicDrift.Proofs.RecordsBuild.HoleFacts
import IsotropicDrift.Proofs.Repair.Support
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.Excess.OpNormFacts
import IsotropicDrift.Proofs.Excess.ResidualMeas
import IsotropicDrift.Proofs.InductionStep.EventsLocal
import IsotropicDrift.Foundations.RunObligations.InstallFactors
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.Holes.HolesAreComponents
import IsotropicDrift.Proofs.Holes.OldComponentInHole
import IsotropicDrift.Proofs.SweepInstall.CutoffsSweep
import IsotropicDrift.Proofs.UpdateRecords.Prefix

/-!
# Proposition `p.records` (ii)–(iv) from the statements `update_a`, `update_b`, `update_c`, `installed_fields`

`records_and_sealing_of_inputs` is the statement `records_and_sealing` (Section 4,
proof in Section 13) under the statements `update_b` (Section 4), `update_c` (Section 4) and
`installed_fields` (Section 4), each written out. The statement `update_a` is not used: the representatives and the regularity of the
updated pair are those of `IsRunUpTo`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem records_and_sealing_of_inputs (hd : 3 ≤ d)
    (h_update_b :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
          ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
          (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ D : Hole d,
            IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D →
            ∀ᵐ x ∂volume.restrict D.carrier,
              gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
                (run.upd n ω).dh x = 0)
    (h_update_c :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
          ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
          IsStepReferenceScalar p P X run n →
          (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
          ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
            good p kit run (n + 1) z ω →
            (∀ D : Hole d, IsSelectedHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D →
              (D.carrier ∩ cube (latticePoint z) (34 * p.S.r (n + 1))).Nonempty →
              IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D) ∧
            ∀ x : PDE.Vec d, cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1)) →
              ENNReal.ofReal (p.S.r (n + 1)) *
                  avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1)))
                    (((RepairCtx.ofRun p (good p kit run) run ω).mask n)ᶜ.indicator fun y => PDE.vecEuclideanNorm
                      (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
                        (run.upd n ω).dh y)) ≤
                ENNReal.ofReal (1 / 2 * p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ))))
    (h_installed_fields :
      ForConstructionsKC fun C p kit _ _ P X =>
          ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
            (∀ i ≤ n, InductionHypothesis p kit P X run i) →
            ∀ ω : Realization d, InRealizationSpace p.Lam ω →
            ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
            ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
              -- (i)
              (IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
                  (run.state (n + 1) ω).fields.drho ∧
                ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.state (n + 1) ω).fields.h x i j)
                  ((run.state (n + 1) ω).fields.dh i j)) ∧
              (∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume.restrict (repairBall γ)),
                (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x =
                  (c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x) • c.eNew n x +
                    c.rGroup kit n γ (w γ) x) ∧
              (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
                (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = c.eNew n x) ∧
              (∀ᵐ x ∂(volume.restrict (c.newRegion n)),
                (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0) ∧
              -- (ii)
              (∀ γ ∈ c.admitted n, ∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
                |c.gGroup n γ (w γ) x - 1| + matOpNorm (c.haddGroup kit n γ (w γ) x) ≤
                  (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) * c.profile n γ x) ∧
              (∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
                |c.gAll n w x - 1| + matOpNorm (c.hAddAll kit n w x) ≤
                  C * p.S.r n ^ (-(0.17 * p.K.tau p.α))) ∧
              -- (iii)
              (ENNReal.ofReal (p.S.r (n + 1)) *
                  eLpNorm (fun x => PDE.vecEuclideanNorm (c.rAll kit n w x)) ⊤ volume ≤
                ENNReal.ofReal (C * p.S.r n ^ (-(2.19 * p.K.tau p.α)))) ∧
              -- (iv)
              ∀ x : PDE.Vec d,
                volume (cube x (p.S.r (n + 1))) / 2 ≤
                  volume (cube x (p.S.r (n + 1)) \
                    ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
                      eBall β.center (4 * (cRad d * β.radius))) ∧
                avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)))
                    (cube x (p.S.r (n + 1)) \
                      ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
                        eBall β.center (4 * (cRad d * β.radius)))
                    ((removedSet p (n + 1) (run.state (n + 1) ω).labels)ᶜ.indicator fun y =>
                      |c.gAll n w y - 1| + matOpNorm (c.hAddAll kit n w y)) ≤
                  ENNReal.ofReal (C * p.S.r n ^ (-(2.55 * p.K.tau p.α))))
    :
    ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis  p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          -- (i)
          (pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ⊆ c.mask (n + 1) ∧
            ∀ e ∈ (run.state (n + 1) ω).pending,
              ∀ x ∈ region (c.holes (n + 1)) (eBall e.baseCenter e.baseRadius),
                ∀ ε : ℝ, 0 < ε → ∃ y ∈ c.cluster e.owner,
                  PDE.vecEuclideanNorm (x - y) < p.S.r (n + 1) + ε) ∧
          -- (ii)
          (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω → ∀ h : ℕ, h ≤ n → n + 1 ≤ h + 9 →
            ∀ S : Set (PDE.Vec d), c.IsRawSites h S →
              (c.clusterSet h S ∩ cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty →
              ∀ y ∈ c.clusterSet h S, ∀ y' ∈ c.clusterSet h S,
                PDE.vecEuclideanNorm (y - y') ≤ c.aRad h) ∧
          -- (iii)
          (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω →
            SealAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
            ResidualBoundAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
            c.mask n ∩ cube (latticePoint z) (32 * p.S.r (n + 1)) ⊆
              pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ∪ c.newRegion n) ∧
          -- (iv)
          (IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
            LabelCountFive p.S (run.state (n + 1) ω).labels ∧
            ∀ γ ∈ c.admitted n, γ.radius ≤ p.S.r (n + 1) ∧
              ∀ q ∈ groupRecords γ, c.cluster q ⊆ closedEBall γ.center γ.radius) := by
  have hP := (RecordsSeal.recordsSeal_lift (forParameters_newGenFact (d := d))).and
    ((RecordsSeal.recordsSeal_lift (new_generation (d := d))).and
      (RecordsSeal.recordsSeal_lift (repair_isolation (d := d))))
  have Kp := (RecordsSeal.recordsSeal_lift (admission_mergeInputs (d := d))).and
    ((RecordsSeal.recordsSeal_lift (repair_sizes (d := d))).and
    ((RecordsSeal.recordsSeal_lift (old_radii (d := d))).and
    ((RecordsSeal.recordsSeal_lift (RecordsSeal.forParameters_scales_merge (d := d))).and
    ((RecordsSeal.recordsSeal_lift (RecordsSeal.forParameters_windows (d := d))).and
    ((RecordsSeal.recordsSeal_lift (RecordsSeal.forParameters_scales_cand (d := d))).and
    ((RecordsSeal.recordsSeal_lift (hole_roots hd).toParameters).and
    ((RecordsSeal.recordsSeal_lift (group_record_date (d := d))).and
    ((RecordsSeal.recordsSeal_lift (repairBall_disjoint (d := d))).and
    ((RecordsSeal.recordsSeal_lift (obstacle_nesting hd).toParameters).and
    ((RecordsSeal.recordsSeal_lift (holes_are_components hd).toParameters).and
    ((RecordsSeal.recordsSeal_lift (old_component_in_hole hd).toParameters).and
    ((RecordsSeal.recordsSeal_lift (repair_cutoffs_sweep (d := d))).and
    ((RecordsSeal.recordsSeal_lift (removed_subset_holes hd).toParameters).and
    ((UpdateRecords.forConstructionsK_of_facts fun _ hF _ _ _ _ _ => hF)))))))))))))))
  have Kb := (records_pending hd).and ((records_clusters hd).and ((records_cluster_count hd).and
    ((complete_incidence hd).and ((rebuilding hd).and (update_record_selected.and
      (h_update_c.and (h_update_b.and (hP.and Kp))))))))
  refine ForConstructionsKC.toK ?_
  refine ForConstructionsKC.mono (ForConstructionsKC.and_forall
    (fun C => RecordsSeal.recordsSeal_lift (RecordsSeal.forParameters_H4b_numerics (d := d) C))
    (ForConstructionsKC.and_K Kb h_installed_fields)) ?_
  rintro C p kit Ω _ P X ⟨hnum, ⟨hpend, hclu, hcnt, hci, hreb, hsel, hupc, hupb, ⟨hnewf, hnew, hiso⟩, hinp, hsizes, holdr, hscm, hwin, hscc, hroots, hgdate, hrdisj, hnest, hcomps, holdc, hcuts, hremS, hF⟩, hinst⟩ run n hrun
    hI ω hω c hc
  have hRunn : IsRunUpTo p kit P X run n := hrun.restrict (Nat.le_succ n)
  have hupd : ∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω :=
    fun ω hω => (hrun.step n (Nat.lt_succ_self n) ω hω).1
  have hadm := stage_admissible hrun hI hnewf hω
  refine ⟨hpend run n hrun hI ω hω c hc, ?_, ?_, ?_⟩
  · exact fun z hz h hh hh9 S hS hne y hy y' hy' =>
      hclu run n hrun hI ω hω c hc z hz h hh hh9 S hS hne y hy y' hy'
  · intro z hz
    subst hc
    by_cases h8 : n + 1 ≤ 8
    · -- the outputs `t ≤ 8`
      have hstep := hrun.step n (Nat.lt_succ_self n) ω hω
      have hH := (hI n le_rfl).h2 ω hω
      have hlab0 : (run.state n ω).labels = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun β hβ => ?_
        have := hH.1.1.1 β hβ
        omega
      have hnew0 : (RepairCtx.ofRun p (good p kit run) run ω).newLabels n = ∅ :=
        RecordsSeal.recordsSeal_newLabels_empty _ h8
      have hlab1 : (run.state (n + 1) ω).labels = ∅ := by rw [hstep.2.1, hlab0, hnew0, empty_union]
      have hh0 : (RepairCtx.ofRun p (good p kit run) run ω).holes n = ∅ := by
        change holes p (run.state n ω).labels = ∅
        rw [hlab0]; exact RecordsSeal.recordsSeal_holes_empty p
      have hh1 : (RepairCtx.ofRun p (good p kit run) run ω).holes (n + 1) = ∅ := by
        change holes p (run.state (n + 1) ω).labels = ∅
        rw [hlab1]; exact RecordsSeal.recordsSeal_holes_empty p
      have hmask := RecordsSeal.recordsSeal_mask_eq_pending
        (RepairCtx.ofRun p (good p kit run) run ω) h8 hh0 hh1
      have hpend := hstep.2.2.1
      refine ⟨?_, ?_, ?_⟩
      · refine Filter.Eventually.of_forall fun x hx => ?_
        have := hx.2.1
        rw [hh1] at this
        simp at this
      · have hUpd := hrun.upd_representative n (Nat.lt_succ_self n) ω
        have hres := RecordsSeal.recordsSeal_residual_of_no_group hd
          (RepairCtx.ofRun p (good p kit run) run ω) kit h8 hUpd hstep.2.2.2
        obtain ⟨-, hb⟩ := hupc run n hRunn (hI n le_rfl) (hrun.sigma_succ n (Nat.lt_succ_self n))
          hupd z ω hω hz
        refine RecordsSeal.recordsSeal_residualBound_of_ae p _ (n + 1) (run.state (n + 1) ω) ω z
          ((RepairCtx.ofRun p (good p kit run) run ω).eNew n) hres ?_
        intro x hx
        have hT := hierarchy_radius_pos p.S (n + 1)
        have hx34 : cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1)) :=
          hx.trans (cube_subset_cube_of_le _ (by linarith only [hT]))
        have key := hb x hx34
        rw [hpend, ← hmask]
        refine key.trans (ENNReal.ofReal_le_ofReal ?_)
        have hε : 0 ≤ p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) := by
          refine mul_nonneg (div_nonneg (Real.rpow_nonneg hT.le _) (by positivity))
            (Real.rpow_nonneg ?_ _)
          exact div_nonneg (hierarchy_radius_pos p.S (n + 1 + 1)).le hT.le
        linarith only [hε]
      · intro x hx
        left
        rw [hpend, ← hmask]
        exact hx.1
    · have hn : 8 ≤ n := by omega
      have hd0 : 0 < d := by omega
      have hst1 := hadm (n + 1) le_rfl
      have hstep := hrun.step n (Nat.lt_succ_self n) ω hω
      have hH := (hI n le_rfl).h2 ω hω
      obtain ⟨hCoreIn, hAbsIn, hCandIn, hGroupIn⟩ :=
        hinp (RepairCtx.ofRun p (good p kit run) run ω) rfl n hn hH.1 hH.2
      obtain ⟨hcoresz, hcandsz, hgroupsz⟩ :=
        hsizes (RepairCtx.ofRun p (good p kit run) run ω) rfl n hn hH.1 hH.2
      obtain ⟨hisoCore, hisoCand, hisoGroup, hinclC, hinclG, hcardG⟩ :=
        hiso (RepairCtx.ofRun p (good p kit run) run ω) rfl n hn hH.1 hH.2
      obtain ⟨hphi1, hphi2⟩ := holdr (RepairCtx.ofRun p (good p kit run) run ω) rfl n hn hH.1 hH.2
      have MD := RecordsSeal.recordsSeal_mergeData hd (RepairCtx.ofRun p (good p kit run) run ω) hn
        hH.1 hH.2 hCoreIn (hscm n hn) (fun h hh hh8 =>
          hcnt run n hrun hI ω hω _ rfl z hz h hh (by omega))
      set c : RepairCtx d := RepairCtx.ofRun p (good p kit run) run ω with hcdef
      have HD := RecordsSeal.recordsSeal_holeData hd0 c hH.1 (hroots n _ hH.1)
        (fun D hD => ((hF.holeFacts n (run.state n ω) hH.1).hole D hD).2.2.2.2.1)
        (hwin.2.2.1 n) (hwin.1 n hn)
      have hRcore : ∀ q ∈ c.activeAfter n, n + 1 ≤ q.date + 9 → q.date + 5 ≤ n + 1 →
          ∀ B, c.IsBase q (n + 1) B →
            (c.regionAt n B ∩ cube (latticePoint z) (36 * p.S.r (n + 1))).Nonempty →
            ∃ co ∈ c.cores (c.activeAfter n) n, Sum.inl q ∈ co.ancestry ∧
              c.regionAt n B ⊆ co.carrier :=
        fun q hq h1 h2 B hB hm => RecordsSeal.recordsSeal_record_in_core hd0 c MD HD hq h1 h2 hB hm
      -- the cores and the candidates
      set m := n + 1 - max 9 (n - 3) with hmdef
      obtain ⟨hCoresIn, -⟩ := coresAfter_input_and_absorption c n MD.hu MD.hIn MD.hH MD.hLabel m
      have hrecs : ∀ co ∈ c.cores (c.activeAfter n) n, (∃ q, Sum.inl q ∈ co.ancestry) ∧
          ∀ q, Sum.inl q ∈ co.ancestry → q ∈ c.recordsOfDate q.date ∧ n + 1 ≤ q.date + 9 ∧
            q.date + 5 ≤ n + 1 ∧ c.cluster q ⊆ co.carrier :=
        fun co hco => RecordsSeal.recordsSeal_coresAfter_inv c MD.hu MD.hA MD.hIn MD.hH MD.hLabel m hco
      have hcand : ∀ co ∈ c.cores (c.activeAfter n) n,
          (co.carrier ∩ cube (latticePoint z) (36 * p.S.r (n + 1))).Nonempty →
          ∃ α' ∈ c.candidates (c.activeAfter n) n, co ∈ α'.ancestry := by
        intro co hco hm
        have hr0 := hierarchy_radius_one_le p.S n
        have hco0 : 0 ≤ co.radius := (hCoresIn.1 co hco).1
        let B : CandBall d := ⟨co.center, max (p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9))
          (p.S.r n ^ (0.20 * p.K.tau p.α) * co.radius), 1, {co}⟩
        have hB : B ∈ c.candInputs (c.activeAfter n) n := ⟨co, hco, rfl⟩
        have hsub : co.carrier ⊆ B.carrier := by
          intro w hw
          have hw' : PDE.vecEuclideanNorm (w - co.center) ≤ co.radius := hw
          change PDE.vecEuclideanNorm (w - co.center) ≤ max _ _
          refine hw'.trans (le_trans ?_ (le_max_right _ _))
          have : (1 : ℝ) ≤ p.S.r n ^ (0.20 * p.K.tau p.α) :=
            Real.one_le_rpow hr0 (by have := p.K.tau_pos p.S.one_lt_alpha; positivity)
          nlinarith only [this, hco0]
        obtain ⟨M, hM, -, hMa⟩ := RecordsSeal.recordsSeal_candInputs_retained c (z := z) (T := p.S.r (n + 1))
          (Rw := 36 * p.S.r (n + 1)) hn (by have := hierarchy_radius_pos p.S (n + 1); positivity)
          (by have := repair_sep_ge_six c.p.K; linarith only [this]) MD.hb hCandIn hCoresIn hrecs
          (hscc n hn).1 (by
            have := MD.hNW0; exact this) MD.hcap MD.hcnt hB (hm.mono (inter_subset_inter_left _ hsub))
        exact ⟨M, hM, hMa (mem_singleton co)⟩
      -- the groups
      have hDsep : (1 : ℝ) ≤ c.p.K.rSep := by have := repair_sep_ge_six c.p.K; linarith only [this]
      have hCandM : IsMergeInput ((4 * c.p.K.rSep + 4) ^ (c.p.capW0 n - 1) * RecordsSeal.uCand p n)
          (c.candidates (c.activeAfter n) n) :=
        (mergeRoundsFn_input (W := c.p.capW0 n) hDsep hCandIn _).1
      have hcsubC : ∀ α ∈ c.candidates (c.activeAfter n) n, ∀ co ∈ α.ancestry,
          co.carrier ⊆ α.carrier ∧ co ∈ c.cores (c.activeAfter n) n := fun α hα co hco =>
        ⟨(hinclC α hα co hco).1, (c.candidate_ancestor hCandIn hα hco).1⟩
      have hposC : ∀ α ∈ c.candidates (c.activeAfter n) n, 0 < α.radius := fun α hα =>
        lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (hierarchy_radius_pos p.S n) _)
          (hierarchy_radius_pos p.S _)) (hcandsz α hα).1
      have hT0 := hierarchy_radius_pos p.S (n + 1)
      have hr0 := hierarchy_radius_pos p.S n
      have hr4 : ∀ γ ∈ c.groups (c.activeAfter n) n, γ.radius ≤ p.S.r (n + 1) / 4 := by
        intro γ hγ
        have h1 := (hgroupsz γ hγ).2.2
        have h4 := hwin.2.2.2 n
        have : p.S.r n ^ (-(0.12 * p.K.tau p.α)) ≤ 1 / 4 := by
          rw [Real.rpow_neg hr0.le, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) h4
        calc γ.radius ≤ p.S.r n ^ (-(0.12 * p.K.tau p.α)) * p.S.r (n + 1) := h1
          _ ≤ 1 / 4 * p.S.r (n + 1) := mul_le_mul_of_nonneg_right this hT0.le
          _ = _ := by ring
      have hsigma := hrun.sigma_succ n (Nat.lt_succ_self n)
      have hrepU := hrun.upd_representative n (Nat.lt_succ_self n) ω
      have hHolesO : ∀ D ∈ c.holes n, IsOpen D.carrier := fun D hD =>
        ((hF.holeFacts n (run.state n ω) hH.1).hole D hD).1
      have hHolesC : (c.holes n).Countable := by
        refine Set.PairwiseDisjoint.countable_of_isOpen (s := Hole.carrier) ?_ hHolesO ?_
        · intro D hD D' hD' hne
          by_contra hnd
          exact hne ((hF.holeFacts n (run.state n ω) hH.1).disjoint D hD D' hD'
            (Set.not_disjoint_iff_nonempty_inter.mp hnd))
        · intro D hD
          exact ⟨D.rootCenter, ((hF.holeFacts n (run.state n ω) hH.1).hole D hD).2.1⟩
      -- the sealed holes (Section 13)
      have hpass : ∀ D : Hole d, IsSelectedHole p n (c.mask n) (run.state n ω) ω D →
          (D.carrier ∩ cube (latticePoint z) (34 * p.S.r (n + 1))).Nonempty →
          IsPassingHole p n (c.mask n) (run.state n ω) ω D :=
        (hupc run n hRunn (hI n le_rfl) hsigma hupd z ω hω hz).1
      have hbound := (hupc run n hRunn (hI n le_rfl) hsigma hupd z ω hω hz).2
      have hsealed := RecordsSeal.recordsSeal_sealed c (z := z) (n := n)
        (fun D hD hm hd => hsel run n hRunn (hI n le_rfl) ω z hz D hD hm hd) hpass
        (fun D hD => hupb run n hRunn (hI n le_rfl) hupd ω hω D hD) hT0.le
      have hmaskhole : ∀ D ∈ c.holes n, (D.carrier ∩ c.mask n).Nonempty → D.carrier ⊆ c.mask n := by
        rintro D hD ⟨x, hxD, q, hq, B, hB, hxB⟩ y hy
        exact ⟨q, hq, B, hB, (hci run n hrun hI ω hω c rfl n (Nat.le_succ n) B D hD
          ⟨x, hxD, hxB⟩).2 hy⟩
      have hobs : oldObstacle c.p (c.st n).labels ⊆ ⋃ D ∈ c.holes n, D.carrier :=
        fun x hx => (hnest n _ hH.1).2.2 ((hnest n _ hH.1).2.1 hx)
      have hmeasD : ∀ D ∈ c.holes n, MeasurableSet D.carrier := fun D hD =>
        (hHolesO D hD).measurableSet
      have hcompD : ∀ x ∈ oldObstacle c.p (c.st n).labels, ∃ D ∈ c.holes n,
          connectedComponentIn (oldObstacle c.p (c.st n).labels) x ⊆ D.carrier := by
        intro x hx
        have hmem : connectedComponentIn (oldObstacleSet (c.st n).labels) x ∈
            components (oldObstacleSet (c.st n).labels) := ⟨x, hx, rfl⟩
        have hC := (hcomps n _ hH.1).2.1
        have hmem' : connectedComponentIn (oldObstacleSet (c.st n).labels) x ∈
            Hole.carrier '' oldComponents (run.state n ω).labels := by rw [hC]; exact hmem
        obtain ⟨E, hE, hEc⟩ := hmem'
        obtain ⟨⟨D, ⟨hD, hsub⟩, -⟩, -, -⟩ := holdc n _ hH.1 E hE
        exact ⟨D, hD, hEc ▸ hsub⟩
      have hS1 := RecordsSeal.recordsSeal_hS1 hd0 c hn hH.1 (hwin.1 n hn)
      have hS2 := RecordsSeal.recordsSeal_hS2 c hn hH.1 hwin.2.1
      have hM0 : 0 ≤ min (gammaStar c.p.S) (c.p.S.r (n + 1 - 9) ^ (-(0.25 * c.p.K.tau c.p.α))) :=
        le_min (Real.rpow_nonneg (hierarchy_radius_pos p.S 0).le _)
          (Real.rpow_nonneg (hierarchy_radius_pos p.S _).le _)
      have hadm : ∀ γ ∈ c.groups (c.activeAfter n) n,
          γ.center ∈ cube (latticePoint z) (33 * p.S.r (n + 1)) → γ ∈ c.admitted n := by
        intro γ hγ hγz
        have hfinγ : γ.ancestry.Finite := finite_of_encard_le_coe (hcardG γ hγ).2
        have hcfin : (groupCores γ).Finite := finite_of_encard_le_coe (hcardG γ hγ).1
        have hgrp := fun α (hα : α ∈ γ.ancestry) =>
          RecordsSeal.recordsSeal_group_ancestor c hGroupIn hγ hα
        have hpos' : ∀ α ∈ γ.ancestry, 0 < cRad d * α.radius := fun α hα =>
          mul_pos (cRad_pos d) (hposC α (hgrp α hα).1)
        have hmeasCE := RecordsSeal.recordsSeal_measurable_coreExterior γ hcfin
        have hW : ∀ x ∈ coreExterior γ, x ∈ cube (latticePoint z) (34 * p.S.r (n + 1)) := by
          intro x hx
          have := (cube_subset_of_mem (s := p.S.r (n + 1)) hγz)
            (RecordsSeal.recordsSeal_repairBall_subset γ (hr4 γ hγ) hx.1)
          rwa [show 33 * p.S.r (n + 1) + p.S.r (n + 1) = 34 * p.S.r (n + 1) by ring] at this
        have hphi' : ∀ α ∈ γ.ancestry, ∀ x, c.phi n α x ≠ 0 →
            x ∈ eBall α.center (4 * (cRad d * α.radius)) := by
          intro α hα x hx
          have hαc := (hgrp α hα).1
          have := ((hphi2 α hαc).2) (subset_tsupport _ hx)
          have h1 : PDE.vecEuclideanNorm (x - α.center) ≤ 3.96 * (cRad d * α.radius) := this
          have h2 := hpos' α hα
          change PDE.vecEuclideanNorm (x - α.center) < 4 * (cRad d * α.radius)
          linarith only [h1, h2]
        have hθoff := RecordsSeal.recordsSeal_theta_off_mask c hgrp hphi' hW hT0 hRcore hcand
          (fun α' hα' co hco => (hcsubC α' hα' co hco).1) hposC hisoCand
          (by have h1 := c.p.K.rSep_ge; have h2 := UpdateRecords.two_le_cRad d; linarith only [h1, h2])
          (UpdateRecords.two_le_cRad d |>.trans' (by norm_num))
        have hT1 := RecordsSeal.recordsSeal_T1 c (n := n) hT0.le hγz MD.hcnt
        have hε : 0 ≤ p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) := by
          refine mul_nonneg (div_nonneg (Real.rpow_nonneg hT0.le _) (by positivity))
            (Real.rpow_nonneg ?_ _)
          exact div_nonneg (hierarchy_radius_pos p.S (n + 1 + 1)).le hT0.le
        have hT2 := RecordsSeal.recordsSeal_T2 c hT0 hγz (hr4 γ hγ) hd0 hmeasCE
          ((RecordsSeal.recordsSeal_theta_eNew_aesm c n hfinγ hω hrepU).mono_measure
            Measure.restrict_le_self)
          (fun x => RecordsSeal.recordsSeal_theta_mem c n γ x hfinγ hpos') hθoff hε hbound
        have hT3a := RecordsSeal.recordsSeal_T3_first c hmeasCE hθoff hW hsealed hmaskhole hobs
          hHolesC hmeasD
        have hgeo : ∀ co ∈ groupCores γ, co ∈ c.cores (c.activeAfter n) n ∧
            ∀ x ∈ closedEBall co.center (4 * co.radius), x ∈ cube (latticePoint z) (40 * p.S.r (n + 1)) := by
          intro co hco
          obtain ⟨α, hα, hcoα⟩ := mem_iUnion₂.mp hco
          have hαc := (hgrp α hα).1
          obtain ⟨hcosub, hcocore⟩ := hcsubC α hαc co hcoα
          refine ⟨hcocore, fun x hx => ?_⟩
          have hco0 : 0 ≤ co.radius := (hCoresIn.1 co hcocore).1
          have hαsub : α.carrier ⊆ closedEBall γ.center γ.radius := by
            intro w hw
            have hw' : PDE.vecEuclideanNorm (w - α.center) ≤ α.radius := hw
            have hlt : α.radius < 4 * (cRad d * α.radius) := by
              have := hposC α hαc; have := UpdateRecords.two_le_cRad d; nlinarith only [this, hposC α hαc]
            obtain ⟨h1, h2, -⟩ := hinclG γ hγ α hα
            exact h2 (h1 (show w ∈ eBall α.center (4 * (cRad d * α.radius)) from
              lt_of_le_of_lt hw' hlt))
          have hctr := RecordsSeal.recordsSeal_norm_le_of_closedEBall_subset hd0 hco0 (hcosub.trans hαsub)
          have hγr' := hr4 γ hγ
          have hx' : PDE.vecEuclideanNorm (x - co.center) ≤ 4 * co.radius := hx
          have ht := norm_sub_triangle x co.center γ.center
          have hxγ : PDE.vecEuclideanNorm (x - γ.center) ≤ p.S.r (n + 1) := by
            have hn0 := PDE.vecEuclideanNorm_nonneg (co.center - γ.center)
            linarith only [ht, hx', hctr, hγr', hco0, hn0]
          have := RecordsSeal.recordsSeal_mem_cube_of_near (by linarith only [hT0]) hγz hxγ
          rw [show 33 * p.S.r (n + 1) + 2 * p.S.r (n + 1) = 35 * p.S.r (n + 1) by ring] at this
          exact cube_subset_cube_of_le _ (show 35 * p.S.r (n + 1) ≤ 40 * p.S.r (n + 1) by
            linarith only [hT0]) this
        have hT3b := RecordsSeal.recordsSeal_T3_second hd0 c MD HD hM0 hcompD hgeo hS1 hS2
        exact ⟨by omega, hγ, hT1, hT2, hT3a, hT3b⟩
      have hcRad : 2 ≤ cRad d := UpdateRecords.two_le_cRad d
      have hcodisjC : ∀ co ∈ c.cores (c.activeAfter n) n, ∀ co' ∈ c.cores (c.activeAfter n) n,
          co ≠ co' → Disjoint co.ancestry co'.ancestry :=
        fun co hco co' hco' hne => hCoresIn.2.1 hco hco' hne
      have hgcand : ∀ γ ∈ c.admitted n, ∀ α ∈ γ.ancestry, α ∈ c.candidates (c.activeAfter n) n :=
        fun γ hγ α hα => (RecordsSeal.recordsSeal_group_ancestor c hGroupIn hγ.2.1 hα).1
      have hgcores : ∀ γ ∈ c.admitted n, ∀ co ∈ groupCores γ, co ∈ c.cores (c.activeAfter n) n := by
        intro γ hγ co hco
        obtain ⟨α, hα, hcoα⟩ := mem_iUnion₂.mp hco
        exact (hcsubC α (hgcand γ hγ α hα) co hcoα).2
      have hgdate' := hgdate c rfl n hn hH.1 hH.2
      have hrebI := hreb run n hrun hI ω hω c rfl
      have hreb1 : ∀ D ∈ c.holes n, Disjoint D.carrier (⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry,
          eBall α.center (3.2 * (cRad d * α.radius))) → D ∈ c.holes (n + 1) := fun D hD hdis =>
        (hrebI.1 D (Or.inl hD) hdis).2
      have hreb2 : ∀ D ∈ c.holes n, (D.carrier ∩ ⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry,
          eBall α.center (3.2 * (cRad d * α.radius))).Nonempty → D.carrier ⊆ c.newRegion n :=
        fun D hD hne => hrebI.2 D (Or.inl hD) hne
      have hcoreData : ∀ α ∈ c.candidates (c.activeAfter n) n, ∀ co ∈ α.ancestry,
          co.carrier ⊆ α.carrier ∧ (∃ q, Sum.inl q ∈ co.ancestry) ∧
            ∀ q, Sum.inl q ∈ co.ancestry → q ∈ c.recordsOfDate q.date ∧ n + 1 ≤ q.date + 9 ∧
              q.date + 5 ≤ n + 1 ∧ c.cluster q ⊆ co.carrier :=
        fun α hα co hco => ⟨(hcsubC α hα co hco).1, hrecs co (hcsubC α hα co hco).2⟩
      have hgroup : ∀ α' ∈ c.candidates (c.activeAfter n) n, Qualifies n α' →
          (¬ ∃ q, c.Vetoes (c.activeAfter n) n q α') →
          (α'.carrier ∩ cube (latticePoint z) (32 * p.S.r (n + 1))).Nonempty →
          ∃ γ ∈ c.admitted n, α' ∈ γ.ancestry := by
        rintro α' hα' hQ hnv ⟨x, hxα, hxz⟩
        have hα'r : α'.radius ≤ p.S.r (n + 1) / 4 := by
          have h1 := (hcandsz α' hα').2.1
          have h2 : p.S.r n ^ (1 - 1.76 * p.K.tau p.α) ≤ p.S.r n := by
            conv_rhs => rw [← Real.rpow_one (p.S.r n)]
            exact Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le p.S n)
              (by have := p.K.tau_pos p.S.one_lt_alpha; linarith only [this])
          have h3 := hwin.2.2.1 n
          linarith only [h1, h2, h3, hr0]
        have hxd : PDE.vecEuclideanNorm (x - α'.center) ≤ α'.radius := hxα
        let B : GroupBall d := ⟨α'.center, 2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1),
          α'.ancestry.ncard, {α'}⟩
        have hB : B ∈ c.groupInputs (c.activeAfter n) n := ⟨by omega, α', hα', hQ, hnv, rfl⟩
        have hBr : 0 ≤ B.radius := mul_nonneg (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (div_nonneg (hierarchy_radius_pos p.S _).le hr0.le) _)) hT0.le
        have hcen : α'.center ∈ cube (latticePoint z) (33 * p.S.r (n + 1)) := by
          have h1 := RecordsSeal.recordsSeal_mem_cube_of_near (by linarith only [hT0]) hxz
            (show PDE.vecEuclideanNorm (α'.center - x) ≤ p.S.r (n + 1) / 4 by
              rw [PDE.vecEuclideanNorm_sub_comm]; linarith only [hxd, hα'r])
          exact cube_subset_cube_of_le _ (by linarith only [hT0]) h1
        have hcB : α'.center ∈ B.carrier := by
          change PDE.vecEuclideanNorm (α'.center - α'.center) ≤ B.radius
          rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]; exact hBr
        obtain ⟨M, hM, hsub, hancM⟩ := RecordsSeal.recordsSeal_groupInputs_retained c (z := z)
          (T := p.S.r (n + 1)) (Rw := 33 * p.S.r (n + 1)) (N := p.S.capN (n + 1 + 3)) hn
          (by linarith only [hT0]) MD.hb hGroupIn hCandM hcoreData hcodisjC
          (fun α hα co hco => (hcsubC α hα co hco).2)
          (fun α hα => candidate_cores_finite c _ n α hα) (hscc n hn).2 MD.hNW0 MD.hcap MD.hcnt hB
          ⟨α'.center, hcB, hcen⟩
        have hMc : M.center ∈ cube (latticePoint z) (33 * p.S.r (n + 1)) := by
          have hαM : PDE.vecEuclideanNorm (α'.center - M.center) ≤ M.radius := hsub hcB
          have hMr := hr4 M hM
          have h1 := RecordsSeal.recordsSeal_mem_cube_of_near (by linarith only [hT0]) hxz
            (show PDE.vecEuclideanNorm (M.center - x) ≤ p.S.r (n + 1) / 2 by
              have ht := norm_sub_triangle M.center α'.center x
              rw [PDE.vecEuclideanNorm_sub_comm M.center α'.center] at ht
              linarith only [ht, hαM, hMr, hxd, hα'r, PDE.vecEuclideanNorm_sub_comm x α'.center])
          rw [show 32 * p.S.r (n + 1) + 2 * (p.S.r (n + 1) / 2) = 33 * p.S.r (n + 1) by ring] at h1
          exact h1
        exact ⟨M, hadm M hM hMc, hancM (mem_singleton α')⟩
      have hCincl : c.mask n ∩ cube (latticePoint z) (32 * p.S.r (n + 1)) ⊆
          pendingMaterial (c.holes (n + 1)) (c.pendingNext n) ∪ c.newRegion n := by
        rintro x ⟨⟨q, hq, B, hB, hxB⟩, hxz⟩
        exact RecordsSeal.recordsSeal_region_subset c (by omega) hT0.le hreb1 hreb2 hRcore hcand
          (fun α' hα' co hco => (hcsubC α' hα' co hco).1) hposC hcRad hcodisjC hgdate' hgcand hgcores
          hgroup hq hB hxB hxz hxB
      have hpend := hstep.2.2.1
      -- the installation
      obtain ⟨hnext, w, hw, hρ, hh⟩ := hstep.2.2.2
      obtain ⟨⟨-, -⟩, hid, hoffI, hnewI, -, hiib, hiii, -⟩ :=
        hinst run n hn hrun hI ω hω c rfl w hw
      have hdisjA : (c.admitted n).PairwiseDisjoint repairBall :=
        (hrdisj c rfl n hn hH.1 hH.2).subset (fun γ hγ => hγ.2.1)
      have hγpos : ∀ γ ∈ c.admitted n, 0 < γ.radius := by
        intro γ hγ
        have h1 := (hgroupsz γ hγ.2.1).1
        have h2 := (hgroupsz γ hγ.2.1).2.1
        have h3 : 0 < p.S.r n ^ (1 + 0.37 * p.K.tau p.α) := Real.rpow_pos_of_pos hr0 _
        linarith only [h1, h2, h3]
      have hadmc : (c.admitted n).Countable := by
        refine Set.PairwiseDisjoint.countable_of_isOpen (s := repairBall) hdisjA
          (fun γ _ => RecordsSeal.recordsSeal_isOpen_repairBall γ) (fun γ hγ => ⟨γ.center, ?_⟩)
        change PDE.vecEuclideanNorm (γ.center - γ.center) < 2 * γ.radius
        rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
        linarith only [hγpos γ hγ]
      have hH1 := hF.holeFacts (n + 1) (run.state (n + 1) ω) hst1.1
      have hHolesO1 : ∀ D ∈ c.holes (n + 1), IsOpen D.carrier := fun D hD => (hH1.hole D hD).1
      have hHolesC1 : (c.holes (n + 1)).Countable := by
        refine Set.PairwiseDisjoint.countable_of_isOpen (s := Hole.carrier) ?_ hHolesO1 ?_
        · intro D hD D' hD' hne
          by_contra hnd
          exact hne (hH1.disjoint D hD D' hD' (Set.not_disjoint_iff_nonempty_inter.mp hnd))
        · intro D hD
          exact ⟨D.rootCenter, (hH1.hole D hD).2.1⟩
      have hdz : ∀ γ ∈ c.admitted n, ∀ β ∈ (c.st n).labels,
          ∀ᵐ x ∂(volume.restrict (eBall β.center (4 * (cRad d * β.radius)))), (w γ).dzeta x = 0 := by
        intro γ hγ β hβ
        obtain ⟨-, hcut⟩ := hcuts c rfl n hn hH.1 hH.2
        obtain ⟨Dζ, hDm, hDw, -, hDz⟩ := (hcut γ hγ).2.2.1
        have hwγ := hw γ hγ
        have huniq := hasWeakGradient_ae_unique hwγ.2.2.2.1 hDm hwγ.2.2.2.2 hDw
        filter_upwards [ae_restrict_of_ae huniq, hDz β hβ] with x h1 h2
        rw [h1]; exact h2
      have hr0' : ∀ γ ∈ c.admitted n, ∀ β ∈ (c.st n).labels,
          ∀ᵐ x ∂(volume.restrict (eBall β.center (4 * (cRad d * β.radius)))),
            c.rGroup kit n γ (w γ) x = 0 := by
        intro γ hγ β hβ
        filter_upwards [hdz γ hγ β hβ] with x hx
        unfold RepairCtx.rGroup
        have hz0 : ∀ M : PDE.Mat d, PDE.matVecMul M 0 = 0 := fun M => by
          ext i; simp [PDE.matVecMul]
        split_ifs
        · rw [hx, hz0, hz0]; simp
        · rfl
      have hroot : ∀ D ∈ c.holes n, ∃ β ∈ (c.st n).labels,
          D.carrier ⊆ eBall β.center (4 * (cRad d * β.radius)) := by
        intro D hD
        obtain ⟨hout, β, hβ, hc', hr'⟩ := HD.hroots D hD
        refine ⟨β, hβ, fun y hy => ?_⟩
        have h1 : PDE.vecEuclideanNorm (y - D.rootCenter) < 1.01 * D.rootRadius := hout hy
        rw [hc', hr'] at h1
        have hrr : 0 < cRad d * β.radius := mul_pos (cRad_pos d) (MD.hH.1.1 β hβ).1
        change PDE.vecEuclideanNorm (y - β.center) < 4 * (cRad d * β.radius)
        linarith only [h1, hrr]
      have hci1 : ∀ D ∈ c.holes (n + 1),
          (D.carrier ∩ pendingMaterial (c.holes (n + 1)) (c.pendingNext n)).Nonempty →
          D.carrier ⊆ pendingMaterial (c.holes (n + 1)) (c.pendingNext n) := by
        rintro D hD ⟨x, hxD, hxp⟩
        obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hxp
        have := (hci run n hrun hI ω hω c rfl (n + 1) le_rfl (eBall e.baseCenter e.baseRadius) D hD
          ⟨x, hxD, hxe⟩).2
        exact fun y hy => mem_iUnion₂.mpr ⟨e, he, this hy⟩
      have hregion : ∀ D ∈ c.holes n, (D.carrier ∩ c.mask n).Nonempty →
          (D.carrier ∩ cube (latticePoint z) (32 * p.S.r (n + 1))).Nonempty →
          D.carrier ⊆ pendingMaterial (c.holes (n + 1)) (c.pendingNext n) ∪ c.newRegion n := by
        rintro D hD ⟨x, hxD, q, hq, B, hB, hxB⟩ ⟨x₀, hx₀D, hx₀z⟩ y hy
        have hDB := (hci run n hrun hI ω hω c rfl n (Nat.le_succ n) B D hD ⟨x, hxD, hxB⟩).2
        exact RecordsSeal.recordsSeal_region_subset c (by omega) hT0.le hreb1 hreb2 hRcore hcand
          (fun α' hα' co hco => (hcsubC α' hα' co hco).1) hposC hcRad hcodisjC hgdate' hgcand
          hgcores hgroup hq hB (hDB hx₀D) hx₀z (hDB hy)
      have hmeasN := (RecordsSeal.recordsSeal_isOpen_newRegion c n).measurableSet
      have hHs := RecordsSeal.recordsSeal_H4s c (z := z) (T := p.S.r (n + 1))
        (fun x => (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x)
        (fun γ x => c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x)
        (fun γ x => c.rGroup kit n γ (w γ) x) hoffI hid hnewI hr0'
        (fun β _ => (isOpen_eBall _ _).measurableSet) hadmc hHolesC1
        (fun D hD => (hHolesO1 D hD).measurableSet) hmeasN
        (fun γ _ => (RecordsSeal.recordsSeal_isOpen_repairBall γ).measurableSet) hci1
        (fun D hD hdis => (hrebI.1 D (Or.inr hD) hdis).1) (fun D hD hne => hrebI.2 D (Or.inr hD) hne)
        hregion hsealed hroot hT0.le
      refine ⟨?_, ?_, ?_⟩
      · unfold SealAt
        rw [hpend]; exact hHs
      · -- (H4)(b)
        have hlab1 : (run.state (n + 1) ω).labels = c.nextLabels n := hstep.2.1
        have hrem : ∀ x, x ∉ (⋃ h ∈ c.holes (n + 1), h.carrier) →
            x ∉ removedSet c.p (n + 1) (c.nextLabels n) := by
          intro x hx hxr
          rw [← hlab1] at hxr
          exact hx ((hremS (n + 1) _ hst1.1).2 ((hremS (n + 1) _ hst1.1).1 hxr))
        have hθb : ∀ γ ∈ c.admitted n, ∀ x, 0 ≤ c.theta n γ x ∧ c.theta n γ x ≤ 1 := by
          intro γ hγ x
          refine RecordsSeal.recordsSeal_theta_mem c n γ x
            (finite_of_encard_le_coe (hcardG γ hγ.2.1).2) fun α hα => ?_
          exact mul_pos (cRad_pos d) (hposC α (RecordsSeal.recordsSeal_group_ancestor c hGroupIn hγ.2.1 hα).1)
        obtain ⟨hn1, hn2⟩ := hnum n
        set K₁ : ℝ := |C| * p.S.r n ^ (-(0.17 * p.K.tau p.α)) with hK₁
        set B' : ℝ := |C| * p.S.r n ^ (-(2.19 * p.K.tau p.α)) with hB'
        have hK0 : 0 ≤ K₁ := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hr0.le _)
        have hB0 : 0 ≤ B' := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hr0.le _)
        have hab : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ repairBall γ →
            x ∉ removedSet c.p (n + 1) (c.nextLabels n) →
            |c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x| ≤ 1 + K₁ := by
          intro γ hγ
          filter_upwards [hiib] with x hx hxγ hxr
          have h1 := hx (by rw [hlab1]; exact hxr)
          have hg := (c.installFactors_on_repairBall kit n w hdisjA hγ hxγ).1
          rw [hg] at h1
          have h2 : |c.gGroup n γ (w γ) x - 1| ≤ K₁ := by
            have := matOpNorm_nonneg' (c.hAddAll kit n w x)
            have h3 : C * p.S.r n ^ (-(0.17 * p.K.tau p.α)) ≤ K₁ :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hr0.le _)
            linarith only [h1, this, h3]
          have := RecordsSeal.recordsSeal_a_bound c n γ (w γ) (hγpos γ hγ) hxγ
            (hθb γ hγ x).1 (hθb γ hγ x).2
          linarith only [this, h2]
        have hrAll : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
            PDE.vecEuclideanNorm (c.rAll kit n w x) ≤ B' / p.S.r (n + 1) := by
          refine RecordsSeal.recordsSeal_ae_le_of_top hT0 hB0 (le_trans hiii ?_)
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C)
            (Real.rpow_nonneg hr0.le _))
        have hrb : ∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ repairBall γ →
            PDE.vecEuclideanNorm (c.rGroup kit n γ (w γ) x) ≤ B' / p.S.r (n + 1) := by
          intro γ hγ
          filter_upwards [hrAll] with x hx hxγ
          rw [← RecordsSeal.recordsSeal_rAll_eq c kit n w hdisjA hγ hxγ]
          exact hx
        have hHpt := RecordsSeal.recordsSeal_H4b_point c (z := z) (T := p.S.r (n + 1))
          (K₁ := K₁) (R := B' / p.S.r (n + 1))
          (fun x => (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x)
          (fun γ x => c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x)
          (fun γ x => c.rGroup kit n γ (w γ) x) hK0 (div_nonneg hB0 hT0.le) hT0.le hoffI hid hnewI
          hHs hCincl hrem hab hrb hadmc hmeasN
          (fun γ _ => (RecordsSeal.recordsSeal_isOpen_repairBall γ).measurableSet)
        intro x hx
        have hxsub : cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)) := hx
        have hx34 : cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1)) :=
          hxsub.trans (cube_subset_cube_of_le _ (by linarith only [hT0]))
        have hgb := hbound x hx34
        have hrepN := hrun.state_representative (n + 1) le_rfl ω
        have hmeasP : MeasurableSet (pendingMaterial (c.holes (n + 1)) (c.pendingNext n)) :=
          (RecordsSeal.recordsSeal_isOpen_pending hHolesO1 _).measurableSet
        rw [hpend]
        have hεL : 0 ≤ p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)) := by
          refine mul_nonneg (div_nonneg (Real.rpow_nonneg hT0.le _) (by positivity))
            (Real.rpow_nonneg ?_ _)
          exact div_nonneg (hierarchy_radius_pos p.S (n + 1 + 1)).le hT0.le
        have hgm : ∀ y, 0 ≤ (c.mask n)ᶜ.indicator (fun y => PDE.vecEuclideanNorm (c.eNew n y)) y :=
          fun y => Set.indicator_nonneg (fun _ _ => PDE.vecEuclideanNorm_nonneg _) y
        refine RecordsSeal.recordsSeal_H4b_assemble (p := ((2 * d : ℕ) : ℝ≥0∞))
          (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)
          (Nat.one_le_cast.mpr (by omega)) (Foundations.PoincareForms.volume_cube_pos x hT0)
          (Foundations.PoincareForms.volume_cube_lt_top x hT0) (A := 1 + K₁)
          (R := B' / p.S.r (n + 1)) (T := p.S.r (n + 1))
          (G := 1 / 2 * p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)))
          (E := p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)))
          (f := (pendingMaterial (c.holes (n + 1)) (c.pendingNext n))ᶜ.indicator
            (fun y => PDE.vecEuclideanNorm ((run.state (n + 1) ω).residual ω (p.S.m (n + 1)) y)))
          (g := (c.mask n)ᶜ.indicator (fun y => PDE.vecEuclideanNorm (c.eNew n y)))
          (by linarith only [hK0]) (div_nonneg hB0 hT0.le) hT0.le (by linarith only [hεL]) ?_ ?_
          (fun y => Set.indicator_nonneg (fun _ _ => PDE.vecEuclideanNorm_nonneg _) y) hgm hgb ?_
        · exact ((aestronglyMeasurable_residual hω hrepN (p.S.m (n + 1))).indicator
            hmeasP.compl).mono_measure Measure.restrict_le_self
        · rw [ae_restrict_iff' (isOpen_cube' x _).measurableSet]
          filter_upwards [hHpt] with y hy hyU
          exact hy (hxsub hyU)
        · have hE0 := hεL
          have hTB : p.S.r (n + 1) * (B' / p.S.r (n + 1)) = B' := mul_div_cancel₀ _ hT0.ne'
          nlinarith only [hn1, hn2, hE0, hTB]
      · rw [hpend]; exact hCincl
  · refine ⟨(hadm (n + 1) le_rfl).1, (hadm (n + 1) le_rfl).2, fun γ hγ => ?_⟩
    by_cases h8 : 8 ≤ n
    · subst hc
      have hH := (hI n le_rfl).h2 ω hω
      obtain ⟨-, -, -, -, hE, -⟩ := hiso (RepairCtx.ofRun p (good p kit run) run ω) rfl n h8 hH.1 hH.2
      refine ⟨(hnew (RepairCtx.ofRun p (good p kit run) run ω) rfl n h8 hH.1 hH.2).2.2 γ hγ, fun q hq => ?_⟩
      obtain ⟨co, hco, hqco⟩ := hq
      obtain ⟨α, hα, hcoα⟩ := mem_iUnion₂.mp hco
      exact (hE γ hγ.2.1 α hα).2.2 q ⟨co, hco, hqco⟩
    · exact absurd hγ.1 (by omega)

end IsotropicDrift.Construction

end
