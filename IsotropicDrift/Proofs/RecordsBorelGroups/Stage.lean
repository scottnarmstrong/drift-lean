/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.Records
public import IsotropicDrift.Proofs.RecordsBorelGroups.BallListing
import IsotropicDrift.Proofs.RecordsBorelGroups.MergeListing
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The cores, candidates and groups of a stage are listed (Section 13)

At the stage `m ≤ n`, given the activity of the records as a measurable predicate on the record
listing, the cores (the first merge and the absorption steps), the candidates and the groups are
listed random families of balls: each merge is Borel and each list of inputs is a measurable
image or filter of a listing.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The base listing of the cores: even indices are the records, odd indices the labels. -/
@[expose] def rbgBase (q : ℕ → Ω → Record d) (lab : ℕ → Ω → Label d) (i : ℕ) (ω : Ω) :
    Record d ⊕ Label d :=
  if i % 2 = 0 then Sum.inl (q (i / 2) ω) else Sum.inr (lab (i / 2) ω)

/-- The base indices present. -/
@[expose] def rbgBaseSet (S SL : Ω → Set ℕ) (ω : Ω) : Set ℕ :=
  {i | (i % 2 = 0 ∧ i / 2 ∈ S ω) ∨ (¬ i % 2 = 0 ∧ i / 2 ∈ SL ω)}

omit [MeasurableSpace Ω] in
theorem rbgBase_even (q : ℕ → Ω → Record d) (lab : ℕ → Ω → Label d) (j : ℕ) (ω : Ω) :
    rbgBase q lab (2 * j) ω = Sum.inl (q j ω) := by
  have h1 : (2 * j) % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  simp only [rbgBase, h1, h2, ite_true]

omit [MeasurableSpace Ω] in
theorem rbgBase_odd (q : ℕ → Ω → Record d) (lab : ℕ → Ω → Label d) (j : ℕ) (ω : Ω) :
    rbgBase q lab (2 * j + 1) ω = Sum.inr (lab j ω) := by
  have h1 : ¬ (2 * j + 1) % 2 = 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp only [rbgBase, h2, ite_eq_right h1]

omit [MeasurableSpace Ω] in
theorem rbgBase_eq_inl_iff {q : ℕ → Ω → Record d} {lab : ℕ → Ω → Label d} {i : ℕ} {ω : Ω}
    {r : Record d} : rbgBase q lab i ω = Sum.inl r ↔ i % 2 = 0 ∧ q (i / 2) ω = r := by
  unfold rbgBase
  split_ifs with h
  · simp only [Sum.inl.injEq, h, true_and]
  · simp only [h, false_and]

omit [MeasurableSpace Ω] in
theorem rbgBase_injOn {q : ℕ → Ω → Record d} {lab : ℕ → Ω → Label d} {S SL : Ω → Set ℕ}
    (hq : ∀ ω, InjOn (fun j => q j ω) (S ω)) (hl : ∀ ω, InjOn (fun j => lab j ω) (SL ω))
    (ω : Ω) : InjOn (fun i => rbgBase q lab i ω) (rbgBaseSet S SL ω) := by
  intro i hi k hk he
  change rbgBase q lab i ω = rbgBase q lab k ω at he
  unfold rbgBase at he
  split_ifs at he with h1 h2 h2
  · have hi' : i / 2 ∈ S ω := hi.elim (fun h => h.2) fun h => absurd h1 h.1
    have hk' : k / 2 ∈ S ω := hk.elim (fun h => h.2) fun h => absurd h2 h.1
    have := hq ω hi' hk' (Sum.inl.inj he)
    omega
  · have hi' : i / 2 ∈ SL ω := hi.elim (fun h => absurd h.1 h1) fun h => h.2
    have hk' : k / 2 ∈ SL ω := hk.elim (fun h => absurd h.1 h2) fun h => h.2
    have := hl ω hi' hk' (Sum.inr.inj he)
    omega

/-- The listings of the labels, cores, candidates and groups of the stage `m`. -/
structure RbgStage {c : Ω → RepairCtx d} {n : ℕ} (R : RbgRecords c n) (m : ℕ)
    (A : Ω → Set (Record d)) where
  /-- The labels of the stage. -/
  lab : ℕ → Ω → Label d
  /-- The label indices present. -/
  SL : Ω → Set ℕ
  hlab : ∀ j, Measurable (lab j)
  hSL : ∀ j, Measurable fun ω => j ∈ SL ω
  lab_injOn : ∀ ω, InjOn (fun j => lab j ω) (SL ω)
  lab_image : ∀ ω, (fun j => lab j ω) '' SL ω = ((c ω).st m).labels
  /-- The cores. -/
  cores : RbgBalls Ω d
  /-- The candidates. -/
  cands : RbgBalls Ω d
  /-- The groups. -/
  groups : RbgBalls Ω d
  cores_good : cores.Good (rbgBaseSet R.S SL)
  cores_injOn : ∀ ω, InjOn (fun j => cores.ball (rbgBase R.q lab) j ω) (cores.S ω)
  cores_family : ∀ ω, cores.family (rbgBase R.q lab) ω = (c ω).cores (A ω) m
  cands_good : cands.Good cores.S
  cands_injOn : ∀ ω, InjOn (fun j => cands.ball (cores.ball (rbgBase R.q lab)) j ω) (cands.S ω)
  cands_family : ∀ ω, cands.family (cores.ball (rbgBase R.q lab)) ω =
    (c ω).candidates (A ω) m
  groups_good : groups.Good cands.S
  groups_injOn : ∀ ω, InjOn (fun j => groups.ball
    (cands.ball (cores.ball (rbgBase R.q lab))) j ω) (groups.S ω)
  groups_family : ∀ ω, groups.family (cands.ball (cores.ball (rbgBase R.q lab))) ω =
    (c ω).groups (A ω) m

private theorem measurable_label_radius' : Measurable fun β : Label d => β.radius :=
  measurable_fst.comp (measurable_snd.comp (comap_measurable Label.toTuple))

private theorem measurable_label_center' : Measurable fun β : Label d => β.center :=
  measurable_fst.comp (comap_measurable Label.toTuple)

private theorem measurable_label_generation' : Measurable fun β : Label d => β.generation :=
  measurable_snd.comp (measurable_snd.comp (comap_measurable Label.toTuple))

private theorem cRad_pos' : 0 < cRad d := by
  unfold cRad
  have h : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [h]

/-- **The cores, candidates and groups of the stage `m ≤ n` are listed.** -/
theorem rbg_exists_stage (hd : 3 ≤ d) {p : ConstructionParams d} {c : Ω → RepairCtx d}
    {n : ℕ} (H : RbgData p c n) (R : RbgRecords c n) {m : ℕ} (hm : m ≤ n)
    {A : Ω → Set (Record d)} (hA : ∀ j, Measurable fun ω => j ∈ R.S ω ∧ R.q j ω ∈ A ω)
    (hAsub : ∀ ω, ∀ q ∈ A ω, ∃ j ∈ R.S ω, R.q j ω = q) :
    Nonempty (RbgStage R m A) := by
  have hd0 : 0 < d := by omega
  have hr : ∀ k, 0 < p.S.r k := hierarchy_radius_pos p.S
  obtain ⟨lab, SL, hlab, hSL, hlabinj, hlabimg'⟩ := H.labels m hm
  have hlabimg : ∀ ω, (fun j => lab j ω) '' SL ω = ((c ω).st m).labels := hlabimg'
  set β₁ := rbgBase R.q lab with hβ₁
  set T₁ := rbgBaseSet R.S SL with hT₁
  have hinj₁ : ∀ ω, InjOn (fun i => β₁ i ω) (T₁ ω) :=
    rbgBase_injOn R.injOn hlabinj
  -- the inputs of the first core merge
  have hcoreInputs : RbgBallsListed β₁ T₁ fun ω => (c ω).coreInputs (A ω) m := by
    let N : RbgBalls Ω d :=
      { S := fun ω => {j | (j ∈ R.S ω ∧ R.q j ω ∈ A ω) ∧
          (m + 1 ≤ R.date j + 9 ∧ R.date j + 5 ≤ m + 1)}
        c := R.y
        r := fun j ω => 2.3 * R.rad j ω
        w := fun _ _ => 1
        M := fun j _ => {2 * j}
        hS := fun j => (hA j).and measurable_const
        hc := R.hy
        hr := fun j => (R.hrad j).const_mul 2.3
        hw := fun _ => measurable_const
        hM := fun _ _ => measurable_const }
    refine rbg_ballsListed_of_good hinj₁ N (fun ω j hj => ?_) fun ω => ?_
    · refine ⟨?_, finite_singleton _, singleton_nonempty _, ?_, le_rfl⟩
      · rintro i hi
        rw [mem_singleton_iff.1 hi]
        have h1 : (2 * j) % 2 = 0 := by omega
        have h2 : 2 * j / 2 = j := by omega
        exact Or.inl ⟨h1, h2.symm ▸ hj.1.1⟩
      · exact mul_pos (by norm_num) (R.rad_pos ω j hj.1.1)
    · have hball : ∀ j, N.ball β₁ j ω =
          ⟨R.y j ω, 2.3 * R.rad j ω, 1, {Sum.inl (R.q j ω)}⟩ := by
        intro j
        simp only [RbgBalls.ball, N, image_singleton, hβ₁, rbgBase_even]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨j, hj, rfl⟩
        refine ⟨R.q j ω, hj.1.2, ?_⟩
        rw [R.q_date ω j]
        exact ⟨hj.2.1, hj.2.2, R.y j ω, R.rad j ω,
          (R.least ω j hj.1.1 _ _).2 ⟨rfl, rfl⟩, hball j⟩
      · rintro b ⟨q, hq, h1, h2, y, r, hleast, rfl⟩
        obtain ⟨j, hj, rfl⟩ := hAsub ω q hq
        obtain ⟨rfl, rfl⟩ := (R.least ω j hj _ _).1 hleast
        rw [R.q_date ω j] at h1 h2
        exact ⟨j, ⟨⟨hj, hq⟩, h1, h2⟩, hball j⟩
  -- the absorption steps
  have hlabelBalls : ∀ k, RbgBallsListed β₁ T₁ fun ω =>
      {b | ∃ β ∈ ((c ω).st m).labels, β.generation = k ∧ b = RepairCtx.labelBall β} := by
    intro k
    let N : RbgBalls Ω d :=
      { S := fun ω => {j | j ∈ SL ω ∧ (lab j ω).generation = k}
        c := fun j ω => (lab j ω).center
        r := fun j ω => 6 * (cRad d * (lab j ω).radius)
        w := fun _ _ => 1
        M := fun j _ => {2 * j + 1}
        hS := fun j => (hSL j).and
          ((measurable_label_generation'.comp (hlab j)).eq measurable_const)
        hc := fun j => measurable_label_center'.comp (hlab j)
        hr := fun j => ((measurable_label_radius'.comp (hlab j)).const_mul
          (cRad d)).const_mul 6
        hw := fun _ => measurable_const
        hM := fun _ _ => measurable_const }
    have hmem : ∀ ω j, j ∈ SL ω → lab j ω ∈ ((c ω).st m).labels := fun ω j hj =>
      hlabimg ω ▸ ⟨j, hj, rfl⟩
    refine rbg_ballsListed_of_good hinj₁ N (fun ω j hj => ?_) fun ω => ?_
    · refine ⟨?_, finite_singleton _, singleton_nonempty _, ?_, le_rfl⟩
      · rintro i hi
        rw [mem_singleton_iff.1 hi]
        have h1 : ¬ (2 * j + 1) % 2 = 0 := by omega
        have h2 : (2 * j + 1) / 2 = j := by omega
        exact Or.inr ⟨h1, h2.symm ▸ hj.1⟩
      · have hpos := ((H.adm m hm ω).1.1 _ (hmem ω j hj.1)).1
        exact mul_pos (by norm_num) (mul_pos cRad_pos' hpos)
    · have hball : ∀ j, N.ball β₁ j ω = RepairCtx.labelBall (lab j ω) := by
        intro j
        simp only [RbgBalls.ball, N, image_singleton, hβ₁, rbgBase_odd, RepairCtx.labelBall]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨j, hj, rfl⟩
        exact ⟨lab j ω, hmem ω j hj.1, hj.2, hball j⟩
      · rintro b ⟨β, hβ, hk, rfl⟩
        rw [← hlabimg ω] at hβ
        obtain ⟨j, hj, rfl⟩ := hβ
        exact ⟨j, ⟨hj, hk⟩, hball j⟩
  have hW0 : ∀ ω, (c ω).p.capW0 m = p.capW0 m := fun ω =>
    congrArg (fun p : ConstructionParams d => p.capW0 m) (H.par ω)
  have hW1 : ∀ ω, (c ω).p.capW1 m = p.capW1 m := fun ω =>
    congrArg (fun p : ConstructionParams d => p.capW1 m) (H.par ω)
  have hafter : ∀ i, RbgBallsListed β₁ T₁ fun ω => (c ω).coresAfter (A ω) m i := by
    intro i
    induction i with
    | zero =>
      have he : (fun ω => (c ω).coresAfter (A ω) m 0) =
          fun ω => mergeOutput 6 (p.capW0 m) ((c ω).coreInputs (A ω) m) := by
        funext ω
        rw [← hW0 ω]
        rfl
      rw [he]
      exact rbg_ballsListed_mergeOutput hd0 hinj₁ _ _ hcoreInputs
    | succ i ih =>
      have hU := rbg_ballsListed_union hinj₁ (rbg_ballsListed_weightOne hinj₁ ih)
        (hlabelBalls (max 9 (m - 3) + i))
      have hM := rbg_ballsListed_mergeOutput hd0 hinj₁ 6 (p.capW1 m) hU
      have hF := rbg_ballsListed_filter hM
        (fun _ b => ∃ q : Record d, Sum.inl q ∈ b.ancestry) fun L _ j => by
          have he : (fun ω => ∃ q : Record d, Sum.inl q ∈ (L.ball β₁ j ω).ancestry) =
              fun ω => ∃ i, i ∈ L.M j ω ∧ i % 2 = 0 := by
            funext ω
            refine propext ⟨?_, ?_⟩
            · rintro ⟨q, k, hk, he⟩
              exact ⟨k, hk, (rbgBase_eq_inl_iff.1 he).1⟩
            · rintro ⟨k, hk, h2⟩
              exact ⟨R.q (k / 2) ω, k, hk, rbgBase_eq_inl_iff.2 ⟨h2, rfl⟩⟩
          rw [he]
          exact Measurable.exists fun i => (L.hM j i).and measurable_const
      have he : (fun ω => (c ω).coresAfter (A ω) m (i + 1)) = fun ω =>
          {b | b ∈ mergeOutput 6 (p.capW1 m)
            ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) ''
                (c ω).coresAfter (A ω) m i ∪
              {b | ∃ β ∈ ((c ω).st m).labels, β.generation = max 9 (m - 3) + i ∧
                b = RepairCtx.labelBall β}) ∧ ∃ q : Record d, Sum.inl q ∈ b.ancestry} := by
        funext ω
        rw [← hW1 ω]
        rfl
      rw [he]
      exact hF
  obtain ⟨L1, hL1, hL1inj, hL1fam⟩ := hafter (m + 1 - max 9 (m - 3))
  -- the candidates
  set β₂ := L1.ball β₁ with hβ₂
  have hcandInputs : RbgBallsListed β₂ L1.S fun ω => (c ω).candInputs (A ω) m := by
    let a : ℝ := p.S.r m ^ (2.1 * p.K.tau p.α) * p.S.r (m + 1 - 9)
    let b : ℝ := p.S.r m ^ (0.20 * p.K.tau p.α)
    have hb : 0 < b := Real.rpow_pos_of_pos (hr m) _
    let N : RbgBalls Ω d :=
      { S := L1.S
        c := L1.c
        r := fun j ω => max a (b * L1.r j ω)
        w := fun _ _ => 1
        M := fun j _ => {j}
        hS := L1.hS
        hc := L1.hc
        hr := fun j => measurable_const.max ((L1.hr j).const_mul b)
        hw := fun _ => measurable_const
        hM := fun _ _ => measurable_const }
    refine rbg_ballsListed_of_good hL1inj N (fun ω j hj => ?_) fun ω => ?_
    · refine ⟨singleton_subset_iff.2 hj, finite_singleton _, singleton_nonempty _, ?_, le_rfl⟩
      exact lt_max_of_lt_right (mul_pos hb (hL1 ω j hj).2.2.2.1)
    · have hpar : ∀ co : CoreBall d,
          max ((c ω).p.S.r m ^ (2.1 * (c ω).p.K.tau (c ω).p.α) *
              (c ω).p.S.r (m + 1 - 9))
            ((c ω).p.S.r m ^ (0.20 * (c ω).p.K.tau (c ω).p.α) * co.radius) =
          max a (b * co.radius) := fun co =>
        congrArg (fun p : ConstructionParams d =>
          max (p.S.r m ^ (2.1 * p.K.tau p.α) * p.S.r (m + 1 - 9))
            (p.S.r m ^ (0.20 * p.K.tau p.α) * co.radius)) (H.par ω)
      have hball : ∀ j, N.ball β₂ j ω =
          ⟨(β₂ j ω).center, max a (b * (β₂ j ω).radius), 1, {β₂ j ω}⟩ := by
        intro j
        simp only [RbgBalls.ball, N, image_singleton]
        rfl
      have hcores : (c ω).cores (A ω) m = (fun j => β₂ j ω) '' L1.S ω := (hL1fam ω).symm
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨j, hj, rfl⟩
        refine ⟨β₂ j ω, hcores ▸ ⟨j, hj, rfl⟩, ?_⟩
        rw [hpar]
        exact hball j
      · rintro e ⟨co, hco, rfl⟩
        rw [hcores] at hco
        obtain ⟨j, hj, rfl⟩ := hco
        rw [hpar]
        exact ⟨j, hj, hball j⟩
  have hcands : RbgBallsListed β₂ L1.S fun ω => (c ω).candidates (A ω) m := by
    have h := rbg_ballsListed_mergeOutput hd0 hL1inj p.K.rSep (p.capW0 m) hcandInputs
    have he : (fun ω => (c ω).candidates (A ω) m) = fun ω =>
        mergeOutput p.K.rSep (p.capW0 m) ((c ω).candInputs (A ω) m) := by
      funext ω
      have hp : (c ω).p.K.rSep = p.K.rSep :=
        congrArg (fun p : ConstructionParams d => p.K.rSep) (H.par ω)
      rw [← hW0 ω, ← hp]
      rfl
    rw [he]
    exact h
  obtain ⟨L2, hL2, hL2inj, hL2fam⟩ := hcands
  -- the groups
  set β₃ := L2.ball β₂ with hβ₃
  let rg : ℝ := 2 * p.S.bigL m ^ (-(1 / 4 : ℝ)) * p.S.r (m + 1)
  have hrg : 0 < rg := by
    have hL : 0 < p.S.bigL m := div_pos (hr _) (hr _)
    exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hL _)) (hr _)
  have hgroupInputs : RbgBallsListed β₃ L2.S fun ω => (c ω).groupInputs (A ω) m := by
    -- qualification and veto of the `j`-th candidate on the listings
    let Q : ℕ → Ω → Prop := fun j ω => ∃ a, a ∈ L2.M j ω ∧
      ∃ i, i ∈ L1.M a ω ∧ i % 2 = 0 ∧ R.date (i / 2) + 9 = m + 1
    have hQ : ∀ j, Measurable (Q j) := fun j => Measurable.exists fun a =>
      (L2.hM j a).and (Measurable.exists fun i => (L1.hM a i).and measurable_const)
    let V : ℕ → Ω → Prop := fun j ω => ∃ k, (k ∈ R.S ω ∧ R.q k ω ∈ A ω) ∧
      m + 1 ≤ R.date k + 4 ∧
      ((c ω).regionAt m (eBall (R.y k ω)
          ((2.1 + 0.01 * (((m + 1 : ℕ) : ℝ) - R.date k)) * R.rad k ω)) ∩
        (c ω).regionAt m (eBall (L2.c j ω) (6 * (cRad d * L2.r j ω)))).Nonempty
    have hV : ∀ j, Measurable (V j) := by
      intro j
      refine Measurable.exists fun k => (hA k).and (measurable_const.and ?_)
      exact rbg_measurable_inter_nonempty
        (H.rbgOpen_regionAt hm (rbgOpen_eBall (R.hy k) ((R.hrad k).const_mul _)))
        (H.rbgOpen_regionAt hm (rbgOpen_eBall (L2.hc j)
          (((L2.hr j).const_mul (cRad d)).const_mul 6)))
    let N : RbgBalls Ω d :=
      { S := fun ω => {j | j ∈ L2.S ω ∧ 9 ≤ m + 1 ∧ Q j ω ∧ ¬ V j ω}
        c := L2.c
        r := fun _ _ => rg
        w := fun j ω => (L2.M j ω).ncard
        M := fun j _ => {j}
        hS := fun j => (L2.hS j).and (measurable_const.and ((hQ j).and (hV j).not))
        hc := L2.hc
        hr := fun _ => measurable_const
        hw := fun j => rbg_measurable_ncard (L2.hM j)
        hM := fun _ _ => measurable_const }
    have hqual : ∀ ω, ∀ j ∈ L2.S ω, (Qualifies m (β₃ j ω) ↔ Q j ω) := by
      intro ω j hj
      constructor
      · rintro ⟨co, ⟨a, ha, rfl⟩, q, ⟨i, hi, hiq⟩, hdate⟩
        obtain ⟨h2, rfl⟩ := rbgBase_eq_inl_iff.1 hiq
        have haS : a ∈ L1.S ω := (hL2 ω j hj).1 ha
        have hiT := (hL1 ω a haS).1 hi
        have hiS : i / 2 ∈ R.S ω := hiT.elim (fun h => h.2) fun h => absurd h2 h.1
        rw [R.q_date ω _] at hdate
        exact ⟨a, ha, i, hi, h2, hdate⟩
      · rintro ⟨a, ha, i, hi, h2, hdate⟩
        have haS : a ∈ L1.S ω := (hL2 ω j hj).1 ha
        have hiT := (hL1 ω a haS).1 hi
        have hiS : i / 2 ∈ R.S ω := hiT.elim (fun h => h.2) fun h => absurd h2 h.1
        refine ⟨β₂ a ω, ⟨a, ha, rfl⟩, R.q (i / 2) ω,
          ⟨i, hi, rbgBase_eq_inl_iff.2 ⟨h2, rfl⟩⟩, ?_⟩
        rw [R.q_date ω _]
        exact hdate
    have hveto : ∀ ω j, ((∃ q, (c ω).Vetoes (A ω) m q (β₃ j ω)) ↔ V j ω) := by
      intro ω j
      constructor
      · rintro ⟨q, hq, hdate, B, ⟨y, r, hleast, rfl⟩, hne⟩
        obtain ⟨k, hk, rfl⟩ := hAsub ω q hq
        obtain ⟨rfl, rfl⟩ := (R.least ω k hk _ _).1 hleast
        rw [R.q_date ω k] at hdate
        refine ⟨k, ⟨hk, hq⟩, hdate, ?_⟩
        unfold recordBase at hne
        rw [R.q_date ω k] at hne
        exact hne
      · rintro ⟨k, ⟨hk, hq⟩, hdate, hne⟩
        refine ⟨R.q k ω, hq, ?_, _, ⟨R.y k ω, R.rad k ω,
          (R.least ω k hk _ _).2 ⟨rfl, rfl⟩, rfl⟩, ?_⟩
        · rw [R.q_date ω k]
          exact hdate
        · unfold recordBase
          rw [R.q_date ω k]
          exact hne
    have hcard : ∀ ω, ∀ j ∈ L2.S ω, (β₃ j ω).ancestry.ncard = (L2.M j ω).ncard := by
      intro ω j hj
      exact ((hL1inj ω).mono (hL2 ω j hj).1).ncard_image
    refine rbg_ballsListed_of_good hL2inj N (fun ω j hj => ?_) fun ω => ?_
    · refine ⟨singleton_subset_iff.2 hj.1, finite_singleton _, singleton_nonempty _, hrg, ?_⟩
      exact Nat.succ_le_iff.2 ((ncard_pos (hL2 ω j hj.1).2.1).2 (hL2 ω j hj.1).2.2.1)
    · have hpar : 2 * (c ω).p.S.bigL m ^ (-(1 / 4 : ℝ)) * (c ω).p.S.r (m + 1) = rg :=
        congrArg (fun p : ConstructionParams d =>
          2 * p.S.bigL m ^ (-(1 / 4 : ℝ)) * p.S.r (m + 1)) (H.par ω)
      have hball : ∀ j ∈ L2.S ω, N.ball β₃ j ω =
          ⟨(β₃ j ω).center, rg, (β₃ j ω).ancestry.ncard, {β₃ j ω}⟩ := by
        intro j hj
        rw [hcard ω j hj]
        simp only [RbgBalls.ball, N, image_singleton]
        rfl
      have hc : (c ω).candidates (A ω) m = (fun j => β₃ j ω) '' L2.S ω := (hL2fam ω).symm
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨j, hj, rfl⟩
        refine ⟨hj.2.1, β₃ j ω, hc ▸ ⟨j, hj.1, rfl⟩, (hqual ω j hj.1).2 hj.2.2.1,
          fun h => hj.2.2.2 ((hveto ω j).1 h), ?_⟩
        rw [hpar]
        exact hball j hj.1
      · rintro e ⟨h9, α, hα, hq, hv, rfl⟩
        rw [hc] at hα
        obtain ⟨j, hj, rfl⟩ := hα
        rw [hpar]
        exact ⟨j, ⟨hj, h9, (hqual ω j hj).1 hq, fun h => hv ((hveto ω j).2 h)⟩,
          hball j hj⟩
  have hgroups : RbgBallsListed β₃ L2.S fun ω => (c ω).groups (A ω) m := by
    have h := rbg_ballsListed_mergeOutput hd0 hL2inj 4 (p.capW0 m) hgroupInputs
    have he : (fun ω => (c ω).groups (A ω) m) = fun ω =>
        mergeOutput 4 (p.capW0 m) ((c ω).groupInputs (A ω) m) := by
      funext ω
      rw [← hW0 ω]
      rfl
    rw [he]
    exact h
  obtain ⟨L3, hL3, hL3inj, hL3fam⟩ := hgroups
  exact ⟨{
    lab := lab, SL := SL, hlab := hlab, hSL := hSL, lab_injOn := hlabinj
    lab_image := hlabimg, cores := L1, cands := L2, groups := L3
    cores_good := hL1, cores_injOn := hL1inj, cores_family := hL1fam
    cands_good := hL2, cands_injOn := hL2inj, cands_family := hL2fam
    groups_good := hL3, groups_injOn := hL3inj, groups_family := hL3fam }⟩

end IsotropicDrift.Proofs.RecordsBorelGroups

end
