/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.BallListing
public import IsotropicDrift.Construction.MergeFun
import IsotropicDrift.Proofs.RecordsBorelGroups.EnclosingBall
import IsotropicDrift.Proofs.Fill.SamplingComponents
import IsotropicDrift.Proofs.Merge.Enclosing
import IsotropicDrift.Proofs.Merge.Reach
import IsotropicDrift.Proofs.Merge.Round
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# A merge of a random family of balls is Borel (Section 13)

One round of the merge keeps the components of weight at most `W` of the joining graph, and
replaces each by the ball of least radius containing it.  On a listing the components are the
reachability classes of the indices, a component is represented by its least index, and the data
of the new ball are finite sums, unions and the least ball.  The merge itself is the round at the
first index at which the retained balls are isolated.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {ι : Type*}
variable {β : ℕ → Ω → ι} {T : Ω → Set ℕ} {F : Ω → Set (MBall d ι)}

private theorem merged_singleton (hd : 0 < d) {B N : MBall d ι} (hr : 0 ≤ B.radius)
    (h : IsMergedBall {B} N) : N = B := by
  obtain ⟨⟨hsub, hmin⟩, hw, ha⟩ := h
  rw [biUnion_singleton] at hsub hmin
  have h1 : PDE.vecEuclideanNorm (N.center - B.center) + B.radius ≤ N.radius :=
    (rbg_closedEBall_subset_iff hd hr).1 hsub
  have h2 : N.radius ≤ B.radius := hmin B.center B.radius Subset.rfl
  have hn := PDE.vecEuclideanNorm_nonneg (N.center - B.center)
  have hc : N.center = B.center := sub_eq_zero.mp (PDE.vecEuclideanNorm_eq_zero_iff.mp
    (le_antisymm (by linarith only [h1, h2]) hn))
  have hrad : N.radius = B.radius := le_antisymm h2 (by linarith only [h1, hn])
  have hwt : N.weight = B.weight := by
    refine hw.unique ⟨?_, fun b h => ?_⟩
    · rintro m ⟨s, hs, rfl⟩
      calc ∑ C ∈ s, C.weight ≤ ∑ C ∈ ({B} : Finset (MBall d ι)), C.weight :=
            Finset.sum_le_sum_of_subset fun C hC =>
              Finset.mem_singleton.2 (mem_singleton_iff.1 (hs hC))
        _ = B.weight := Finset.sum_singleton _ _
    · exact h ⟨{B}, by simp, by simp⟩
  have han : N.ancestry = B.ancestry := by
    rw [ha, biUnion_singleton]
  cases N
  cases B
  simp only at hc hrad hwt han
  rw [hc, hrad, hwt, han]

private theorem merged_unique {C : Set (MBall d ι)} (hfin : C.Finite) (hne : C.Nonempty)
    (hr : ∀ B ∈ C, 0 ≤ B.radius) {M N : MBall d ι} (hM : IsMergedBall C M)
    (hN : IsMergedBall C N) : M = N := by
  have hEne : (⋃ B ∈ C, B.carrier).Nonempty := by
    obtain ⟨B, hB⟩ := hne
    exact ⟨B.center, mem_biUnion hB (MBall.center_mem_carrier B (hr B hB))⟩
  have hEb : Bornology.IsBounded (⋃ B ∈ C, B.carrier) := by
    refine (Bornology.isBounded_biUnion hfin).2 fun B _ => ?_
    refine (Metric.isBounded_closedBall (x := B.center) (r := B.radius)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (PDE.norm_le_vecEuclideanNorm _).trans hx
  have hq := (minEnclosingBall_existsUnique _ hEne hEb).unique hM.1 hN.1
  have hw := hM.2.1.unique hN.2.1
  have ha := hM.2.2.trans hN.2.2.symm
  cases M
  cases N
  simp only [Prod.mk.injEq] at hq
  simp only at hw ha
  rw [hq.1, hq.2, hw, ha]

/-- **One round of the merge of a listed family is listed.** -/
theorem rbg_ballsListed_mergeRound (hd : 0 < d) (hβ : ∀ ω, InjOn (fun i => β i ω) (T ω))
    (D : ℝ) (W : ℕ) (hF : RbgBallsListed β T F) :
    RbgBallsListed β T fun ω => mergeRoundSet D W (F ω) := by
  classical
  obtain ⟨L, hL, hinj, hfam⟩ := hF
  let adj : Ω → ℕ → ℕ → Prop := fun ω a b =>
    b ∈ L.S ω ∧ IsJoined D (L.ball β a ω) (L.ball β b ω)
  have hadj : ∀ a b, MeasurableSet {ω | adj ω a b} := by
    intro a b
    refine measurableSet_setOfPred.2 ((L.hS b).and ?_)
    exact (PDE.continuous_vecEuclideanNorm.measurable.comp ((L.hc a).sub (L.hc b))).le'
      (((L.hr a).add (L.hr b)).const_mul D)
  let comp : ℕ → Ω → Set ℕ := fun j ω => {k | Relation.ReflTransGen (adj ω) j k}
  have hcomp : ∀ j k, Measurable fun ω => k ∈ comp j ω := fun j k =>
    measurableSet_setOfPred.1 (measurableSet_fill_reachable adj hadj j k)
  have hsub : ∀ ω, ∀ j ∈ L.S ω, comp j ω ⊆ L.S ω := by
    intro ω j hj k hk
    induction hk with
    | refl => exact hj
    | tail _ h _ => exact h.1
  have himg : ∀ ω, ∀ j ∈ L.S ω,
      joinComponent D (F ω) (L.ball β j ω) = (fun k => L.ball β k ω) '' comp j ω := by
    intro ω j hj
    refine Subset.antisymm (fun B hB => ?_) ?_
    · induction hB with
      | refl => exact ⟨j, Relation.ReflTransGen.refl, rfl⟩
      | @tail B C _ h ih =>
        obtain ⟨k, hk, rfl⟩ := ih
        obtain ⟨hCF, hjoin⟩ := h
        rw [← hfam ω] at hCF
        obtain ⟨l, hl, rfl⟩ := hCF
        exact ⟨l, Relation.ReflTransGen.tail hk ⟨hl, hjoin⟩, rfl⟩
    · rintro _ ⟨k, hk, rfl⟩
      induction hk with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ h ih =>
        exact Relation.ReflTransGen.tail ih
          ⟨hfam ω ▸ ⟨b, h.1, rfl⟩, h.2⟩
  let over : ℕ → Ω → Prop := fun j ω =>
    ∃ s : Finset ℕ, (∀ k, k ∈ s → k ∈ comp j ω) ∧ W < ∑ k ∈ s, L.w k ω
  have hover : ∀ j, Measurable (over j) := fun j =>
    Measurable.exists fun s => (Measurable.forall fun k =>
      measurable_const.imp (hcomp j k)).and
        (measurable_const.lt (s.measurable_fun_sum fun k _ => L.hw k))
  have hover_iff : ∀ ω, ∀ j ∈ L.S ω,
      (IsOverCap W (joinComponent D (F ω) (L.ball β j ω)) ↔ over j ω) := by
    intro ω j hj
    rw [himg ω j hj]
    have hio : InjOn (fun k => L.ball β k ω) (comp j ω) := (hinj ω).mono (hsub ω j hj)
    constructor
    · rintro ⟨s, hs, hw⟩
      obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.1 hs
      refine ⟨s', fun k hk => hs' hk, ?_⟩
      rwa [Finset.sum_image (hio.mono hs')] at hw
    · rintro ⟨s, hs, hw⟩
      have hs' : (s : Set ℕ) ⊆ comp j ω := fun k hk => hs k hk
      refine ⟨s.image fun k => L.ball β k ω, ?_, ?_⟩
      · rw [Finset.coe_image]
        exact image_mono hs'
      · rwa [Finset.sum_image (hio.mono hs')]
  have hcfin : ∀ ω, ∀ j ∈ L.S ω, ¬ over j ω → (comp j ω).Finite := by
    intro ω j hj hno
    by_contra h
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h (W + 1)
    refine hno ⟨s, fun k hk => hs hk, ?_⟩
    have : s.card ≤ ∑ k ∈ s, L.w k ω := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun k hk => (hL ω k (hsub ω j hj (hs hk))).2.2.2.2
    omega
  let good : ℕ → Ω → Prop := fun j ω => j ∈ L.S ω ∧ ¬ over j ω
  have hgood : ∀ j, Measurable (good j) := fun j => (L.hS j).and (hover j).not
  let K : ℕ → Ω → Set ℕ := fun j ω =>
    {k | (good j ω ∧ k ∈ comp j ω) ∨ (¬ good j ω ∧ k = j)}
  have hKm : ∀ j k, Measurable fun ω => k ∈ K j ω := fun j k =>
    ((hgood j).and (hcomp j k)).or ((hgood j).not.and measurable_const)
  have hKgood : ∀ ω j, good j ω → K j ω = comp j ω := by
    intro ω j h
    ext k
    exact ⟨fun hk => hk.elim (fun h => h.2) (fun h' => absurd h h'.1),
      fun hk => Or.inl ⟨h, hk⟩⟩
  have hKfin : ∀ j ω, (K j ω).Finite := by
    intro j ω
    by_cases h : good j ω
    · rw [hKgood ω j h]
      exact hcfin ω j h.1 h.2
    · refine (finite_singleton j).subset fun k hk => ?_
      exact hk.elim (fun h' => absurd h'.1 h) fun h' => h'.2
  have hKne : ∀ j ω, (K j ω).Nonempty := by
    intro j ω
    refine ⟨j, ?_⟩
    by_cases h : good j ω
    · exact Or.inl ⟨h, Relation.ReflTransGen.refl⟩
    · exact Or.inr ⟨h, rfl⟩
  have hmeb : ∀ j, ∃ (z : Ω → PDE.Vec d) (R : Ω → ℝ), Measurable z ∧ Measurable R ∧
      ∀ ω, IsMinEnclosingBall (⋃ i ∈ K j ω, closedEBall (L.c i ω) (max (L.r i ω) 0))
        (z ω, R ω) := fun j =>
    rbg_exists_measurable_meb hd (hKm j) (hKfin j) (hKne j) L.hc
      (fun i => (L.hr i).max measurable_const) fun _ _ _ => le_max_right _ _
  choose z R hz hR hzR using hmeb
  let N : RbgBalls Ω d :=
    { S := fun ω => {j | good j ω ∧ ∀ k, k < j → ¬ k ∈ comp j ω}
      c := z
      r := R
      w := fun j ω => ∑ᶠ k ∈ K j ω, L.w k ω
      M := fun j ω => {i | ∃ k, k ∈ K j ω ∧ i ∈ L.M k ω}
      hS := fun j => (hgood j).and (Measurable.forall fun k =>
        measurable_const.imp (hcomp j k).not)
      hc := hz
      hr := hR
      hw := fun j => rbg_measurable_finsum (hKm j) (hKfin j) L.hw
      hM := fun j i => Measurable.exists fun k => (hKm j k).and (L.hM k i) }
  -- the new ball of a good component is its merged ball
  have hmerged : ∀ ω j, good j ω →
      IsMergedBall ((fun k => L.ball β k ω) '' comp j ω) (N.ball β j ω) := by
    intro ω j h
    have hK := hKgood ω j h
    have hfin := hcfin ω j h.1 h.2
    have hio : InjOn (fun k => L.ball β k ω) (comp j ω) := (hinj ω).mono (hsub ω j h.1)
    refine ⟨?_, ?_, ?_⟩
    · have he : (⋃ B ∈ (fun k => L.ball β k ω) '' comp j ω, B.carrier) =
          ⋃ i ∈ K j ω, closedEBall (L.c i ω) (max (L.r i ω) 0) := by
        rw [biUnion_image, hK]
        refine iUnion₂_congr fun i hi => ?_
        rw [max_eq_left (hL ω i (hsub ω j h.1 hi)).2.2.2.1.le]
        rfl
      rw [he]
      exact hzR j ω
    · have hlub := finite_weight_isLUB (hfin.image fun k => L.ball β k ω)
      have hsum : ∑ B ∈ (hfin.image fun k => L.ball β k ω).toFinset, B.weight =
          (N.ball β j ω).weight := by
        change _ = ∑ᶠ k ∈ K j ω, L.w k ω
        rw [← finsum_mem_eq_finite_toFinset_sum (fun B : MBall d ι => B.weight)
          (hfin.image fun k => L.ball β k ω), finsum_mem_image hio, hK]
        rfl
      rw [hsum] at hlub
      exact hlub
    · change (fun i => β i ω) '' {i | ∃ k, k ∈ K j ω ∧ i ∈ L.M k ω} = _
      rw [biUnion_image, hK]
      ext a
      simp only [mem_image, mem_ofPred_eq, mem_iUnion, exists_prop, RbgBalls.ball]
      constructor
      · rintro ⟨i, ⟨k, hk, hi⟩, rfl⟩
        exact ⟨k, hk, i, hi, rfl⟩
      · rintro ⟨k, hk, i, hi, rfl⟩
        exact ⟨i, ⟨k, hk, hi⟩, rfl⟩
  have hsingle : ∀ ω j, good j ω → ∀ B : MBall d ι,
      (fun k => L.ball β k ω) '' comp j ω = {B} → N.ball β j ω = B := by
    intro ω j h B hB
    have hBj : L.ball β j ω = B := by
      have : L.ball β j ω ∈ (fun k => L.ball β k ω) '' comp j ω :=
        ⟨j, Relation.ReflTransGen.refl, rfl⟩
      rw [hB] at this
      exact this
    have hm := hmerged ω j h
    rw [hB] at hm
    refine merged_singleton hd ?_ hm
    rw [← hBj]
    exact (hL ω j h.1).2.2.2.1.le
  have hNgood : N.Good T := by
    intro ω j hj
    have h := hj.1
    have hK := hKgood ω j h
    have hjK : j ∈ K j ω := Or.inl ⟨h, Relation.ReflTransGen.refl⟩
    obtain ⟨-, -, hMne, hrpos, hwpos⟩ := hL ω j h.1
    have hmemS : ∀ k ∈ K j ω, k ∈ L.S ω := fun k hk => hsub ω j h.1 (hK ▸ hk)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro i ⟨k, hk, hi⟩
      exact (hL ω k (hmemS k hk)).1 hi
    · have he : N.M j ω = ⋃ k ∈ K j ω, L.M k ω := by
        ext i
        simp only [N, mem_ofPred_eq, mem_iUnion, exists_prop]
      rw [he]
      exact (hKfin j ω).biUnion fun k hk => (hL ω k (hmemS k hk)).2.1
    · obtain ⟨i, hi⟩ := hMne
      exact ⟨i, j, hjK, hi⟩
    · have h1 : closedEBall (L.c j ω) (max (L.r j ω) 0) ⊆ closedEBall (z j ω) (R j ω) :=
        (subset_biUnion_of_mem (u := fun i => closedEBall (L.c i ω) (max (L.r i ω) 0))
          hjK).trans (hzR j ω).1
      have h2 := (rbg_closedEBall_subset_iff hd (le_max_right _ _)).1 h1
      change 0 < R j ω
      linarith only [h2, hrpos, le_max_left (L.r j ω) 0,
        PDE.vecEuclideanNorm_nonneg (z j ω - L.c j ω)]
    · change 1 ≤ ∑ᶠ k ∈ K j ω, L.w k ω
      rw [finsum_mem_eq_finite_toFinset_sum _ (hKfin j ω)]
      exact hwpos.trans (Finset.single_le_sum (f := fun k => L.w k ω)
        (fun _ _ => Nat.zero_le _) ((hKfin j ω).mem_toFinset.2 hjK))
  refine rbg_ballsListed_of_good hβ N hNgood fun ω => ?_
  refine Subset.antisymm ?_ ?_
  · rintro M ⟨j, hj, rfl⟩
    have h := hj.1
    refine ⟨L.ball β j ω, hfam ω ▸ ⟨j, h.1, rfl⟩,
      fun ho => h.2 ((hover_iff ω j h.1).1 ho), ?_⟩
    rcases joinComponent_eq_singleton_or_nontrivial (D := D) (F := F ω)
        (B := L.ball β j ω) with h1 | h1
    · exact Or.inl ⟨h1, hsingle ω j h _ ((himg ω j h.1).symm.trans h1)⟩
    · refine Or.inr ⟨h1, ?_⟩
      show IsMergedBall (joinComponent D (F ω) (L.ball β j ω)) (N.ball β j ω)
      rw [himg ω j h.1]
      exact hmerged ω j h
  · rintro M ⟨B, hB, hno, hM⟩
    have hB' := hB
    rw [← hfam ω] at hB'
    obtain ⟨j₀, hj₀, rfl⟩ := hB'
    have hno₀ : ¬ over j₀ ω := fun ho => hno ((hover_iff ω j₀ hj₀).2 ho)
    have hex : ∃ k, k ∈ comp j₀ ω := ⟨j₀, Relation.ReflTransGen.refl⟩
    set j := Nat.find hex with hjdef
    have hjc : j ∈ comp j₀ ω := Nat.find_spec hex
    have hjS : j ∈ L.S ω := hsub ω j₀ hj₀ hjc
    have hJ : joinComponent D (F ω) (L.ball β j ω) =
        joinComponent D (F ω) (L.ball β j₀ ω) := by
      refine joinComponent_eq hB ?_
      rw [himg ω j₀ hj₀]
      exact ⟨j, hjc, rfl⟩
    have hCeq : comp j ω = comp j₀ ω := by
      have h1 : (fun k => L.ball β k ω) '' comp j ω =
          (fun k => L.ball β k ω) '' comp j₀ ω := by
        rw [← himg ω j hjS, ← himg ω j₀ hj₀, hJ]
      exact ((hinj ω).image_eq_image_iff (hsub ω j hjS) (hsub ω j₀ hj₀)).1 h1
    have hgj : good j ω := by
      refine ⟨hjS, fun ho => hno ?_⟩
      rw [← hJ]
      exact (hover_iff ω j hjS).2 ho
    have hjN : j ∈ N.S ω := by
      refine ⟨hgj, fun k hk hkc => ?_⟩
      rw [hCeq] at hkc
      exact Nat.find_min hex hk hkc
    refine ⟨j, hjN, ?_⟩
    change N.ball β j ω = M
    rcases hM with ⟨h1, rfl⟩ | ⟨h1, h2⟩
    · refine hsingle ω j hgj _ ?_
      rw [← himg ω j hjS, hJ, h1]
    · have hfin := hcfin ω j hjS hgj.2
      refine merged_unique (hfin.image fun k => L.ball β k ω)
        ⟨_, j, Relation.ReflTransGen.refl, rfl⟩ ?_ (hmerged ω j hgj) ?_
      · rintro _ ⟨k, hk, rfl⟩
        exact (hL ω k (hsub ω j hjS hk)).2.2.2.1.le
      · rw [← himg ω j hjS, hJ]
        exact h2

/-- Isolation of the balls of a listed family is an event. -/
theorem rbg_measurable_isIsolated (D : ℝ) (hF : RbgBallsListed β T F) :
    Measurable fun ω => IsIsolated D (F ω) := by
  obtain ⟨L, -, hinj, hfam⟩ := hF
  have he : (fun ω => IsIsolated D (F ω)) = fun ω => ∀ j k, j ∈ L.S ω → k ∈ L.S ω → j ≠ k →
      ¬ PDE.vecEuclideanNorm (L.c j ω - L.c k ω) ≤ D * (L.r j ω + L.r k ω) := by
    funext ω
    rw [← hfam ω]
    refine propext ⟨fun h j k hj hk hne => ?_, fun h => ?_⟩
    · exact h ⟨j, hj, rfl⟩ ⟨k, hk, rfl⟩ fun he => hne (hinj ω hj hk he)
    · rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ hne
      exact h j k hj hk fun he => hne (by rw [he])
  rw [he]
  exact Measurable.forall fun j => Measurable.forall fun k => (L.hS j).imp
    ((L.hS k).imp (measurable_const.imp ((PDE.continuous_vecEuclideanNorm.measurable.comp
      ((L.hc j).sub (L.hc k))).le' (((L.hr j).add (L.hr k)).const_mul D)).not))

private theorem measurable_select {γ : Type*} [MeasurableSpace γ] {f : ℕ → Ω → γ}
    (hf : ∀ n, Measurable (f n)) {N : Ω → ℕ} (hN : Measurable N) :
    Measurable fun ω => f (N ω) ω := by
  intro E hE
  have he : (fun ω => f (N ω) ω) ⁻¹' E = ⋃ n : ℕ, N ⁻¹' {n} ∩ f n ⁻¹' E := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_eq_left']
  rw [he]
  exact MeasurableSet.iUnion fun n => (hN (measurableSet_singleton n)).inter (hf n hE)

private theorem measurable_sInf_nat {p : ℕ → Ω → Prop} (hp : ∀ n, Measurable (p n)) :
    Measurable fun ω => sInf {n | p n ω} := by
  refine measurable_to_countable' fun m => ?_
  have he : (fun ω => sInf {n | p n ω}) ⁻¹' {m} =
      {ω | (p m ω ∧ ∀ k, k < m → ¬ p k ω) ∨ (m = 0 ∧ ∀ k, ¬ p k ω)} := by
    ext ω
    change sInf {n | p n ω} = m ↔ _
    constructor
    · intro h
      rcases eq_empty_or_nonempty {n | p n ω} with hs | hs
      · rw [hs, Nat.sInf_empty] at h
        exact Or.inr ⟨h.symm, fun k hk => (eq_empty_iff_forall_notMem.1 hs k) hk⟩
      · refine Or.inl ⟨h ▸ Nat.sInf_mem hs, fun k hk hpk => ?_⟩
        rw [← h] at hk
        exact Nat.notMem_of_lt_sInf hk hpk
    · rintro (⟨h1, h2⟩ | ⟨rfl, h⟩)
      · refine le_antisymm (Nat.sInf_le h1) (le_of_not_gt fun hlt => ?_)
        exact h2 _ hlt (Nat.sInf_mem (s := {n | p n ω}) ⟨m, h1⟩)
      · have : {n | p n ω} = ∅ := eq_empty_iff_forall_notMem.2 h
        rw [this, Nat.sInf_empty]
  rw [he]
  exact measurableSet_setOfPred.2 (((hp m).and (Measurable.forall fun k =>
    measurable_const.imp (hp k).not)).or
      (measurable_const.and (Measurable.forall fun k => (hp k).not)))

/-- **The merge of a listed family is listed.** -/
theorem rbg_ballsListed_mergeOutput (hd : 0 < d) (hβ : ∀ ω, InjOn (fun i => β i ω) (T ω))
    (D : ℝ) (W : ℕ) (hF : RbgBallsListed β T F) :
    RbgBallsListed β T fun ω => mergeOutput D W (F ω) := by
  have hrounds : ∀ k, RbgBallsListed β T fun ω => mergeRoundsFn D W (F ω) k := by
    intro k
    induction k with
    | zero => exact hF
    | succ k ih => exact rbg_ballsListed_mergeRound hd hβ D W ih
  have hiso : ∀ k, Measurable fun ω => 1 ≤ k ∧ IsIsolated D (mergeRoundsFn D W (F ω) k) :=
    fun k => measurable_const.and (rbg_measurable_isIsolated D (hrounds k))
  let N : Ω → ℕ := fun ω =>
    sInf {j : ℕ | 1 ≤ j ∧ IsIsolated D (mergeRoundsFn D W (F ω) j)}
  have hN : Measurable N := measurable_sInf_nat hiso
  choose L hL hinj hfam using hrounds
  let M : RbgBalls Ω d :=
    { S := fun ω => (L (N ω)).S ω
      c := fun j ω => (L (N ω)).c j ω
      r := fun j ω => (L (N ω)).r j ω
      w := fun j ω => (L (N ω)).w j ω
      M := fun j ω => (L (N ω)).M j ω
      hS := fun j => measurable_select (f := fun k ω => j ∈ (L k).S ω)
        (fun k => (L k).hS j) hN
      hc := fun j => measurable_select (fun k => (L k).hc j) hN
      hr := fun j => measurable_select (fun k => (L k).hr j) hN
      hw := fun j => measurable_select (fun k => (L k).hw j) hN
      hM := fun j i => measurable_select (f := fun k ω => i ∈ (L k).M j ω)
        (fun k => (L k).hM j i) hN }
  refine ⟨M, fun ω j hj => hL (N ω) ω j hj, fun ω => hinj (N ω) ω, fun ω => ?_⟩
  exact hfam (N ω) ω

end IsotropicDrift.Proofs.RecordsBorelGroups

end
