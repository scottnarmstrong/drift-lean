/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Enlargement.FiniteMoves
import IsotropicDrift.Proofs.Enlargement.Trials
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Evaluation of a finite trial sequence

The finite evaluator holds a retained trial fixed. A contained trial or an
input for which no move exists gives a slot of radius zero. The evaluation
lemma identifies its positive-radius output with a retained move chain.
-/

public section

open Set PDE MeasureTheory

namespace IsotropicDrift.Construction

variable {d N : ℕ}

private def finiteMoveRelation (x : FiniteMoveInput d N) (q' : Vec d × ℝ) : Prop :=
  MoveStep (finiteTrialBalls (fun i => enlargementLabelOfCoordinates (x.1 i)) x.2.1) x.2.2 q'

private noncomputable def finiteMoveOrZero (x : FiniteMoveInput d N) : Vec d × ℝ :=
  open Classical in
  if h : ∃ q', finiteMoveRelation x q' then h.choose else 0

private theorem finiteMoveOrZero_eq {x : FiniteMoveInput d N} {q' : Vec d × ℝ}
    (h : finiteMoveRelation x q') : finiteMoveOrZero x = q' := by
  unfold finiteMoveOrZero
  rw [dite_eq_left ⟨q', h⟩]
  exact moveStep_unique (Exists.choose_spec ⟨q', h⟩) h

private theorem measurable_finiteMoveOrZero : Measurable (finiteMoveOrZero (d := d) (N := N)) := by
  intro E hE
  let R : Set (FiniteMoveInput d N × (Vec d × ℝ)) := {x | finiteMoveRelation x.1 x.2}
  have hr : MeasurableSet R := measurableSet_finite_move
  have hInj : InjOn Prod.fst R := by
    rintro ⟨x, q⟩ hx ⟨x', q'⟩ hx' he
    change x = x' at he
    subst x'
    exact Prod.ext rfl (moveStep_unique hx hx')
  let : StandardBorelSpace (FiniteMoveInput d N) := standardBorel_finiteMoveInput d N
  let : StandardBorelSpace (Vec d × ℝ) := inferInstance
  let : StandardBorelSpace (FiniteMoveInput d N × (Vec d × ℝ)) := StandardBorelSpace.prod
  let : MeasurableSpace.CountablyGenerated (FiniteMoveInput d N) := countablyGenerated_of_standardBorel
  let : MeasurableSingletonClass (FiniteMoveInput d N) := measurableSingleton_of_standardBorel
  let : MeasurableSpace.SeparatesPoints (FiniteMoveInput d N) :=
    MeasurableSpace.separatesPoints_of_measurableSingletonClass
  let : MeasurableSpace.CountablySeparated (FiniteMoveInput d N) :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  have hDom := hr.image_of_measurable_injOn measurable_fst hInj
  have hEE := (hr.inter (measurable_snd hE)).image_of_measurable_injOn measurable_fst
    (hInj.mono inter_subset_left)
  classical
  have he : finiteMoveOrZero ⁻¹' E =
      Prod.fst '' (R ∩ Prod.snd ⁻¹' E) ∪ (if (0 : Vec d × ℝ) ∈ E then (Prod.fst '' R)ᶜ else ∅) := by
    ext x
    by_cases hx : ∃ q', finiteMoveRelation x q'
    · obtain ⟨q', hq'⟩ := hx
      have hd : x ∈ Prod.fst '' R := ⟨(x, q'), hq', rfl⟩
      have hm : x ∈ Prod.fst '' (R ∩ Prod.snd ⁻¹' E) ↔ q' ∈ E := by
        constructor
        · rintro ⟨⟨_, a⟩, ⟨ha, haE⟩, he⟩
          change _ = x at he
          subst_vars
          exact (moveStep_unique ha hq') ▸ haE
        · intro h
          exact ⟨(x, q'), ⟨hq', h⟩, rfl⟩
      rw [mem_preimage, finiteMoveOrZero_eq hq', mem_union, hm]
      by_cases h : (0 : Vec d × ℝ) ∈ E
      · simp only [ite_eq_left h, mem_compl_iff, hd, not_true_eq_false, or_false]
      · simp only [ite_eq_right h, notMem_empty, or_false]
    · have hn : x ∉ Prod.fst '' R := by
        rintro ⟨⟨_, y⟩, hy, rfl⟩
        exact hx ⟨y, hy⟩
      have hn' : x ∉ Prod.fst '' (R ∩ Prod.snd ⁻¹' E) :=
        fun h => hn (image_mono inter_subset_left h)
      rw [mem_preimage, finiteMoveOrZero, dite_eq_right hx, mem_union]
      by_cases h : (0 : Vec d × ℝ) ∈ E
      · rw [ite_eq_left h]
        simp only [mem_compl_iff, hn, hn', not_false_eq_true, h, or_true]
      · rw [ite_eq_right h]
        simp only [notMem_empty, h, hn', or_false]
  rw [he]
  apply hEE.union
  split
  · exact hDom.compl
  · exact MeasurableSet.empty

private noncomputable def advanceTrial (L : Fin N → EnlargementLabelCoordinates d)
    (A : Fin N → Vec d × ℝ) (q : Vec d × ℝ) : Vec d × ℝ :=
  open Classical in
  if IsRetainedTrial (finiteTrialBalls (fun i => enlargementLabelOfCoordinates (L i)) A) q then q
  else finiteMoveOrZero (L, A, q)

private theorem measurable_advanceTrial {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → Fin N → EnlargementLabelCoordinates d} {A : Ω → Fin N → Vec d × ℝ}
    {q : Ω → Vec d × ℝ} (hL : Measurable L) (hA : Measurable A) (hq : Measurable q) :
    Measurable fun x => advanceTrial (L x) (A x) (q x) := by
  classical
  exact Measurable.ite (measurableSet_trial_retained (L := fun x i => enlargementLabelOfCoordinates (L x i))
    hA hq) hq (measurable_finiteMoveOrZero.comp (hL.prodMk (hA.prodMk hq)))

private theorem zero_ball_eq_empty (p : Vec d) : eBall p 0 = ∅ :=
  eq_empty_iff_forall_notMem.2 fun x hx => not_lt_of_ge (vecEuclideanNorm_nonneg (x - p)) hx

private theorem advanceTrial_zero (L : Fin N → EnlargementLabelCoordinates d) (A : Fin N → Vec d × ℝ) :
    advanceTrial L A 0 = 0 := by
  have hz : eBall (0 : Vec d × ℝ).1 (0 : Vec d × ℝ).2 = ∅ := zero_ball_eq_empty _
  have hout : ¬ IsRetainedTrial (finiteTrialBalls (fun i => enlargementLabelOfCoordinates (L i)) A) 0 :=
    fun h => h.1 (hz.symm ▸ empty_subset _)
  have hstep : ¬ ∃ q', finiteMoveRelation (L, A, 0) q' := by
    rintro ⟨q', hq'⟩
    exact hq'.1 (hz.symm ▸ empty_subset _)
  unfold advanceTrial finiteMoveOrZero
  rw [ite_eq_right hout, dite_eq_right hstep]

private theorem advanceTrial_eq_of_move {L : Fin N → EnlargementLabelCoordinates d}
    {A : Fin N → Vec d × ℝ} {q q' : Vec d × ℝ}
    (hs : MoveStep (finiteTrialBalls (fun i => enlargementLabelOfCoordinates (L i)) A) q q') :
    advanceTrial L A q = q' := by
  have hnot : ¬ IsRetainedTrial (finiteTrialBalls (fun i => enlargementLabelOfCoordinates (L i)) A) q := by
    intro ht
    obtain ⟨B, hB, hfail⟩ := hs.2.1
    exact hfail.not_ge (ht.2 B hB)
  unfold advanceTrial
  rw [ite_eq_right hnot]
  exact finiteMoveOrZero_eq hs

private theorem iterate_advanceTrial_eq_of_chain {L : Fin N → EnlargementLabelCoordinates d}
    {A : Fin N → Vec d × ℝ} {q₀ q : Vec d × ℝ} {k : ℕ}
    (hk : MoveChain (finiteTrialBalls (fun i => enlargementLabelOfCoordinates (L i)) A) q₀ k q) :
    (advanceTrial L A)^[k] q₀ = q := by
  induction hk with
  | zero => rfl
  | succ _ hs ih =>
    rw [Function.iterate_succ_apply', ih, advanceTrial_eq_of_move hs]

private theorem iterate_advanceTrial_eq_zero_or_reached
    (L : Fin N → EnlargementLabelCoordinates d) (A : Fin N → Vec d × ℝ)
    (q₀ : Vec d × ℝ) (j : ℕ) :
    (advanceTrial L A)^[j] q₀ = 0 ∨
      ∃ k ≤ j, MoveChain (finiteTrialBalls (fun i => enlargementLabelOfCoordinates (L i)) A)
        q₀ k ((advanceTrial L A)^[j] q₀) := by
  induction j with
  | zero => exact Or.inr ⟨0, le_rfl, MoveChain.zero⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with hz | ⟨k, hk, hchain⟩
    · rw [hz, advanceTrial_zero]
      exact Or.inl rfl
    · let q := (advanceTrial L A)^[j] q₀
      change MoveChain _ _ _ q at hchain
      by_cases hr : IsRetainedTrial (finiteTrialBalls (fun i => enlargementLabelOfCoordinates (L i)) A) q
      · change _ = 0 ∨ ∃ k ≤ j + 1, MoveChain _ q₀ k (advanceTrial L A q)
        rw [show advanceTrial L A q = q by unfold advanceTrial; rw [ite_eq_left hr]]
        exact Or.inr ⟨k, hk.trans (Nat.le_succ _), hchain⟩
      · by_cases he : ∃ q', finiteMoveRelation (L, A, q) q'
        · obtain ⟨q', hq'⟩ := he
          change _ = 0 ∨ ∃ k ≤ j + 1, MoveChain _ q₀ k (advanceTrial L A q)
          rw [advanceTrial_eq_of_move hq']
          exact Or.inr ⟨k + 1, Nat.succ_le_succ hk, MoveChain.succ hchain hq'⟩
        · left
          change advanceTrial L A q = 0
          unfold advanceTrial finiteMoveOrZero
          rw [ite_eq_right hr, dite_eq_right he]

/-- Finite evaluation of the test for one predecessor. A radius of zero
means there is no retained ball. -/
noncomputable def evaluateFiniteTrial (n : ℕ)
    (L : Fin N → EnlargementLabelCoordinates d) (A : Fin N → Vec d × ℝ)
    (p : Vec d × ℝ) : Vec d × ℝ :=
  open Classical in
  let U := finiteTrialBalls (fun i => enlargementLabelOfCoordinates (L i)) A
  let q := (advanceTrial L A)^[jAttach d] (p.1, (1 + muStage d n) * p.2)
  if eBall p.1 ((1 + muStage d n / 4) * p.2) ⊆ ballsUnion U then 0
  else if IsRetainedTrial U q then q else 0

/-- Evaluation of the finite sequence of trial tests is Borel. -/
theorem measurable_evaluateFiniteTrial {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {L : Ω → Fin N → EnlargementLabelCoordinates d} {A : Ω → Fin N → Vec d × ℝ}
    {p : Ω → Vec d × ℝ} (hL : Measurable L) (hA : Measurable A) (hp : Measurable p) :
    Measurable fun x => evaluateFiniteTrial n (L x) (A x) (p x) := by
  classical
  have hq (k : ℕ) : Measurable fun x =>
      (advanceTrial (L x) (A x))^[k] ((p x).1, (1 + muStage d n) * (p x).2) := by
    induction k with
    | zero => exact hp.fst.prodMk (measurable_const.mul hp.snd)
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact measurable_advanceTrial hL hA ih
  exact Measurable.ite (measurableSet_trial_contained
    (L := fun x i => enlargementLabelOfCoordinates (L x i)) hA
    (hp.fst.prodMk (measurable_const.mul hp.snd))) measurable_const
    (Measurable.ite (measurableSet_trial_retained
      (L := fun x i => enlargementLabelOfCoordinates (L x i)) hA (hq _)) (hq _) measurable_const)

theorem evaluateFiniteTrial_eq_iff {n : ℕ}
    {L : Fin N → EnlargementLabelCoordinates d} {A : Fin N → Vec d × ℝ}
    {B C : LBall d} (hB : 0 < B.radius)
    (hbound : ∀ k q, MoveChain (finiteTrialBalls (fun i => enlargementLabelOfCoordinates (L i)) A)
      (firstTrial n B) k q → k ≤ jAttach d) :
    (evaluateFiniteTrial n L A (B.center, B.radius) = (C.center, C.radius) ∧ 0 < C.radius ∧ C.label = B.label) ↔
      IsRebuilt n (finiteTrialBalls (fun i => enlargementLabelOfCoordinates (L i)) A) B C := by
  let U := finiteTrialBalls (fun i => enlargementLabelOfCoordinates (L i)) A
  let q := (advanceTrial L A)^[jAttach d] (firstTrial n B)
  classical
  have hstart : 0 < (firstTrial n B).2 :=
    mul_pos (by have h := muStage_nonneg d n; positivity) hB
  have hEval : evaluateFiniteTrial n L A (B.center, B.radius) =
      (if (B.dilate (1 + muStage d n / 4)).ball ⊆ ballsUnion U then 0
      else if IsRetainedTrial U q then q else 0) := by
    unfold evaluateFiniteTrial
    rfl
  constructor
  · rintro ⟨he, hp, hl⟩
    rw [hEval] at he
    by_cases hn : (B.dilate (1 + muStage d n / 4)).ball ⊆ ballsUnion U
    · rw [ite_eq_left hn] at he
      exact (hp.ne' (congrArg Prod.snd he).symm).elim
    rw [ite_eq_right hn] at he
    have hr : IsRetainedTrial U q := by
      by_contra hn'
      rw [ite_eq_right hn'] at he
      exact hp.ne' (congrArg Prod.snd he).symm
    rw [ite_eq_left hr] at he
    have hq : q = (C.center, C.radius) := he
    rcases iterate_advanceTrial_eq_zero_or_reached L A (firstTrial n B) (jAttach d) with hz | ⟨k, _, hk⟩
    · rw [show q = 0 from hz] at hq
      exact (hp.ne' (congrArg Prod.snd hq).symm).elim
    · exact ⟨hl, hn, ⟨k, hq ▸ hk⟩, hq ▸ hr⟩
  · rintro ⟨hl, hn, ⟨k, hk⟩, hr⟩
    have hq₀ := iterate_advanceTrial_eq_of_chain hk
    have hfixed : advanceTrial L A (C.center, C.radius) = (C.center, C.radius) := by
      unfold advanceTrial
      rw [ite_eq_left hr]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hbound k _ hk)
    have hq' : q = (C.center, C.radius) := by
      change (advanceTrial L A)^[jAttach d] (firstTrial n B) = _
      rw [hj, Nat.add_comm, Function.iterate_add_apply, hq₀, Function.iterate_fixed hfixed]
    refine ⟨?_, hstart.trans_le (moveChain_radius_displacement hk hstart.le).2.1, hl⟩
    rw [hEval, ite_eq_right hn, hq', ite_eq_left hr]

end IsotropicDrift.Construction

end
