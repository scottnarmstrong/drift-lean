/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Enlargement.FiniteTrialEvaluation
public import IsotropicDrift.Proofs.Enlargement.ScaleBounds
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Proofs.Enlargement.Contacts

/-!
# Borel evaluation of descending rebuilds on finite arrays

Each array slot has a fixed label. Radius zero represents an omitted slot.
The active arrays represent the same descending-generation construction as
`rebuildPhase`.
-/

public section

open Set PDE MeasureTheory

namespace IsotropicDrift.Construction

variable {d N : ℕ}

/-- The active labelled balls of an array of finite trial coordinates. -/
@[expose] def liveTrialBalls (L : Fin N → EnlargementLabelCoordinates d)
    (A : Fin N → Vec d × ℝ) : Set (LBall d) :=
  {B ∈ finiteTrialBalls (fun i => enlargementLabelOfCoordinates (L i)) A | 0 < B.radius}

private theorem ball_eq_empty_of_nonpos {B : LBall d} (h : B.radius ≤ 0) : B.ball = ∅ :=
  eq_empty_iff_forall_notMem.2 fun x hx =>
    (not_lt_of_ge ((vecEuclideanNorm_nonneg (x - B.center)).trans' h)) hx

private theorem union_without_emptyBalls (U : Set (LBall d)) :
    ballsUnion {B ∈ U | 0 < B.radius} = ballsUnion U := by
  ext x
  constructor
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂_of_mem hB.1 hxB
  · intro hx
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
    have h : 0 < B.radius := (vecEuclideanNorm_nonneg (x - B.center)).trans_lt hxB
    exact mem_iUnion₂_of_mem (show B ∈ {B ∈ U | 0 < B.radius} from ⟨hB, h⟩) hxB

private theorem contacts_without_emptyBalls (U : Set (LBall d)) (q : Vec d × ℝ) :
    contactBalls {B ∈ U | 0 < B.radius} q = contactBalls U q := by
  ext B
  unfold contactBalls
  rw [union_without_emptyBalls]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro h
    refine ⟨⟨h.1, ?_⟩, h.2⟩
    by_contra! hn
    have he := ball_eq_empty_of_nonpos hn
    obtain ⟨z, hz, _⟩ := h.2
    rw [he, frontier_empty] at hz
    exact notMem_empty z hz.1

private theorem move_without_emptyBalls {U : Set (LBall d)} {q q' : Vec d × ℝ} :
    MoveStep {B ∈ U | 0 < B.radius} q q' ↔ MoveStep U q q' := by
  unfold MoveStep nearBalls
  rw [union_without_emptyBalls, contacts_without_emptyBalls]

private theorem chain_without_emptyBalls {U : Set (LBall d)} {p q : Vec d × ℝ} {k : ℕ} :
    MoveChain {B ∈ U | 0 < B.radius} p k q ↔ MoveChain U p k q := by
  constructor
  · intro h
    induction h with
    | zero => exact MoveChain.zero
    | succ _ hs ih => exact MoveChain.succ ih (move_without_emptyBalls.mp hs)
  · intro h
    induction h with
    | zero => exact MoveChain.zero
    | succ _ hs ih => exact MoveChain.succ ih (move_without_emptyBalls.mpr hs)

private theorem rebuilt_without_emptyBalls {U : Set (LBall d)} {n : ℕ} {B C : LBall d} :
    IsRebuilt n {A ∈ U | 0 < A.radius} B C ↔ IsRebuilt n U B C := by
  unfold IsRebuilt IsRetainedTrial nearBalls
  simp only [union_without_emptyBalls, contacts_without_emptyBalls, chain_without_emptyBalls]

/-- Array evaluation of the first `k` layers of a finite rebuilding phase. -/
@[expose] noncomputable def finiteRebuildSteps (n M : ℕ) (L : Fin N → EnlargementLabelCoordinates d)
    (top prev : Fin N → Vec d × ℝ) : ℕ → Fin N → Vec d × ℝ
  | 0 => top
  | k + 1 => fun i =>
      open Classical in
      if (L i).2.2 = M - (k + 1) then
        if 0 < (prev i).2 then evaluateFiniteTrial n L (finiteRebuildSteps n M L top prev k) (prev i) else 0
      else finiteRebuildSteps n M L top prev k i

theorem measurable_finiteRebuildSteps {Ω : Type*} [MeasurableSpace Ω] (n M : ℕ)
    {L : Ω → Fin N → EnlargementLabelCoordinates d} {top prev : Ω → Fin N → Vec d × ℝ}
    (hL : Measurable L) (htop : Measurable top) (hprev : Measurable prev) (k : ℕ) :
    Measurable fun x => finiteRebuildSteps n M (L x) (top x) (prev x) k := by
  induction k with
  | zero => exact htop
  | succ k ih =>
    classical
    apply measurable_pi_iff.mpr
    intro i
    have hLi := (measurable_pi_apply i).comp hL
    have hpi := (measurable_pi_apply i).comp hprev
    exact Measurable.ite (measurableSet_eq_fun hLi.snd.snd measurable_const)
      (Measurable.ite (measurableSet_lt measurable_const hpi.snd)
        (measurable_evaluateFiniteTrial n hL ih hpi) measurable_const)
      ((measurable_pi_apply i).comp ih)

private theorem mem_liveTrialBalls_iff {L : Fin N → EnlargementLabelCoordinates d}
    {A : Fin N → Vec d × ℝ} {B : LBall d} :
    B ∈ liveTrialBalls L A ↔ ∃ i, 0 < (A i).2 ∧
      (⟨enlargementLabelOfCoordinates (L i), (A i).1, (A i).2⟩ : LBall d) = B := by
  constructor
  · rintro ⟨⟨i, rfl⟩, hi⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨mem_range_self i, hi⟩

private theorem finiteRebuild_at_layer {H : Set (Label d)} {n M : ℕ} {F : ℝ}
    {top prev : Set (LBall d)} {L : Fin N → EnlargementLabelCoordinates d}
    {T P : Fin N → Vec d × ℝ}
    (hT : liveTrialBalls L T = top) (hP : liveTrialBalls L P = prev)
    (htop : ∀ C ∈ top, C.label.generation = M)
    (hs : EnlargementPhaseFacts H F n M prev (rebuildPhase n M top prev)) :
    ∀ k ≤ M, liveTrialBalls L (finiteRebuildSteps n M L T P k) =
      {C ∈ rebuildPhase n M top prev | M - k ≤ C.label.generation} := by
  classical
  let W := rebuildPhase n M top prev
  intro k
  induction k with
  | zero =>
    intro hzero
    change liveTrialBalls L T = _
    rw [hT]
    ext C
    constructor
    · intro hc
      refine ⟨?_, (htop C hc).ge⟩
      rw [rebuildPhase_eq _ _ _ _ htop]
      exact Or.inl hc
    · rintro ⟨hc, hg⟩
      rw [rebuildPhase_eq _ _ _ _ htop] at hc
      rcases hc with hc | ⟨B, _, hgen, hb⟩
      · exact hc
      · rw [hb.1] at hg
        omega
  | succ k ih =>
    intro hk
    let j := M - (k + 1)
    let A := finiteRebuildSteps n M L T P k
    let A' := finiteRebuildSteps n M L T P (k + 1)
    have hk' : k ≤ M := by omega
    have hj : j < M := by dsimp [j]; omega
    have hA : liveTrialBalls L A = {C ∈ W | j < C.label.generation} := by
      rw [ih hk']
      ext C
      change (C ∈ W ∧ M - k ≤ C.label.generation) ↔ (C ∈ W ∧ j < C.label.generation)
      apply and_congr_right
      intro _
      dsimp [j]
      omega
    have hdef (i : Fin N) : A' i =
        if (L i).2.2 = j then if 0 < (P i).2 then evaluateFiniteTrial n L A (P i) else 0
        else A i := rfl
    have hRebuilt (i : Fin N) (he : (L i).2.2 = j) (hp : 0 < (P i).2) (C : LBall d) :
        let B : LBall d := ⟨enlargementLabelOfCoordinates (L i), (P i).1, (P i).2⟩
        (evaluateFiniteTrial n L A (P i) = (C.center, C.radius) ∧ 0 < C.radius ∧ C.label = B.label) ↔
          IsRebuilt n {D ∈ W | j < D.label.generation} B C := by
      let B : LBall d := ⟨enlargementLabelOfCoordinates (L i), (P i).1, (P i).2⟩
      have hB : B ∈ prev := hP ▸ mem_liveTrialBalls_iff.mpr ⟨i, hp, rfl⟩
      have hBj : B.label.generation = j := he
      change (evaluateFiniteTrial n L A (P i) = (C.center, C.radius) ∧ 0 < C.radius ∧ C.label = B.label) ↔
        IsRebuilt n {D ∈ W | j < D.label.generation} B C
      rw [← hA, liveTrialBalls, rebuilt_without_emptyBalls]
      apply evaluateFiniteTrial_eq_iff (B := B) hp
      intro l q hq
      have hc := chain_without_emptyBalls.mpr hq
      change MoveChain (liveTrialBalls L A) _ _ _ at hc
      rw [hA, ← hBj] at hc
      exact (hs.progress B hB (hBj.symm ▸ hj) l q hc).1.1
    ext C
    constructor
    · intro hc
      obtain ⟨i, hp, rfl⟩ := mem_liveTrialBalls_iff.mp hc
      let C : LBall d := ⟨enlargementLabelOfCoordinates (L i), (A' i).1, (A' i).2⟩
      change C ∈ {D ∈ W | j ≤ D.label.generation}
      change 0 < (A' i).2 at hp
      by_cases he : (L i).2.2 = j
      · have hp' : 0 < (P i).2 := by
          by_contra! hn
          rw [hdef, ite_eq_left he, ite_eq_right (not_lt_of_ge hn)] at hp
          exact (lt_irrefl (0 : ℝ)) hp
        have hi : A' i = evaluateFiniteTrial n L A (P i) := by rw [hdef, ite_eq_left he, ite_eq_left hp']
        let B : LBall d := ⟨enlargementLabelOfCoordinates (L i), (P i).1, (P i).2⟩
        have hB : B ∈ prev := hP ▸ mem_liveTrialBalls_iff.mpr ⟨i, hp', rfl⟩
        have hreb := (hRebuilt i he hp' C).mp ⟨(hi.symm.trans (Prod.eta _)), hp, rfl⟩
        have hBgen : B.label.generation = j := he
        refine ⟨?_, he.ge⟩
        change C ∈ rebuildPhase n M top prev
        rw [rebuildPhase_eq _ _ _ _ htop]
        refine Or.inr ⟨B, hB, hBgen.symm ▸ hj, ?_⟩
        rwa [hBgen]
      · have hi : A' i = A i := by rw [hdef, ite_eq_right he]
        have hOld : C ∈ liveTrialBalls L A := mem_liveTrialBalls_iff.mpr
          ⟨i, hi ▸ hp, by dsimp only [C]; rw [hi]⟩
        have hm := hA ▸ hOld
        exact ⟨hm.1, hm.2.le⟩
    · rintro ⟨hc, hg⟩
      rcases hg.eq_or_lt with he | he
      · have hCgen : C.label.generation = j := he.symm
        rw [rebuildPhase_eq _ _ _ _ htop] at hc
        rcases hc with ht | ⟨B, hB, hgen, hr⟩
        · rw [htop C ht] at hCgen
          exact ((Nat.ne_of_lt hj) hCgen.symm).elim
        rw [← hP] at hB
        obtain ⟨i, hpi, rfl⟩ := mem_liveTrialBalls_iff.mp hB
        have hLabel : C.label = enlargementLabelOfCoordinates (L i) := hr.1
        have he' : (L i).2.2 = j := by rw [hLabel] at hCgen; exact hCgen
        change IsRebuilt n {D ∈ W | (L i).2.2 < D.label.generation}
          (⟨enlargementLabelOfCoordinates (L i), (P i).1, (P i).2⟩ : LBall d) C at hr
        rw [he'] at hr
        have hreb := (hRebuilt i he' hpi C).mpr hr
        have hqi : A' i = (C.center, C.radius) := by
          rw [hdef, ite_eq_left he', ite_eq_left hpi, hreb.1]
        refine mem_liveTrialBalls_iff.mpr ⟨i, ?_, ?_⟩
        · change 0 < (A' i).2
          rw [hqi]
          exact hreb.2.1
        · change (⟨enlargementLabelOfCoordinates (L i), (A' i).1, (A' i).2⟩ : LBall d) = C
          rw [hqi, ← hLabel]
      · have hC' : C ∈ liveTrialBalls L A := hA.symm ▸ ⟨hc, he⟩
        obtain ⟨i, hpi, rfl⟩ := mem_liveTrialBalls_iff.mp hC'
        have hne : (L i).2.2 ≠ j := he.ne'
        have hqi : A' i = A i := by rw [hdef, ite_eq_right hne]
        refine mem_liveTrialBalls_iff.mpr ⟨i, ?_, ?_⟩
        · change 0 < (A' i).2
          rwa [hqi]
        · change (⟨enlargementLabelOfCoordinates (L i), (A' i).1, (A' i).2⟩ : LBall d) =
            ⟨enlargementLabelOfCoordinates (L i), (A i).1, (A i).2⟩
          rw [hqi]

/-- The finite rebuild represents the entire phase. -/
theorem liveTrialBalls_finiteRebuild {H : Set (Label d)} {n M : ℕ} {F : ℝ}
    {top prev : Set (LBall d)} {L : Fin N → EnlargementLabelCoordinates d}
    {T P : Fin N → Vec d × ℝ}
    (hT : liveTrialBalls L T = top) (hP : liveTrialBalls L P = prev)
    (htop : ∀ C ∈ top, C.label.generation = M)
    (hs : EnlargementPhaseFacts H F n M prev (rebuildPhase n M top prev)) :
    liveTrialBalls L (finiteRebuildSteps n M L T P M) = rebuildPhase n M top prev := by
  rw [finiteRebuild_at_layer hT hP htop hs M le_rfl, Nat.sub_self]
  exact Set.sep_eq_self_iff_mem_true.2 fun C _ => Nat.zero_le _

end IsotropicDrift.Construction

end
