/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Enlargement.FinitePhaseEvaluation
import IsotropicDrift.Proofs.Enlargement.Trials

/-!
# Finite evaluation over all enlargement stages
-/

public section

open Set PDE MeasureTheory

namespace IsotropicDrift.Construction

variable {d N : ℕ}

private noncomputable def finiteDilateTop (n : ℕ) (L : Fin N → EnlargementLabelCoordinates d)
    (A : Fin N → Vec d × ℝ) : Fin N → Vec d × ℝ :=
  fun i => if (L i).2.2 = n then ((A i).1, (1 + muStage d n) * (A i).2) else 0

private noncomputable def finiteNewTop (n : ℕ) (L : Fin N → EnlargementLabelCoordinates d)
    (c : ℝ) : Fin N → Vec d × ℝ :=
  fun i => if (L i).2.2 = n + 1 then ((L i).1, c * (L i).2.1) else 0

private noncomputable def finitePhases (n : ℕ) (L : Fin N → EnlargementLabelCoordinates d)
    (A : Fin N → Vec d × ℝ) : Fin 8 → Fin N → Vec d × ℝ :=
  let W₁ := finiteRebuildSteps n n L (finiteDilateTop n L A) A n
  let W₂ := finiteRebuildSteps n n L (finiteDilateTop n L W₁) W₁ n
  let W₃ := finiteRebuildSteps n n L (finiteDilateTop n L W₂) W₂ n
  let W₄ := finiteRebuildSteps n n L (finiteDilateTop n L W₃) W₃ n
  let W₅ := finiteRebuildSteps n n L (finiteDilateTop n L W₄) W₄ n
  let W₆ := finiteRebuildSteps n (n + 1) L (finiteNewTop n L 1.10) W₅ (n + 1)
  let W₇ := finiteRebuildSteps n (n + 1) L (finiteNewTop n L 1.50) W₆ (n + 1)
  ![A, W₁, W₂, W₃, W₄, W₅, W₆, W₇]

private noncomputable def finiteRemoved (L : Fin N → EnlargementLabelCoordinates d) :
    ℕ → Fin N → Vec d × ℝ
  | 0 => 0
  | n + 1 => finitePhases n L (finiteRemoved L n) 7

/-- The finite array of retained trial coordinates for one stage and phase. -/
noncomputable def finiteWBallArray (n : ℕ) (L : Fin N → EnlargementLabelCoordinates d)
    (i : Fin 8) : Fin N → Vec d × ℝ :=
  finitePhases n L (finiteRemoved L n) i

private theorem measurable_finiteDilateTop {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → Fin N → EnlargementLabelCoordinates d} {A : Ω → Fin N → Vec d × ℝ}
    (n : ℕ) (hL : Measurable L) (hA : Measurable A) :
    Measurable fun x => finiteDilateTop n (L x) (A x) := by
  apply measurable_pi_iff.mpr
  intro i
  have hi := (measurable_pi_apply i).comp hL
  have ha := (measurable_pi_apply i).comp hA
  exact Measurable.ite (measurableSet_eq_fun hi.snd.snd measurable_const)
    (ha.fst.prodMk (measurable_const.mul ha.snd)) measurable_const

private theorem measurable_finiteNewTop {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → Fin N → EnlargementLabelCoordinates d} (n : ℕ) (c : ℝ) (hL : Measurable L) :
    Measurable fun x => finiteNewTop n (L x) c := by
  apply measurable_pi_iff.mpr
  intro i
  have hi := (measurable_pi_apply i).comp hL
  exact Measurable.ite (measurableSet_eq_fun hi.snd.snd measurable_const)
    (hi.fst.prodMk (measurable_const.mul hi.snd.fst)) measurable_const

private theorem measurable_finitePhases {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → Fin N → EnlargementLabelCoordinates d} {A : Ω → Fin N → Vec d × ℝ}
    (n : ℕ) (hL : Measurable L) (hA : Measurable A) (i : Fin 8) :
    Measurable fun x => finitePhases n (L x) (A x) i := by
  have hs {P : Ω → Fin N → Vec d × ℝ} (hp : Measurable P) :=
    measurable_finiteRebuildSteps n n hL (measurable_finiteDilateTop n hL hp) hp n
  have hn (c : ℝ) {P : Ω → Fin N → Vec d × ℝ} (hp : Measurable P) :=
    measurable_finiteRebuildSteps n (n + 1) hL (measurable_finiteNewTop n c hL) hp (n + 1)
  have h₁ := hs hA
  have h₂ := hs h₁
  have h₃ := hs h₂
  have h₄ := hs h₃
  have h₅ := hs h₄
  have h₆ := hn 1.10 h₅
  have h₇ := hn 1.50 h₆
  fin_cases i
  · exact hA
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇

theorem measurable_finiteWBallArray {Ω : Type*} [MeasurableSpace Ω]
    {L : Ω → Fin N → EnlargementLabelCoordinates d}
    (hL : Measurable L) (n : ℕ) (i : Fin 8) :
    Measurable fun x => finiteWBallArray n (L x) i := by
  have hr (m : ℕ) : Measurable fun x => finiteRemoved (L x) m := by
    induction m with
    | zero => exact measurable_const
    | succ m ih => exact measurable_finitePhases m hL ih 7
  exact measurable_finitePhases n hL (hr n) i

private theorem liveTrialBalls_dilateTop (n : ℕ)
    (L : Fin N → EnlargementLabelCoordinates d) (A : Fin N → Vec d × ℝ) :
    liveTrialBalls L (finiteDilateTop n L A) = dilateTop n (liveTrialBalls L A) := by
  have hf : 0 < 1 + muStage d n := by have h := muStage_nonneg d n; positivity
  ext B
  constructor
  · rintro ⟨⟨i, rfl⟩, hp⟩
    have hi : (L i).2.2 = n := by
      by_contra hn
      change 0 < (finiteDilateTop n L A i).2 at hp
      rw [finiteDilateTop, ite_eq_right hn] at hp
      exact (lt_irrefl (0 : ℝ)) hp
    have hAi : 0 < (A i).2 := by
      change 0 < (finiteDilateTop n L A i).2 at hp
      rw [finiteDilateTop, ite_eq_left hi] at hp
      exact pos_of_mul_pos_right hp hf.le
    let C : LBall d := ⟨enlargementLabelOfCoordinates (L i), (A i).1, (A i).2⟩
    refine ⟨C, ⟨⟨mem_range_self i, hAi⟩, hi⟩, ?_⟩
    change C.dilate (1 + muStage d n) =
      ⟨enlargementLabelOfCoordinates (L i), (finiteDilateTop n L A i).1, (finiteDilateTop n L A i).2⟩
    rw [finiteDilateTop, ite_eq_left hi]
    rfl
  · rintro ⟨C, ⟨⟨⟨i, rfl⟩, hp⟩, hg⟩, rfl⟩
    have hi : (L i).2.2 = n := hg
    constructor
    · refine ⟨i, ?_⟩
      change (⟨enlargementLabelOfCoordinates (L i), (finiteDilateTop n L A i).1,
        (finiteDilateTop n L A i).2⟩ : LBall d) =
        (⟨enlargementLabelOfCoordinates (L i), (A i).1, (A i).2⟩ : LBall d).dilate (1 + muStage d n)
      rw [finiteDilateTop, ite_eq_left hi]
      rfl
    · exact mul_pos hf hp

private theorem liveTrialBalls_newTop (n : ℕ) {c : ℝ}
    (L : Fin N → EnlargementLabelCoordinates d) (hc : 0 < c)
    (hL : ∀ i, 0 < (L i).2.1) :
    liveTrialBalls L (finiteNewTop n L c) =
      newTop n (range fun i => enlargementLabelOfCoordinates (L i)) c := by
  ext B
  constructor
  · rintro ⟨⟨i, rfl⟩, hp⟩
    have hi : (L i).2.2 = n + 1 := by
      by_contra hn
      change 0 < (finiteNewTop n L c i).2 at hp
      rw [finiteNewTop, ite_eq_right hn] at hp
      exact (lt_irrefl (0 : ℝ)) hp
    refine ⟨enlargementLabelOfCoordinates (L i), ⟨mem_range_self i, hi⟩, ?_⟩
    change (⟨enlargementLabelOfCoordinates (L i), (L i).1, c * (L i).2.1⟩ : LBall d) =
      ⟨enlargementLabelOfCoordinates (L i), (finiteNewTop n L c i).1, (finiteNewTop n L c i).2⟩
    rw [finiteNewTop, ite_eq_left hi]
  · rintro ⟨β, ⟨⟨i, rfl⟩, hg⟩, rfl⟩
    have hi : (L i).2.2 = n + 1 := hg
    constructor
    · refine ⟨i, ?_⟩
      change (⟨enlargementLabelOfCoordinates (L i), (finiteNewTop n L c i).1,
        (finiteNewTop n L c i).2⟩ : LBall d) =
        ⟨enlargementLabelOfCoordinates (L i), (L i).1, c * (L i).2.1⟩
      rw [finiteNewTop, ite_eq_left hi]
    · exact mul_pos hc (hL i)

private theorem finitePhases_correct (n : ℕ) (L : Fin N → EnlargementLabelCoordinates d)
    {H : Set (Label d)} (hH : range (fun i => enlargementLabelOfCoordinates (L i)) = H)
    (hL : ∀ i, 0 < (L i).2.1) {A : Fin N → Vec d × ℝ}
    (h₀ : liveTrialBalls L A = wBalls n H 0)
    (hs : ∀ i : Fin 7, EnlargementPhaseFacts H (enlargementDilationBudget d n i.succ.val)
      n (phaseTopGen n i) (wBalls n H i.castSucc) (wBalls n H i.succ)) :
    ∀ i, liveTrialBalls L (finitePhases n L A i) = wBalls n H i := by
  have hDil {W : Set (LBall d)} {P : Fin N → Vec d × ℝ} {F : ℝ}
      (hP : liveTrialBalls L P = W) (hS : EnlargementPhaseFacts H F n n W
        (rebuildPhase n n (dilateTop n W) W)) :
      liveTrialBalls L (finiteRebuildSteps n n L (finiteDilateTop n L P) P n) =
        rebuildPhase n n (dilateTop n W) W := by
    apply liveTrialBalls_finiteRebuild ((liveTrialBalls_dilateTop n L P).trans (congrArg _ hP)) hP
      (fun C hC => ?_) hS
    obtain ⟨B, ⟨_, hB⟩, rfl⟩ := hC
    exact hB
  have hNew {W : Set (LBall d)} {P : Fin N → Vec d × ℝ} {c F : ℝ}
      (hc : 0 < c) (hP : liveTrialBalls L P = W) (hS : EnlargementPhaseFacts H F n (n + 1) W
        (rebuildPhase n (n + 1) (newTop n H c) W)) :
      liveTrialBalls L (finiteRebuildSteps n (n + 1) L (finiteNewTop n L c) P (n + 1)) =
        rebuildPhase n (n + 1) (newTop n H c) W := by
    apply liveTrialBalls_finiteRebuild
      ((liveTrialBalls_newTop n L hc hL).trans (congrArg (fun W => newTop n W c) hH)) hP
      (fun C hC => ?_) hS
    obtain ⟨β, ⟨_, hβ⟩, rfl⟩ := hC
    exact hβ
  have h₁ := hDil h₀ (hs 0)
  have h₂ := hDil h₁ (hs 1)
  have h₃ := hDil h₂ (hs 2)
  have h₄ := hDil h₃ (hs 3)
  have h₅ := hDil h₄ (hs 4)
  have h₆ := hNew (by norm_num : (0 : ℝ) < 1.10) h₅ (hs 5)
  have h₇ := hNew (by norm_num : (0 : ℝ) < 1.50) h₆ (hs 6)
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇

/-- The finite evaluator gives the actual phase on a finite hierarchy. -/
theorem liveTrialBalls_finiteWBallArray (L : Fin N → EnlargementLabelCoordinates d)
    {H : Set (Label d)} (hH : range (fun i => enlargementLabelOfCoordinates (L i)) = H)
    (hL : ∀ i, 0 < (L i).2.1)
    (hs : ∀ m (i : Fin 7), EnlargementPhaseFacts H (enlargementDilationBudget d m i.succ.val)
      m (phaseTopGen m i) (wBalls m H i.castSucc) (wBalls m H i.succ))
    (n : ℕ) (i : Fin 8) :
    liveTrialBalls L (finiteWBallArray n L i) = wBalls n H i := by
  have hr (m : ℕ) : liveTrialBalls L (finiteRemoved L m) = wBalls m H 0 := by
    induction m with
    | zero =>
      apply eq_empty_iff_forall_notMem.2
      rintro _ ⟨⟨i, rfl⟩, hi⟩
      exact (lt_irrefl (0 : ℝ)) hi
    | succ m ih => exact finitePhases_correct m L hH hL ih (hs m) 7
  exact finitePhases_correct n L hH hL (hr n) (hs n) i

end IsotropicDrift.Construction

end
