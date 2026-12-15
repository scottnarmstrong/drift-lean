/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Enlargement.LocalPhase
import IsotropicDrift.Proofs.Enlargement.Bookkeeping
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Tactic.Linarith

/-!
# Locality over stages and phases
-/

public section

open Set PDE MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem dilate_top_agrees {S : ScaleParameters K α} {prev prev' : Set (LBall d)}
    {m : ℕ} {p : Vec d} {B b : ℝ}
    (hp : ∀ C : LBall d, vecEuclideanNorm (C.label.center - p) +
      (B - 1 / 20 * S.r C.label.generation) ≤ b → (C ∈ prev ↔ C ∈ prev')) :
    ∀ C : LBall d, vecEuclideanNorm (C.label.center - p) +
      (B - 1 / 20 * S.r C.label.generation) ≤ b → (C ∈ dilateTop m prev ↔ C ∈ dilateTop m prev') := by
  intro C hc
  constructor
  · rintro ⟨A, ⟨ha, hg⟩, rfl⟩
    exact ⟨A, ⟨(hp A hc).mp ha, hg⟩, rfl⟩
  · rintro ⟨A, ⟨ha, hg⟩, rfl⟩
    exact ⟨A, ⟨(hp A hc).mpr ha, hg⟩, rfl⟩

private theorem new_top_agrees {S : ScaleParameters K α} {H H' : Set (Label d)}
    {m : ℕ} {p : Vec d} {B b c : ℝ} (hB : 1 / 20 * S.r (m + 1) ≤ B)
    (hH : ∀ β : Label d, vecEuclideanNorm (β.center - p) ≤ b → (β ∈ H ↔ β ∈ H')) :
    ∀ C : LBall d, vecEuclideanNorm (C.label.center - p) +
      (B - 1 / 20 * S.r C.label.generation) ≤ b →
      (C ∈ newTop m H c ↔ C ∈ newTop m H' c) := by
  intro C hc
  constructor
  · rintro ⟨β, ⟨hβ, hg⟩, rfl⟩
    change vecEuclideanNorm (β.center - p) + (B - 1 / 20 * S.r β.generation) ≤ b at hc
    rw [hg] at hc
    exact ⟨β, ⟨(hH β (by linarith only [hB, hc])).mp hβ, hg⟩, rfl⟩
  · rintro ⟨β, ⟨hβ, hg⟩, rfl⟩
    change vecEuclideanNorm (β.center - p) + (B - 1 / 20 * S.r β.generation) ≤ b at hc
    rw [hg] at hc
    exact ⟨β, ⟨(hH β (by linarith only [hB, hc])).mpr hβ, hg⟩, rfl⟩

private noncomputable def localityBudget (S : ScaleParameters K α) (m : ℕ) (i : Fin 8) : ℝ :=
  0.7 * S.r m + ((i.val : ℝ) / 20) * S.r (m + 1)

private def PhaseAgreement (S : ScaleParameters K α) (H H' : Set (Label d)) (p : Vec d) (b : ℝ)
    (m : ℕ) (i : Fin 8) : Prop :=
  ∀ C : LBall d, vecEuclideanNorm (C.label.center - p) +
    (localityBudget S m i - 1 / 20 * S.r C.label.generation) ≤ b →
    (C ∈ wBalls m H i ↔ C ∈ wBalls m H' i)

private theorem wBalls_dilate_eq (m : ℕ) (H : Set (Label d)) (i : Fin 7) (hi : i.val < 5) :
    wBalls m H i.succ = rebuildPhase m (phaseTopGen m i) (dilateTop m (wBalls m H i.castSucc))
      (wBalls m H i.castSucc) := by
  fin_cases i <;> first | rfl | exact (False.elim (by revert hi; decide))

private theorem local_stage_step {S : ScaleParameters K α} {H H' : Set (Label d)}
    {p : Vec d} {b : ℝ} (hd : 3 ≤ d)
    (hH : ∀ β : Label d, vecEuclideanNorm (β.center - p) ≤ b → (β ∈ H ↔ β ∈ H'))
    (m : ℕ)
    (hp : ∀ (i : Fin 7), EnlargementPhaseFacts H (enlargementDilationBudget d m i.succ.val)
      m (phaseTopGen m i) (wBalls m H i.castSucc) (wBalls m H i.succ))
    (hp' : ∀ (i : Fin 7), EnlargementPhaseFacts H' (enlargementDilationBudget d m i.succ.val)
      m (phaseTopGen m i) (wBalls m H' i.castSucc) (wBalls m H' i.succ))
    (hb : ∀ (i : Fin 8), ∀ C ∈ wBalls m H i, EnlargementBallBounds H C)
    (hb' : ∀ (i : Fin 8), ∀ C ∈ wBalls m H' i, EnlargementBallBounds H' C)
    (hs : ∀ β ∈ H, enlargementWindowFactor d * β.radius ≤ 1 / 100 * S.r β.generation)
    (hs' : ∀ β ∈ H', enlargementWindowFactor d * β.radius ≤ 1 / 100 * S.r β.generation)
    (i : Fin 7) (hi : PhaseAgreement S H H' p b m i.castSucc) :
    PhaseAgreement S H H' p b m i.succ := by
  have ht : localityBudget S m i.castSucc ≤ localityBudget S m i.succ := by
    dsimp only [localityBudget, Fin.val_castSucc, Fin.val_succ]
    push_cast
    linarith only [hierarchy_radius_pos S (m + 1)]
  have ht' : 1 / 20 * S.r (m + 1) ≤ localityBudget S m i.succ := by
    dsimp only [localityBudget, Fin.val_succ]
    push_cast
    have hh := mul_nonneg (Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val) (hierarchy_radius_pos S (m + 1)).le
    linarith only [hierarchy_radius_pos S m, hh]
  have hPrev (C : LBall d) (hc : vecEuclideanNorm (C.label.center - p) +
      (localityBudget S m i.succ - 1 / 20 * S.r C.label.generation) ≤ b) :=
    hi C (by linarith only [ht, hc])
  have hL (top top' : Set (LBall d))
      (hTop : ∀ C : LBall d, vecEuclideanNorm (C.label.center - p) +
        (localityBudget S m i.succ - 1 / 20 * S.r C.label.generation) ≤ b → (C ∈ top ↔ C ∈ top'))
      (hgen : ∀ C ∈ top, C.label.generation = phaseTopGen m i)
      (hgen' : ∀ C ∈ top', C.label.generation = phaseTopGen m i)
      (he : wBalls m H i.succ = rebuildPhase m (phaseTopGen m i) top (wBalls m H i.castSucc))
      (he' : wBalls m H' i.succ = rebuildPhase m (phaseTopGen m i) top' (wBalls m H' i.castSucc)) :
      PhaseAgreement S H H' p b m i.succ := by
    have hPhase := hp i
    have hPhase' := hp' i
    have hcur := hb i.succ
    have hcur' := hb' i.succ
    rw [he] at hPhase hcur
    rw [he'] at hPhase' hcur'
    intro C hc
    rw [he, he']
    exact enlargement_local_phase hd hgen hgen' hPhase hPhase'
      (hb i.castSucc) (hb' i.castSucc) hcur hcur' hs hs' hTop hPrev C hc
  by_cases htop : i.val < 5
  · have hh : phaseTopGen m i = m := ite_eq_left htop
    refine hL (dilateTop m (wBalls m H i.castSucc)) (dilateTop m (wBalls m H' i.castSucc))
      (dilate_top_agrees (S := S) hPrev) ?_ ?_ ?_ ?_
    · rintro _ ⟨A, ⟨_, hA⟩, rfl⟩; exact hA.trans hh.symm
    · rintro _ ⟨A, ⟨_, hA⟩, rfl⟩; exact hA.trans hh.symm
    · exact wBalls_dilate_eq m H i htop
    · exact wBalls_dilate_eq m H' i htop
  · have hh : phaseTopGen m i = m + 1 := ite_eq_right htop
    have hin (c : ℝ) (he : wBalls m H i.succ = rebuildPhase m (phaseTopGen m i) (newTop m H c)
        (wBalls m H i.castSucc))
        (he' : wBalls m H' i.succ = rebuildPhase m (phaseTopGen m i) (newTop m H' c)
          (wBalls m H' i.castSucc)) : PhaseAgreement S H H' p b m i.succ := by
      refine hL _ _ (new_top_agrees (S := S) ht' hH) ?_ ?_ he he'
      · rintro _ ⟨β, ⟨_, hg⟩, rfl⟩; exact hg.trans hh.symm
      · rintro _ ⟨β, ⟨_, hg⟩, rfl⟩; exact hg.trans hh.symm
    have he : i = 5 ∨ i = 6 := by
      have hib := i.isLt
      rcases (show i.val = 5 ∨ i.val = 6 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases he with rfl | rfl
    · exact hin 1.10 rfl rfl
    · exact hin 1.50 rfl rfl

private theorem wBalls_zero_succ_eq (m : ℕ) (H : Set (Label d)) :
    wBalls (m + 1) H 0 = wBalls m H 7 := rfl

private theorem wBalls_zero_zero_eq (H : Set (Label d)) : wBalls 0 H 0 = ∅ := rfl

private theorem localityBudget_next (S : ScaleParameters K α) (m : ℕ) :
    localityBudget S m 7 ≤ localityBudget S (m + 1) 0 := by
  unfold localityBudget
  have h7 : (7 : Fin 8).val = 7 := rfl
  have h0 : (0 : Fin 8).val = 0 := rfl
  rw [h7, h0]
  push_cast
  linarith only [enlargement_radius_double S (Nat.lt_succ_self m)]

private theorem phaseAgreement_next {S : ScaleParameters K α} {H H' : Set (Label d)}
    {p : Vec d} {b : ℝ} {m : ℕ}
    (h : PhaseAgreement S H H' p b m 7) : PhaseAgreement S H H' p b (m + 1) 0 := by
  intro C hc
  rw [wBalls_zero_succ_eq, wBalls_zero_succ_eq]
  change vecEuclideanNorm (C.label.center - p) +
    (localityBudget S (m + 1) 0 - 1 / 20 * S.r C.label.generation) ≤ b at hc
  apply h C
  linarith only [hc, localityBudget_next S m]

private theorem local_stage_agreement {S : ScaleParameters K α} {H H' : Set (Label d)}
    {p : Vec d} {b : ℝ} (hd : 3 ≤ d)
    (hH : ∀ β : Label d, vecEuclideanNorm (β.center - p) ≤ b → (β ∈ H ↔ β ∈ H'))
    (hp : ∀ m (i : Fin 7), EnlargementPhaseFacts H (enlargementDilationBudget d m i.succ.val)
      m (phaseTopGen m i) (wBalls m H i.castSucc) (wBalls m H i.succ))
    (hp' : ∀ m (i : Fin 7), EnlargementPhaseFacts H' (enlargementDilationBudget d m i.succ.val)
      m (phaseTopGen m i) (wBalls m H' i.castSucc) (wBalls m H' i.succ))
    (hb : ∀ m (i : Fin 8), ∀ C ∈ wBalls m H i, EnlargementBallBounds H C)
    (hb' : ∀ m (i : Fin 8), ∀ C ∈ wBalls m H' i, EnlargementBallBounds H' C)
    (hs : ∀ β ∈ H, enlargementWindowFactor d * β.radius ≤ 1 / 100 * S.r β.generation)
    (hs' : ∀ β ∈ H', enlargementWindowFactor d * β.radius ≤ 1 / 100 * S.r β.generation) :
    ∀ m i, PhaseAgreement S H H' p b m i := by
  have hphase (m : ℕ) (h₀ : PhaseAgreement S H H' p b m 0) (i : Fin 8) :
      PhaseAgreement S H H' p b m i :=
    Fin.induction (motive := fun i => PhaseAgreement S H H' p b m i) h₀
      (local_stage_step hd hH m (hp m) (hp' m) (hb m) (hb' m) hs hs') i
  have hbase (m : ℕ) : PhaseAgreement S H H' p b m 0 := by
    induction m with
    | zero =>
      intro C _
      rw [wBalls_zero_zero_eq, wBalls_zero_zero_eq]
    | succ m ih => exact phaseAgreement_next (hphase m ih 7)
  exact fun m => hphase m (hbase m)

/-- The locality bound at sufficiently separated hierarchy scales. -/
theorem enlargement_local_threshold (hd : 3 ≤ d)
    (hSep : 100000002 * (2 * cRad d * cAttach d) ≤ K.rSep) (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S (n + 1) H →
      ∀ H' : Set (Label d), IsAdmissibleHierarchy S (n + 1) H' →
      ∀ E : Set (Vec d),
      {β ∈ H | eucInfDist β.center E ≤ ENNReal.ofReal (S.r (n + 1))} =
        {β ∈ H' | eucInfDist β.center E ≤ ENNReal.ofReal (S.r (n + 1))} →
      ∀ i : Fin 8, ballsMeeting E (wBalls n H i) = ballsMeeting E (wBalls n H' i) := by
  obtain ⟨N, hN⟩ := enlargement_stage_threshold hd hSep hα
  obtain ⟨W, hW⟩ := enlargement_window_threshold (K := K) hα
  refine ⟨max N W, fun S hS n H hH H' hH' E heq i => ?_⟩
  have hp := (hN S ((le_max_left _ _).trans hS) n H hH).1
  have hp' := (hN S ((le_max_left _ _).trans hS) n H' hH').1
  have hb := enlargement_wBalls_bounds hd hH.1 hp
  have hb' := enlargement_wBalls_bounds hd hH'.1 hp'
  have hw := hW S ((le_max_right _ _).trans hS) (n + 1)
  have hLabel (p : Vec d) (hpE : p ∈ E) (β : Label d)
      (hβ : vecEuclideanNorm (β.center - p) ≤ S.r (n + 1)) :
      β ∈ H ↔ β ∈ H' := by
    have hb : eucInfDist β.center E ≤ ENNReal.ofReal (S.r (n + 1)) := by
      unfold eucInfDist
      exact iInf_le_of_le p (iInf_le_of_le hpE (ENNReal.ofReal_le_ofReal hβ))
    constructor
    · intro h
      have hm : β ∈ {β ∈ H | eucInfDist β.center E ≤ ENNReal.ofReal (S.r (n + 1))} := ⟨h, hb⟩
      rw [heq] at hm
      exact hm.1
    · intro h
      have hm : β ∈ {β ∈ H' | eucInfDist β.center E ≤ ENNReal.ofReal (S.r (n + 1))} := ⟨h, hb⟩
      rw [← heq] at hm
      exact hm.1
  have hBudget (p : Vec d) (C : LBall d) (hβgen : C.label.generation ≤ n + 1)
      (hc : vecEuclideanNorm (C.label.center - p) ≤ 1 / 100 * S.r C.label.generation) :
      vecEuclideanNorm (C.label.center - p) +
        (0.7 * S.r n + ((i.val : ℝ) / 20) * S.r (n + 1) - 1 / 20 * S.r C.label.generation) ≤
      S.r (n + 1) := by
    have hmul := mul_le_mul_of_nonneg_right
      (show (i.val : ℝ) / 20 ≤ 0.35 by
        have hi : (i.val : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        linarith only [hi]) (hierarchy_radius_pos S (n + 1)).le
    have hgen := hierarchy_radius_mono S hβgen
    linarith only [hc, hmul, hgen, enlargement_radius_double S (Nat.lt_succ_self n),
      hierarchy_radius_pos S C.label.generation, hierarchy_radius_pos S (n + 1)]
  ext C
  have himp (p : Vec d) (hpE : p ∈ E) (hout : p ∈ C.ball) (hside : C ∈ wBalls n H i ∨ C ∈ wBalls n H' i) :
      C ∈ wBalls n H i ↔ C ∈ wBalls n H' i := by
    have hbudget := hside.elim
      (fun h => hBudget p C (hH.1.1 _ (hb n i C h).label_mem).2.2
        (by rw [vecEuclideanNorm_sub_comm]; exact
          (enlargement_ball_subset_label_window (hb n i C h) hout).le.trans (hw H hH _ (hb n i C h).label_mem)))
      (fun h => hBudget p C (hH'.1.1 _ (hb' n i C h).label_mem).2.2
        (by rw [vecEuclideanNorm_sub_comm]; exact
          (enlargement_ball_subset_label_window (hb' n i C h) hout).le.trans (hw H' hH' _ (hb' n i C h).label_mem)))
    exact local_stage_agreement hd (hLabel p hpE) hp hp' hb hb' (hw H hH) (hw H' hH') n i C hbudget
  constructor
  · rintro ⟨hc, p, hpC, hpE⟩
    exact ⟨(himp p hpE hpC (Or.inl hc)).mp hc, p, hpC, hpE⟩
  · rintro ⟨hc, p, hpC, hpE⟩
    exact ⟨(himp p hpE hpC (Or.inr hc)).mpr hc, p, hpC, hpE⟩

/-- **`p.enlargement`(d)**, locality (Section 7): the members meeting `E` depend only on the
labels with centers within distance `r_{n+1}` of `E`. -/
theorem enlargement_local (hd : 3 ≤ d) :
    ForEnlargement d fun _ _ S n H => ∀ H' : Set (Label d),
      IsAdmissibleHierarchy S (n + 1) H' → ∀ E : Set (PDE.Vec d),
      {β ∈ H | eucInfDist β.center E ≤ ENNReal.ofReal (S.r (n + 1))} =
        {β ∈ H' | eucInfDist β.center E ≤ ENNReal.ofReal (S.r (n + 1))} →
      ∀ i : Fin 8, ballsMeeting E (wBalls n H i) = ballsMeeting E (wBalls n H' i) := by
  apply forHierarchyScales_of_threshold (100000002 * (2 * cRad d * cAttach d))
  exact fun K hSep α hα _ => enlargement_local_threshold hd hSep hα

end IsotropicDrift.Construction

end
