/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.FixedObstacle.Steps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Locality of the retained family on a stage window
-/

public section

open Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem eucInfDist_le_of_mem {x y : PDE.Vec d} {E : Set (PDE.Vec d)} (hy : y ∈ E) :
    eucInfDist x E ≤ ENNReal.ofReal (PDE.vecEuclideanNorm (x - y)) :=
  (iInf_le _ y).trans (iInf_le _ hy)

private theorem eucInfDist_le_add (x y : PDE.Vec d) (E : Set (PDE.Vec d)) :
    eucInfDist x E ≤ ENNReal.ofReal (PDE.vecEuclideanNorm (x - y)) + eucInfDist y E := by
  unfold eucInfDist
  rw [ENNReal.add_iInf₂]
  refine le_iInf fun z => le_iInf fun hz => (eucInfDist_le_of_mem hz).trans ?_
  exact (ENNReal.ofReal_le_ofReal (norm_sub_le_path x y z)).trans ENNReal.ofReal_add_le

section Windows

variable {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
variable {n : ℕ} {H : Set (Label d)} {A t : ℝ} {L : Set (LBall d)}
variable (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L)
variable (hA : A ≤ 2 * cAttach d) (hγ : gammaStar S ≤ (100 * (2 * cAttach d))⁻¹)

include hH hL hA hγ

private theorem radius_window {c : LBall d} (hc : c ∈ L) :
    cRad d * c.radius ≤ S.r c.label.generation / 100 := by
  have hγ' : (2 * cAttach d) * gammaStar S ≤ (100 : ℝ)⁻¹ := by
    have hp : 0 < 2 * cAttach d := mul_pos (by norm_num) (zero_lt_one.trans_le (one_le_cAttach d))
    calc
      _ ≤ (2 * cAttach d) * (100 * (2 * cAttach d))⁻¹ :=
        mul_le_mul_of_nonneg_left hγ hp.le
      _ = _ := by
        have hC : cAttach d ≠ 0 := (zero_lt_one.trans_le (one_le_cAttach d)).ne'
        field_simp [hC]
  calc
    _ ≤ cRad d * ((2 * cAttach d) * c.label.radius) :=
      mul_le_mul_of_nonneg_left
        ((hL.2 c hc).2.2.1.trans (mul_le_mul_of_nonneg_right hA
          (hH.1.1 _ (hL.2 c hc).1).1.le)) (cRad_pos d).le
    _ = (2 * cAttach d) * (cRad d * c.label.radius) := by ring
    _ ≤ (2 * cAttach d) * (gammaStar S * S.r c.label.generation) :=
      mul_le_mul_of_nonneg_left (label_radius_le_stage_mul S hH (hL.2 c hc).1)
        (by linarith only [one_le_cAttach d])
    _ = ((2 * cAttach d) * gammaStar S) * S.r c.label.generation := (mul_assoc ..).symm
    _ ≤ _ := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hγ' (stage_radius_pos S _).le

private theorem decision_window {c : LBall d} (hc : c ∈ L) :
    2 * 12 ^ d * c.radius ≤ S.r c.label.generation / 100 := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (list_radius_pos hH hL hc).le)
    (radius_window hH hL hA hγ hc)
  unfold cRad
  linarith

private theorem retained_window (hd : 3 ≤ d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    {c : LBall d} (hc : c ∈ L) {Q : Retained d}
    (ho : IsInsertionOutcome t (higherRetained t L c.label.generation) c Q)
    {x : PDE.Vec d} (hx : x ∈ Q.ball.ball) :
    PDE.vecEuclideanNorm (x - c.center) < S.r c.label.generation / 100 := by
  have hcpos := list_radius_pos hH hL hc
  obtain ⟨_, hr, hdist, _⟩ := outcome_bounds hd hcpos ht ht' ho
  calc
    _ ≤ PDE.vecEuclideanNorm (x - Q.ball.center) +
        PDE.vecEuclideanNorm (Q.ball.center - c.center) := norm_sub_le_path x _ _
    _ < (12 ^ d + 3) * c.radius + 12 ^ d * c.radius :=
      add_lt_add ((show PDE.vecEuclideanNorm (x - Q.ball.center) < Q.ball.radius from hx).trans_le hr)
        hdist
    _ = (2 * 12 ^ d + 3) * c.radius := by ring
    _ ≤ cRad d * c.radius := by
      apply mul_le_mul_of_nonneg_right _ hcpos.le
      unfold cRad
      linarith
    _ ≤ _ := radius_window hH hL hA hγ hc

end Windows

private theorem label_outcome_iff {t : ℝ} {L : Set (LBall d)} {n : ℕ}
    (hn : ∀ b ∈ L, b.label.generation ≤ n) (hinj : Set.InjOn LBall.label L)
    {c : LBall d} (hc : c ∈ L) {Q : Retained d} :
    (Q ∈ retained t L ∧ Q.ball.label = c.label) ↔
      IsInsertionOutcome t (higherRetained t L c.label.generation) c Q := by
  constructor
  · rintro ⟨hQ, hl⟩
    obtain ⟨b, hb, ho⟩ := (mem_retained_iff t L n hn Q).mp hQ
    have heq := hinj hb hc (ho.1.symm.trans hl)
    exact heq ▸ ho
  · exact fun ho => ⟨(mem_retained_iff t L n hn Q).mpr ⟨c, hc, ho⟩, ho.1⟩

theorem fixed_local_of_small_gamma (hd : 3 ≤ d)
    {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    (hγ : gammaStar S ≤ (100 * (2 * cAttach d))⁻¹) {n : ℕ} {A t : ℝ}
    {H H' : Set (Label d)} {L L' : Set (LBall d)} (hH : IsAdmissibleHierarchy S n H)
    (hH' : IsAdmissibleHierarchy S n H') (hA : A ≤ 2 * cAttach d)
    (hL : IsRescaledList H A L) (hL' : IsRescaledList H' A L') (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (E : Set (PDE.Vec d))
    (hE : {c ∈ L | eucInfDist c.center E ≤ ENNReal.ofReal (S.r n)} =
      {c ∈ L' | eucInfDist c.center E ≤ ENNReal.ofReal (S.r n)}) :
    ballsMeeting E (obstacleBalls t L) = ballsMeeting E (obstacleBalls t L') := by
  have same_lists {c : LBall d} (hc : c.label.generation ≤ n)
      (hnear : eucInfDist c.center E ≤ ENNReal.ofReal (S.r c.label.generation / 2)) :
      c ∈ L ↔ c ∈ L' := by
    have hr := (stage_radius_strictMono S).monotone hc
    have hnear' := hnear.trans (ENNReal.ofReal_le_ofReal
      (show S.r c.label.generation / 2 ≤ S.r n by linarith only [hr, stage_radius_pos S n]))
    exact ⟨fun hl => (show c ∈ {b ∈ L' | eucInfDist b.center E ≤ ENNReal.ofReal (S.r n)}
      from hE ▸ ⟨hl, hnear'⟩).1,
      fun hl => (show c ∈ {b ∈ L | eucInfDist b.center E ≤ ENNReal.ofReal (S.r n)}
      from hE.symm ▸ ⟨hl, hnear'⟩).1⟩
  have same_outcomes (m : ℕ) (c : LBall d) (hm : n - c.label.generation = m) (hc : c ∈ L)
      (hnear : eucInfDist c.center E ≤ ENNReal.ofReal (S.r c.label.generation / 2)) :
      ∀ Q : Retained d, Q.ball.label = c.label → (Q ∈ retained t L ↔ Q ∈ retained t L') := by
    induction m using Nat.strong_induction_on generalizing c with
    | h m ih =>
      have hc' := (same_lists (list_generation_le hH hL c hc) hnear).mp hc
      let W := eBall c.center (2 * 12 ^ d * c.radius)
      have hwindow : ballsMeeting W (higherRetained t L c.label.generation) =
          ballsMeeting W (higherRetained t L' c.label.generation) := by
        have hrelevance {H₀ : Set (Label d)} {L₀ : Set (LBall d)}
            (hH₀ : IsAdmissibleHierarchy S n H₀) (hL₀ : IsRescaledList H₀ A L₀)
            {B : LBall d} (hB : B ∈ ballsMeeting W (higherRetained t L₀ c.label.generation)) :
            ∃ Q ∈ retained t L₀, Q.ball = B ∧ ∃ b ∈ L₀, Q.ball.label = b.label ∧
              n - b.label.generation < m ∧
                eucInfDist b.center E ≤ ENNReal.ofReal (S.r b.label.generation / 2) := by
          obtain ⟨⟨⟨Q, hQ, rfl⟩, hg⟩, x, hxQ, hxW⟩ := hB
          obtain ⟨b, hb, ho⟩ := (mem_retained_iff t L₀ n (list_generation_le hH₀ hL₀) Q).mp hQ
          rw [ho.1] at hg
          have hbn := list_generation_le hH₀ hL₀ b hb
          refine ⟨Q, hQ, rfl, b, hb, ho.1, by omega, ?_⟩
          have hr := (stage_radius_strictMono S).monotone hg.le
          have h3 := (stage_radius_three_mul_le S c.label.generation).trans
            ((stage_radius_strictMono S).monotone hg)
          have hx1 := retained_window hH₀ hL₀ hA hγ hd ht ht' hb ho hxQ
          have hxw : PDE.vecEuclideanNorm (x - c.center) < 2 * 12 ^ d * c.radius := hxW
          have hx2 := hxw.trans_le (decision_window hH hL hA hγ hc)
          have hdistance : PDE.vecEuclideanNorm (b.center - c.center) ≤
              S.r b.label.generation / 100 + S.r c.label.generation / 100 := by
            exact (norm_sub_le_path b.center x c.center).trans
              (add_le_add ((PDE.vecEuclideanNorm_sub_comm b.center x).symm ▸ hx1.le) hx2.le)
          calc
            _ ≤ ENNReal.ofReal (PDE.vecEuclideanNorm (b.center - c.center)) +
                eucInfDist c.center E := eucInfDist_le_add _ _ _
            _ ≤ ENNReal.ofReal (PDE.vecEuclideanNorm (b.center - c.center)) +
                ENNReal.ofReal (S.r c.label.generation / 2) := add_le_add_right hnear _
            _ ≤ _ := by
              rw [← ENNReal.ofReal_add (PDE.vecEuclideanNorm_nonneg _)
                (div_nonneg (stage_radius_pos S _).le (by norm_num))]
              exact ENNReal.ofReal_le_ofReal (by
                linarith only [hdistance, hr, h3, stage_radius_pos S b.label.generation])
        ext B
        constructor
        · intro hB
          obtain ⟨Q, hQ, rfl, b, hb, hlabel, hm', hnear'⟩ := hrelevance hH hL hB
          exact ⟨⟨⟨Q, (ih _ hm' b rfl hb hnear' Q hlabel).mp hQ, rfl⟩, hB.1.2⟩, hB.2⟩
        · intro hB
          obtain ⟨Q, hQ, rfl, b, hb, hlabel, hm', hnear'⟩ := hrelevance hH' hL' hB
          have hbL := (same_lists (list_generation_le hH' hL' b hb) hnear').mpr hb
          exact ⟨⟨⟨Q, (ih _ hm' b rfl hbL hnear' Q hlabel).mpr hQ, rfl⟩, hB.1.2⟩, hB.2⟩
      intro Q hl
      have h₁ : Q ∈ retained t L ↔
          IsInsertionOutcome t (higherRetained t L c.label.generation) c Q :=
        ⟨fun hQ => (label_outcome_iff (list_generation_le hH hL) hL.1 hc).mp ⟨hQ, hl⟩,
          fun ho => ((label_outcome_iff (list_generation_le hH hL) hL.1 hc).mpr ho).1⟩
      have h₂ : Q ∈ retained t L' ↔
          IsInsertionOutcome t (higherRetained t L' c.label.generation) c Q :=
        ⟨fun hQ => (label_outcome_iff (list_generation_le hH' hL') hL'.1 hc').mp ⟨hQ, hl⟩,
          fun ho => ((label_outcome_iff (list_generation_le hH' hL') hL'.1 hc').mpr ho).1⟩
      have htrans : IsInsertionOutcome t (higherRetained t L c.label.generation) c Q ↔
          IsInsertionOutcome t (higherRetained t L' c.label.generation) c Q :=
        ⟨insertionOutcome_imp_of_ballsMeeting_eq hd (list_radius_pos hH hL hc) ht' hwindow,
          insertionOutcome_imp_of_ballsMeeting_eq hd (list_radius_pos hH' hL' hc') ht' hwindow.symm⟩
      exact h₁.trans (htrans.trans h₂.symm)
  have reach {H₀ : Set (Label d)} {L₀ : Set (LBall d)}
      (hH₀ : IsAdmissibleHierarchy S n H₀) (hL₀ : IsRescaledList H₀ A L₀)
      {B : LBall d} (hB : B ∈ ballsMeeting E (obstacleBalls t L₀)) :
      ∃ Q ∈ retained t L₀, Q.ball = B ∧ ∃ c ∈ L₀, Q.ball.label = c.label ∧
        eucInfDist c.center E ≤ ENNReal.ofReal (S.r c.label.generation / 2) := by
    obtain ⟨⟨Q, hQ, rfl⟩, x, hxQ, hxE⟩ := hB
    obtain ⟨c, hc, ho⟩ := (mem_retained_iff t L₀ n (list_generation_le hH₀ hL₀) Q).mp hQ
    refine ⟨Q, hQ, rfl, c, hc, ho.1, (eucInfDist_le_of_mem hxE).trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    rw [PDE.vecEuclideanNorm_sub_comm c.center x]
    have hx := retained_window hH₀ hL₀ hA hγ hd ht ht' hc ho hxQ
    linarith only [hx, stage_radius_pos S c.label.generation]
  ext B
  constructor
  · intro hB
    obtain ⟨Q, hQ, rfl, c, hc, hl, hnear⟩ := reach hH hL hB
    exact ⟨⟨Q, (same_outcomes _ c rfl hc hnear Q hl).mp hQ, rfl⟩, hB.2⟩
  · intro hB
    obtain ⟨Q, hQ, rfl, c, hc, hl, hnear⟩ := reach hH' hL' hB
    have hcL := (same_lists (list_generation_le hH' hL' c hc) hnear).mpr hc
    exact ⟨⟨Q, (same_outcomes _ c rfl hcL hnear Q hl).mpr hQ, rfl⟩, hB.2⟩

/-- **`p.fixed`(f)**, locality (Section 7): the members meeting `E` depend only on the members of
`𝓛` with centers within distance `r_n` of `E`. -/
theorem fixed_local (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ S n _ A L t => ∀ (H' : Set (Label d)) (L' : Set (LBall d)),
      IsAdmissibleHierarchy S n H' → IsRescaledList H' A L' → ∀ E : Set (PDE.Vec d),
      {c ∈ L | eucInfDist c.center E ≤ ENNReal.ofReal (S.r n)} =
        {c ∈ L' | eucInfDist c.center E ≤ ENNReal.ofReal (S.r n)} →
      ballsMeeting E (obstacleBalls t L) = ballsMeeting E (obstacleBalls t L') := by
  apply forHierarchyScales_of_thresholds 0 (100 * (2 * cAttach d))⁻¹
  · have hp := one_le_cAttach d
    positivity
  intro K α S _ _ _ _ hγ n H hH A _ hA L hL t ht ht' H' L' hH' hL' E hE
  exact fixed_local_of_small_gamma hd hγ hH hH' hA hL hL' ht ht' E hE

end IsotropicDrift.Construction
