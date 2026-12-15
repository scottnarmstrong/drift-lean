/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.BallBorel
import IsotropicDrift.Proofs.FixedObstacle.BorelWindows
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Locality
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENat

/-!
# Borel measurability of fixed obstacles

Counts on bounded windows read finite input restrictions. Increasing
windows then give all the generators of the configuration measurable space.
-/

public section

open PDE Set MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem measurable_config_of_count {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Set Y}
    (h : ∀ E : Set Y, MeasurableSet E → Measurable fun x => (f x ∩ E).encard) :
    @Measurable X (Set Y) _ (configSigma Y) f := by
  apply Measurable.of_comap_le
  simp only [configSigma, MeasurableSpace.comap_iSup, iSup_le_iff]
  intro E hE
  rw [MeasurableSpace.comap_comp]
  exact (h E hE).comap_le

private theorem encard_eq_iSup_norm_window (V : Set (LBall d)) :
    V.encard = ⨆ N : ℕ, (V ∩ {B | B.center ∈ Metric.ball 0 ((N : ℝ) + 1)}).encard := by
  let W (N : ℕ) := V ∩ {B | B.center ∈ Metric.ball 0 ((N : ℝ) + 1)}
  let a := ⨆ N, (W N).encard
  have hle : a ≤ V.encard := iSup_le fun _ => encard_mono inter_subset_left
  refine le_antisymm ?_ hle
  by_contra! ha
  have hatop : a ≠ ⊤ := (ha.trans_le le_top).ne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hatop
  have hm' : (↑(m + 1) : ℕ∞) ≤ V.encard := by
    apply (ENat.natCast_add_one_le_iff).mpr
    exact hm ▸ ha
  obtain ⟨T, hTV, hTc⟩ := exists_subset_encard_eq hm'
  have hfin := finite_of_encard_eq_coe hTc
  obtain ⟨R, hR⟩ := (hfin.image fun B : LBall d => ‖B.center‖).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have hTW : T ⊆ W N := by
    intro B hB
    refine ⟨hTV hB, Metric.mem_ball.mpr ?_⟩
    have hn : ‖B.center‖ ≤ R := hR ⟨B, hB, rfl⟩
    rw [dist_zero_right]
    linarith only [hN, hn]
  have h := (encard_mono hTW).trans (le_iSup (fun N => (W N).encard) N)
  change T.encard ≤ a at h
  rw [hTc, ← hm] at h
  exact (by exact_mod_cast (Nat.not_succ_le_self m) : ¬ (↑(m + 1) : ℕ∞) ≤ ↑m) h

private theorem finite_norm_window {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {n : ℕ} {H : Set (Label d)} {A R : ℝ} {L : Set (LBall d)} (hA : 0 ≤ A)
    (hH : IsAdmissibleHierarchy S n H) (hL : IsRescaledList H A L) :
    (L ∩ {B : LBall d | ‖B.center‖ ≤ R}).Finite := by
  let M := R + A * (gammaStar S * S.r n)
  have hfin := hH.1.2 (Metric.closedBall 0 M) Metric.isBounded_closedBall
  apply hfin.of_injOn (f := LBall.label) _
    (hL.1.mono inter_subset_left)
  intro B hB
  obtain ⟨hβ, _, _, hdist⟩ := hL.2 B hB.1
  have hβ' := (hH.1.1 _ hβ)
  have hCr : 1 ≤ cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hmax : B.label.radius ≤ gammaStar S * S.r n :=
    (le_mul_of_one_le_left hβ'.1.le hCr).trans ((label_radius_le_stage_mul S hH hβ).trans
      (mul_le_mul_of_nonneg_left ((stage_radius_strictMono S).monotone hβ'.2.2)
        (gammaStar_pos S).le))
  refine ⟨hβ, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_zero_right]
  have h₁ := norm_add_le (B.label.center - B.center) B.center
  rw [sub_add_cancel] at h₁
  have h₂ : ‖B.label.center - B.center‖ ≤ A * B.label.radius := by
    apply (norm_le_vecEuclideanNorm _).trans
    rwa [vecEuclideanNorm_sub_comm B.label.center]
  exact h₁.trans ((add_le_add (h₂.trans (mul_le_mul_of_nonneg_left hmax hA)) hB.2).trans_eq
    (add_comm _ _))

private theorem center_bound_of_eucInfDist {x : Vec d} {R r : ℝ} (hr : 0 ≤ r)
    (hx : eucInfDist x (Metric.ball 0 R) ≤ ENNReal.ofReal r) :
    ‖x‖ ≤ r + R + 1 := by
  have hε : ENNReal.ofReal r < ENNReal.ofReal (r + 1) :=
    ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith, by linarith⟩
  have hu := hx.trans_lt hε
  change (⨅ y ∈ Metric.ball 0 R, ENNReal.ofReal (vecEuclideanNorm (x - y))) <
    ENNReal.ofReal (r + 1) at hu
  obtain ⟨y, hy⟩ := iInf_lt_iff.mp hu
  obtain ⟨hyE, hy⟩ := iInf_lt_iff.mp hy
  have hdist : vecEuclideanNorm (x - y) < r + 1 :=
    (ENNReal.ofReal_lt_ofReal_iff'.mp hy).1
  have hyn := Metric.mem_ball.mp hyE
  rw [dist_zero_right] at hyn
  have hnorm := (norm_le_vecEuclideanNorm (x - y)).trans_lt hdist
  have htri := norm_add_le (x - y) y
  rw [sub_add_cancel] at htri
  linarith only [hnorm, htri, hyn]

private theorem gammaStar_small_for_locality {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} (hg : 0 < gHole S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1) :
    gammaStar S ≤ (100 * (2 * cAttach d))⁻¹ := by
  have hCr : 1 ≤ cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hC : 0 < 2 * cAttach d :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (one_le_cAttach d))
  have h₁ : (2 * cAttach d) * gammaStar S ≤ gHole S := by
    unfold gHole
    rw [mul_right_comm 2 (cRad d) (cAttach d)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hCr) (gammaStar_pos S).le
  rw [← one_div]
  apply (le_div_iff₀ (mul_pos (by norm_num) hC)).mpr
  have h₂ := small_gHole hg hgs
  linarith only [h₁, h₂]

/-- **`p.fixed`(f)**, Borel measurability (Section 7): the retained labelled family is a Borel
function of `𝓛`, on the rescaled lists of admissible hierarchies at stage `n`. -/
theorem fixed_measurable (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (A t : ℝ), 1 ≤ A → A ≤ 2 * cAttach d →
      1.05 ≤ t → t ≤ 2.50 →
      @Measurable
        {L : Set (LBall d) // ∃ H, IsAdmissibleHierarchy S n H ∧ IsRescaledList H A L}
        (Set (LBall d)) (MeasurableSpace.comap Subtype.val (configSigma (LBall d)))
        (configSigma (LBall d)) (fun L => obstacleBalls t L.1) := by
  apply forHierarchyScales_fixed_geometry
  intro K α S hsep hm hg hgs n A t hA₁ hA ht ht'
  let X := {L : Set (LBall d) // ∃ H, IsAdmissibleHierarchy S n H ∧ IsRescaledList H A L}
  let : MeasurableSpace X := MeasurableSpace.comap Subtype.val (configSigma (LBall d))
  apply measurable_config_of_count (X := X)
  intro E hE
  let E₀ (N : ℕ) := Metric.ball (0 : Vec d) ((N : ℝ) + 1)
  let window (N : ℕ) := {B : LBall d | B.center ∈ E₀ N}
  have hmeas (N : ℕ) : Measurable (fun x : X => (obstacleBalls t x.val ∩ (E ∩ window N)).encard) := by
    let R := S.r n + ((N : ℝ) + 1) + 1
    let C := {B : LBall d | ‖B.center‖ ≤ R}
    have hC : MeasurableSet C := (isClosed_le (continuous_ball_center.norm) continuous_const).measurableSet
    have hw : MeasurableSet (window N) := Metric.isOpen_ball.measurableSet.preimage
      continuous_ball_center.measurable
    have hf := measurable_finite_window_count S hd n A t hA ht ht' hsep hm hg hgs hC
      (hE.inter hw) (fun _ _ hH hL => finite_norm_window (zero_le_one.trans hA₁) hH hL)
    convert hf using 1
    funext x
    obtain ⟨H, hH, hL⟩ := x.property
    have hL' : IsRescaledList H A (x.val ∩ C) :=
      ⟨hL.1.mono inter_subset_left, fun _ b => hL.2 _ b.1⟩
    have hh : {c ∈ x.val | eucInfDist c.center (E₀ N) ≤ ENNReal.ofReal (S.r n)} =
        {c ∈ x.val ∩ C | eucInfDist c.center (E₀ N) ≤ ENNReal.ofReal (S.r n)} := by
      ext c
      exact ⟨fun hc => ⟨⟨hc.1, center_bound_of_eucInfDist (stage_radius_pos S n).le hc.2⟩, hc.2⟩,
        fun hc => ⟨hc.1.1, hc.2⟩⟩
    have hlocal := fixed_local_of_small_gamma hd (gammaStar_small_for_locality hg hgs)
      hH hH hA hL hL' ht ht' (E₀ N) hh
    congr 1
    have hprop {L : Set (LBall d)} (hl : IsRescaledList H A L) {B : LBall d} :
        B ∈ obstacleBalls t L ∩ (E ∩ window N) ↔
          B ∈ ballsMeeting (E₀ N) (obstacleBalls t L) ∩ (E ∩ window N) := by
      refine ⟨fun h => ⟨⟨h.1, ⟨B.center, ?_, h.2.2⟩⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      change vecEuclideanNorm (B.center - B.center) < B.radius
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact retained_member_pos hd hH hl ht ht' h.1
    ext B
    exact (hprop hL).trans (hlocal ▸ (hprop hL').symm)
  have hfull : (fun x : X => (obstacleBalls t x.val ∩ E).encard) =
      fun x => ⨆ N : ℕ, (obstacleBalls t x.val ∩ (E ∩ window N)).encard := by
    funext x
    rw [encard_eq_iSup_norm_window (obstacleBalls t x.val ∩ E)]
    simp only [window, E₀, inter_assoc]
  rw [hfull]
  let : BorelSpace ℕ∞ := ⟨by
    change (⊤ : MeasurableSpace ℕ∞) = borel ℕ∞
    exact borel_eq_top_of_countable.symm⟩
  exact Measurable.iSup hmeas

end IsotropicDrift.Construction
