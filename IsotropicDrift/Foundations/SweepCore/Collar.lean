/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import PDEFoundation.Sobolev.Cutoff.Ball

/-!
# Smooth radial sweep collars

The cutoff in Section 8 equals one in the first quarter of the
collar and vanishes beyond its midpoint. The canonical squared-radius
cutoff gives the same radii and derivative bound.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d n : ℕ}

/-- A radial cutoff with the transition radii of Section 8. -/
@[expose] noncomputable def sweepCollar (c : Vec d) (b bPlus : ℝ) : Vec d → ℝ :=
  canonicalBallCutoff c (b + (bPlus - b) / 4) (b + 3 * (bPlus - b) / 4)

/-- The closed plateau lies inside the sweep ball, with gradient bounded
by the reciprocal collar width (Section 8). -/
theorem sweepCollar_spec (c : Vec d) {b bPlus : ℝ} (hb : 0 < b) (hgap : b < bPlus) :
    let η := sweepCollar c b bPlus
    ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ euclideanBall c bPlus ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ euclideanBall c (b + (bPlus - b) / 4), η x = 1) ∧
      (∀ x, vecEuclideanNorm (classicalGradient η x) ≤ 64 / (bPlus - b)) := by
  intro η
  let r := b + (bPlus - b) / 4
  let R := b + 3 * (bPlus - b) / 4
  have hr : 0 ≤ r := by dsimp [r]; linarith only [hb, hgap]
  have hrR : r < R := by dsimp [r, R]; linarith only [hgap]
  have hR : R < bPlus := by dsimp [R]; linarith only [hgap]
  refine ⟨canonicalBallCutoff_smooth c hr hrR, canonicalBallCutoff_hasCompactSupport hr hrR,
    (canonicalBallCutoff_tsupport_subset_outer hr hrR).trans (euclideanBall_mono
        (hr.trans hrR.le) hR.le),
    fun x => ⟨canonicalBallCutoff_nonneg c r R x, canonicalBallCutoff_le_one c r R x⟩,
    fun _ hx => canonicalBallCutoff_eq_one_on_inner hr hrR hx, ?_⟩
  intro x
  have hEq : R - r = (bPlus - b) / 2 := by dsimp [R, r]; ring
  have hbound := canonicalBallCutoff_gradient_bound (x₀ := c) hr hrR x
  rw [hEq, div_div_eq_mul_div, show (32 : ℝ) * 2 = 64 by norm_num] at hbound
  exact hbound

/-- The radius of the already-defined sweep ball (Section 8). -/
@[expose] noncomputable def sweepRadius (n : ℕ) (β : Label d) : ℝ :=
  if β.generation = n + 1 then (1.25 / 1.10) * β.radius
  else (1 + muStage d n / 4) * β.radius

/-- The sweep ball in terms of its radius. -/
theorem sweepBall_eq_eBall_sweepRadius (n : ℕ) (β : Label d) :
    sweepBall n β = eBall β.center (sweepRadius n β) := by
  unfold sweepBall sweepRadius
  split <;> rfl

/-- The collars of the ordinary and exceptional sweep balls satisfy the
same lower bound on their relative widths (Section 7 and Section 8). -/
theorem sweepBall_gap (hd : 0 < d) (β : Label d) (hb : 0 < β.radius) :
    let bPlus := sweepRadius n β
    0 < muStage d n ∧ bPlus ≤ 2 * β.radius ∧
      muStage d n * β.radius / 4 ≤ bPlus - β.radius := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbase : (2 : ℝ) ≤ 2 * d := by linarith only [hd']
  have hm : 0 < muStage d n := by
    unfold muStage
    exact inv_pos.mpr (pow_pos (zero_lt_two.trans_le hbase) _)
  have hm' : muStage d n ≤ 1 / 2 := by
    unfold muStage
    rw [one_div]
    apply inv_anti₀ zero_lt_two
    calc
      2 ≤ 2 * (d : ℝ) := hbase
      _ = (2 * (d : ℝ)) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ (2 * (d : ℝ)) ^ (n + 10) :=
        pow_le_pow_right₀ (one_le_two.trans hbase) (by omega)
  dsimp only
  unfold sweepRadius
  split
  · refine ⟨hm, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by norm_num) hb.le
    · calc
        _ ≤ (1 / 2 : ℝ) * β.radius / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm' hb.le) (by norm_num)
        _ ≤ _ := by linarith only [hb]
  · refine ⟨hm, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith only [hm']) hb.le
    · apply le_of_eq
      ring

/-- The cutoff's divergence source has zero mean for a solenoidal field
on the larger ball, as used at Section 8. -/
theorem integral_sweepCollar_source_eq_zero (c : Vec d) {b bPlus : ℝ}
    (hb : 0 < b) (hgap : b < bPlus) {F : Vec d → Vec d}
    (hsol : IsDivFreeOn (euclideanBall c bPlus) F) :
    (∫ x in euclideanBall c bPlus, vecDot (classicalGradient (sweepCollar c b bPlus) x) (F x)) =
      0 := by
  obtain ⟨hs, hc, hsub, _⟩ := sweepCollar_spec c hb hgap
  simp_rw [vecDot_comm (classicalGradient _ _) (F _)]
  exact hsol.2 (sweepCollar c b bPlus) hs hc hsub

/-- The classical gradient vanishes throughout the open plateau, as
needed to estimate the collar source from the current off the original
ball in Section 8. -/
theorem sweepCollar_gradient_eq_zero_on_plateau (c : Vec d) {b bPlus : ℝ}
    (hb : 0 < b) (hgap : b < bPlus) {x : Vec d}
    (hx : x ∈ euclideanBall c (b + (bPlus - b) / 4)) :
    classicalGradient (sweepCollar c b bPlus) x = 0 := by
  obtain ⟨_, _, _, _, hplateau, _⟩ := sweepCollar_spec c hb hgap
  have hloc : sweepCollar c b bPlus =ᶠ[nhds x] (fun _ => 1) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, (isOpen_euclideanBall _ _).mem_nhds hx, hplateau⟩
  funext i
  rw [classicalGradient_apply, hloc.fderiv_eq, fderiv_const_apply]
  rfl

/-- The unnormalized (L^p) bound for the collar source restricted to an
arbitrary measurable set (Section 8). -/
theorem sweepCollar_source_eLpNorm_le (c : Vec d) {b bPlus : ℝ}
    (hb : 0 < b) (hgap : b < bPlus) (E : Set (Vec d)) (p : ℝ≥0∞)
    (F : Vec d → Vec d)
    (hF : AEMeasurable F (volume.restrict E)) :
    eLpNorm (fun x => vecDot (classicalGradient (sweepCollar c b bPlus) x) (F x)) p
        (volume.restrict E) ≤
      ENNReal.ofReal (64 / (bPlus - b)) * vecLpNorm p E F := by
  obtain ⟨hs, _, _, _, _, hbound⟩ := sweepCollar_spec c hb hgap
  have hm (i : Fin d) : Measurable (fun x => classicalGradient (sweepCollar c b bPlus) x i) :=
    (((hs.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const).measurable
  have hsrc : AEMeasurable (fun x => vecDot (classicalGradient (sweepCollar c b bPlus) x) (F x))
      (volume.restrict E) := by
    unfold vecDot
    exact Finset.aemeasurable_fun_sum _ (fun i _ => (hm i).aemeasurable.mul
      ((measurable_pi_apply i).comp_aemeasurable hF))
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hsrc.aestronglyMeasurable _ p
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (hbound x) (vecEuclideanNorm_nonneg _))

end IsotropicDrift.Foundations.SweepCore
