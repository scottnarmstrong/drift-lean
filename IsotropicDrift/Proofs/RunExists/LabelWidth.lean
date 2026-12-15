/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The dilated label radii are smaller than the stage radius (Section 10)

The same fact is proved privately in `Proofs/ContrLocality/Main.lean`; it is repeated here
because that declaration is not exported.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- For a large base scale the nominal label radii, even after dilation by `R_sep`, are at
most `r_n` (Section 10). -/
theorem existsrun_label_width :
    ForHierarchyScales d fun K _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ β ∈ H,
        K.rSep * β.radius ≤ S.r n ∧ β.radius ≤ S.r n := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  have hτ := hierarchy_tau_pos (K := K) hα
  have hpow : Tendsto (fun m : ℕ => (3 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hdecay : Tendsto (fun m : ℕ => ((3 : ℝ) ^ m) ^ (-(K.tau α / 4))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos hτ (by norm_num))).comp hpow
  have hcr : (1 : ℝ) ≤ cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hε : 0 < (max K.rSep 1)⁻¹ := inv_pos.mpr (zero_lt_one.trans_le (le_max_right _ _))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hdecay.eventually (eventually_lt_nhds hε))
  refine ⟨m₀, fun S hS n H hH β hβ => ?_⟩
  have hbase : (3 : ℝ) ^ S.mBase ≤ S.r 0 := by
    unfold ScaleParameters.r ScaleParameters.m
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [mShifted_eq_exponent]
    exact (Scales.exponent_strictMono hτ (Nat.zero_lt_of_lt S.one_le_mBase)).monotone
      (Nat.zero_le _)
  have hγ : gammaStar S ≤ (max K.rSep 1)⁻¹ := by
    rw [gammaStar, neg_div]
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) hbase
      (by linarith only [hτ])).trans (hm₀ _ hS).le
  have hpos := (hH.1.1 β hβ).1
  have hr : 0 < S.r n := stage_radius_pos S n
  have h1 : β.radius ≤ gammaStar S * S.r n :=
    (le_mul_of_one_le_left hpos.le hcr).trans ((label_radius_le_stage_mul S hH hβ).trans
      (mul_le_mul_of_nonneg_left ((stage_radius_strictMono S).monotone (hH.1.1 β hβ).2.2)
        (gammaStar_pos S).le))
  have h2 : max K.rSep 1 * β.radius ≤ S.r n := by
    have hM : 0 < max K.rSep 1 := zero_lt_one.trans_le (le_max_right _ _)
    have h := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hγ hr.le)) hM.le
    rwa [mul_inv_cancel_left₀ hM.ne'] at h
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le).trans h2,
    (le_mul_of_one_le_left hpos.le (le_max_right _ _)).trans h2⟩

end IsotropicDrift.Construction

end
