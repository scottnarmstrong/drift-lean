/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Params.RemainingRows
import IsotropicDrift.Foundations.Params.Sums
import IsotropicDrift.Foundations.Scales.Basic
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# The standing assumptions of Section 8 hold eventually

The constants `c_⋆, R_⋆, g_⋆, v_⋆` of `KitConstants` are fixed before the dimensional constants
(Section 8); each condition of `KitConstants.Standing` then holds once `c_eff` is small,
`R_sep` is large, and the base exponent is large (Appendix A).
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Foundations.PatchCore

open Construction

variable {d : ℕ}

private theorem patch_mShifted_eq_exponent {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]

private theorem patch_summable_r_rpow {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ => S.r n ^ (-s)) := by
  have hb : (0 : ℝ) < 3 := by norm_num
  have hq : (3 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs)
  have hsum := (hasSum_geometric_of_lt_one (Real.rpow_nonneg hb.le _) hq).mul_left
    ((3 : ℝ) ^ (-(S.mBase : ℝ) * s))
  have hle (n : ℕ) :
      S.r n ^ (-s) ≤ (3 : ℝ) ^ (-(S.mBase : ℝ) * s) * ((3 : ℝ) ^ (-s)) ^ n := by
    have hm : S.mBase + n ≤ S.m n := by
      unfold ScaleParameters.m
      rw [patch_mShifted_eq_exponent]
      exact (Nat.add_le_add_left (Nat.le_add_right n 2) _).trans
        (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha)
          (Nat.one_le_iff_ne_zero.mp S.one_le_mBase |> Nat.pos_of_ne_zero) (n + 2))
    have hm' : (S.mBase : ℝ) + n ≤ S.m n := by exact_mod_cast hm
    rw [ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hb.le, ← Real.rpow_add hb]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h := mul_le_mul_of_nonpos_right hm' (neg_nonpos.mpr hs.le)
    linarith only [h]
  have hp (n : ℕ) : 0 ≤ S.r n ^ (-s) := Real.rpow_nonneg (by unfold ScaleParameters.r; positivity) _
  exact Summable.of_nonneg_of_le hp hle hsum.summable

/-- The standing assumptions of Section 8 hold for all sufficiently small `c_eff`, large
`R_sep` and large base exponent. -/
theorem patch_standing (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ), κ.Standing ⟨K, E, α, S, η, Lam⟩ := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales
  have hA : 0 < 2 * cRad d * cAttach d :=
    mul_pos (mul_pos (by norm_num) (cRad_pos d)) (lt_of_lt_of_le one_pos (one_le_cAttach d))
  have hI : ∀ᶠ cEff in 𝓝[>] (0 : ℝ), cEff ≤ κ.cStar :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT κ.cStar_pos) fun x hx => hx.2.le
  refine Eventually.of_forall fun γA => ?_
  filter_upwards [hI] with cEff hcEff
  filter_upwards [eventually_ge_atTop (2 * cRad d * cAttach d * (κ.RStar + 1))] with rSep hrSep
  refine Eventually.of_forall fun cShell => Eventually.of_forall fun cB =>
    Eventually.of_forall fun cCap => Eventually.of_forall fun cDep =>
    Eventually.of_forall fun c0 => ?_
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  obtain ⟨mbar, H⟩ := ScaleParameters.eventually_generation_thresholds K hd hα κ.gStar_pos
    κ.vStar_pos
  filter_upwards [eventually_ge_atTop (max mbar (κ.mThr K α))] with m hm
  refine Eventually.of_forall fun η => ?_
  intro S hSm E' η' Lam
  obtain ⟨-, hg, -, hv⟩ := H S (hSm ▸ (le_max_left mbar (κ.mThr K α)).trans hm) 0
  have hτ := K.tau_pos hα
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨hd, h₂ ▸ hcEff, ?_, ?_, ?_, hv, hSm ▸ (le_max_right mbar (κ.mThr K α)).trans hm⟩
  · change κ.RStar ≤ K.rSep / (2 * cRad d * cAttach d) - 1
    rw [h₃]
    have := (le_div_iff₀ hA).mpr (show (κ.RStar + 1) * (2 * cRad d * cAttach d) ≤ rSep by
      linarith only [hrSep, mul_comm (κ.RStar + 1) (2 * cRad d * cAttach d)])
    linarith only [this]
  · change 2 * cRad d * cAttach d * (S.r 0 ^ (-(K.tau α) / 4)) ≤ κ.gStar
    rwa [neg_div]
  · exact patch_summable_r_rpow S (by positivity)

end IsotropicDrift.Foundations.PatchCore
