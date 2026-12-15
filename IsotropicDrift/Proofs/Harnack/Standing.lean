/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.Scales.Entrance

/-!
# Section 8 standing conditions for Harnack

The parameter quantifiers of Section 4 allow the fixed
extension constants at Section 8.
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem eventually_small_cEff (κ : KitConstants d) :
    ForHierarchyScales d fun K _ _ => K.cEff ≤ κ.cStar := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales
  apply Eventually.of_forall
  intro γA
  filter_upwards [(eventually_lt_nhds κ.cStar_pos).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))] with c hc
  apply Eventually.of_forall
  intro R
  apply Eventually.of_forall
  intro shell
  apply Eventually.of_forall
  intro b
  apply Eventually.of_forall
  intro cap
  apply Eventually.of_forall
  intro dep
  apply Eventually.of_forall
  intro c0 K _ hK _ _ _ E _ _ _ α _ _
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => hK ▸ hc.le

private theorem eventually_small_series (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α S =>
      Summable (fun j : ℕ => S.r j ^ (-((d : ℝ) * K.tau α / 8))) ∧
      ∑' j : ℕ, S.r j ^ (-((d : ℝ) * K.tau α / 8)) ≤ κ.vStar := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  have hτ := hierarchy_tau_pos (K := K) hα
  let a := (d : ℝ) * K.tau α / 8
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ha : 0 < a := div_pos (mul_pos hd₀ hτ) (by norm_num)
  let b := 1 - (3 : ℝ) ^ (-a)
  have hb : 0 < b := by
    apply sub_pos.mpr
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr ha)
  have ht : Tendsto (fun m : ℕ => (3 : ℝ) ^ (-(m : ℝ) * a)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ => (3 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have h := (tendsto_rpow_neg_atTop ha).comp hpow
    apply h.congr
    intro m
    rw [Function.comp_apply, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_lt_nhds (mul_pos κ.vStar_pos hb)))
  refine ⟨N, ?_⟩
  intro S hS
  have hr (j : ℕ) : S.r j = Scales.radius (K.tau α) S.mBase (j + 2) := by
    simp only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent, Scales.radius]
  have ⟨hsum, hsumle⟩ := Scales.summable_radius_rpow_neg hτ S.one_le_mBase ha
  have hinj : Function.Injective (fun j : ℕ => j + 2) := fun _ _ h => Nat.add_right_cancel h
  have hs : Summable (fun j : ℕ => S.r j ^ (-a)) := by
    simpa only [hr, Function.comp_def] using hsum.comp_injective hinj
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' j : ℕ, Scales.radius (K.tau α) S.mBase j ^ (-a) := by
      simp only [hr]
      exact tsum_comp_le_tsum_of_inj hsum
        (fun _ => Real.rpow_nonneg (by unfold Scales.radius; positivity) _) hinj
    _ ≤ (3 : ℝ) ^ (-(S.mBase : ℝ) * a) / b := hsumle
    _ ≤ κ.vStar := (div_le_iff₀ hb).mpr (hN _ hS).le

/-- The eventual scale prefix supplies all the standing hypotheses of
`p.extension` for any fixed dimensional kit constants. -/
theorem harnack_kit_standing (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α S => ∀ (X : ExtraConstants d) (η Λ : ℝ),
      κ.Standing (⟨K, X, α, S, η, Λ⟩ : ConstructionParams d) := by
  let A := 2 * cRad d * cAttach d
  have hA : 0 < A :=
    mul_pos (mul_pos (by norm_num) (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
  have hg : ForHierarchyScales d fun K _ S =>
      κ.RStar ≤ K.rSep / A - 1 ∧ gHole S ≤ κ.gStar := by
    apply forHierarchyScales_of_thresholds ((κ.RStar + 1) * A) (κ.gStar / A)
      (div_pos κ.gStar_pos hA)
    intro K _ S _ _ hsep _ hγ
    refine ⟨le_sub_iff_add_le.mpr ((le_div_iff₀ hA).mpr hsep), ?_⟩
    change A * gammaStar S ≤ κ.gStar
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp hγ
  have hm : ForHierarchyScales d fun K α S => κ.mThr K α ≤ S.mBase :=
    forHierarchyScales_of_threshold 0 fun K _ α _ _ => ⟨κ.mThr K α, fun _ hS => hS⟩
  apply ((eventually_small_cEff κ).and (hg.and ((eventually_small_series hd κ).and hm))).mono
  intro _ _ _ ⟨hc, ⟨hR, hg⟩, ⟨hs, hv⟩, hm⟩ _ _ _
  exact ⟨hd, hc, hR, hg, hs, hv, hm⟩

end IsotropicDrift.Construction

end
