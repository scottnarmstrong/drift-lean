/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.DilationLp
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Strong continuity of inward dilation

This adapts the compact approximation argument of
`PDE.TraceLane.tendsto_eLpNorm_comp_add_sub` from translations to
positive dilations, for the solve-ball step in Section 4 of an earlier version and the skew-potential construction.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology Pointwise

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem eLpNorm_comp_inv_smul_le {d : ℕ} {q : ℝ≥0∞} {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => f (a⁻¹ • x)) q volume ≤ eLpNorm f q volume := by
  have h := eLpNormOn_comp_inv_smul_smul_set ha (univ : Set (Vec d)) q f
    (by simpa only [volumeOn, Measure.restrict_univ] using hf)
  rw [smul_set_univ₀ ha.ne'] at h
  simp only [eLpNormOn, volumeOn, Measure.restrict_univ] at h
  rw [h]
  have hp : ENNReal.ofReal (a ^ d) ^ (1 / q).toReal ≤ 1 := by
    calc
      _ ≤ (1 : ℝ≥0∞) ^ (1 / q).toReal :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_one.mpr (pow_le_one₀ ha.le ha₁)) ENNReal.toReal_nonneg
      _ = 1 := ENNReal.one_rpow _
  exact mul_le_of_le_one_left' hp

private theorem exists_pos_mul_measure_rpow_le {d : ℕ} {q ε : ℝ≥0∞} (hε : 0 < ε) (hεt : ε < ⊤)
    {S : Set (Vec d)} (hS : IsCompact S) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c * volume S ^ (1 / q.toReal) ≤ ε := by
  let V := volume S ^ (1 / q.toReal)
  have hV : V < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hS.measure_lt_top.ne
  have he := ENNReal.toReal_pos hε.ne' hεt.ne
  refine ⟨ε.toReal / (V.toReal + 1), by positivity, ?_⟩
  calc
    _ = ENNReal.ofReal (ε.toReal / (V.toReal + 1) * V.toReal) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hV.ne]
    _ ≤ ENNReal.ofReal ε.toReal := by
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    _ = ε := ENNReal.ofReal_toReal hεt.ne

private theorem eventually_eLpNorm_comp_inv_smul_sub_le_of_compact {d : ℕ}
    {q ε : ℝ≥0∞} (hqTop : q ≠ ⊤) (hε : 0 < ε) (hεt : ε < ⊤)
    {g : Vec d → ℝ} (hgm : Continuous g) (hgc : HasCompactSupport g)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1)
    (haL : Tendsto a atTop (𝓝 1)) :
    ∀ᶠ n in atTop, eLpNorm (fun x => g ((a n)⁻¹ • x) - g x) q volume ≤ ε := by
  obtain ⟨R, hRg⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : Vec d)
  let S := Metric.closedBall (0 : Vec d) (max R 1)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hsupp : Function.support g ⊆ S :=
    (subset_tsupport g).trans (hRg.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  obtain ⟨c, hc, hcb⟩ := exists_pos_mul_measure_rpow_le (q := q) hε hεt hS
  obtain ⟨η, hη, hdist⟩ := Metric.uniformContinuous_iff.mp
    (hgc.uniformContinuous_of_continuous hgm) c hc
  have hR₁ : 0 < max R (1 : ℝ) := zero_lt_one.trans_le (le_max_right _ _)
  have haInv : Tendsto (fun n => (a n)⁻¹ - 1) atTop (𝓝 0) := by
    simpa only [inv_one, sub_self] using (haL.inv₀ one_ne_zero).sub_const (1 : ℝ)
  have hsmall : ∀ᶠ n in atTop, |(a n)⁻¹ - 1| < η / max R 1 := by
    have h := Metric.tendsto_nhds.mp haInv (η / max R 1) (div_pos hη hR₁)
    simpa only [Real.dist_eq, sub_zero] using h
  filter_upwards [hsmall] with n hn
  have hgPullS : Function.support (fun x => g ((a n)⁻¹ • x)) ⊆ S := by
    intro x hx
    have hx' := hsupp (show (a n)⁻¹ • x ∈ Function.support g from hx)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ha n).le)] at hx'
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht := mul_le_mul_of_nonneg_left hx' (ha n).le
    rw [← mul_assoc, mul_inv_cancel₀ (ha n).ne', one_mul] at ht
    exact ht.trans (mul_le_of_le_one_left hR₁.le (ha₁ n))
  have hmeas : Continuous (fun x => g ((a n)⁻¹ • x)) := hgm.comp (continuous_const_smul _)
  have hgDist (x : Vec d) : dist (g ((a n)⁻¹ • x)) (g x) ≤ c := by
    by_cases hx : x ∈ S
    · rw [Metric.mem_closedBall, dist_zero_right] at hx
      have h : dist ((a n)⁻¹ • x) x < η := by
        rw [dist_eq_norm, show (a n)⁻¹ • x - x = ((a n)⁻¹ - 1) • x by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_lt ((lt_div_iff₀ hR₁).mp hn)
      exact (hdist h).le
    · have hxg : g x = 0 := Function.notMem_support.mp fun h => hx (hsupp h)
      have hxg' : g ((a n)⁻¹ • x) = 0 := Function.notMem_support.mp fun h => hx (hgPullS h)
      rw [hxg, hxg', dist_self]
      exact hc.le
  exact (eLpNorm_sub_le_of_dist_bdd volume hqTop hS.measurableSet.nullMeasurableSet hc.le
      (hmeas.sub hgm).aestronglyMeasurable hgDist hgPullS hsupp).trans hcb

private theorem eLpNorm_inv_smul_sub_le {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f g : Vec d → ℝ} (hfg : AEStronglyMeasurable (f - g) volume) {a : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) :
    eLpNorm (fun x => f (a⁻¹ • x) - f x) q volume ≤
      eLpNorm (f - g) q volume + eLpNorm (fun x => g (a⁻¹ • x) - g x) q volume +
        eLpNorm (f - g) q volume := by
  let F : Vec d → ℝ := fun x => (f - g) (a⁻¹ • x)
  let G : Vec d → ℝ := fun x => g (a⁻¹ • x) - g x
  have he : (fun x => f (a⁻¹ • x) - f x) = F + G - (f - g) := by
    funext x
    simp only [F, G, Pi.add_apply, Pi.sub_apply]
    abel
  rw [he]
  have hF : eLpNorm F q volume ≤ eLpNorm (f - g) q volume :=
    eLpNorm_comp_inv_smul_le (q := q) ha ha₁ hfg
  calc
    _ ≤ eLpNorm (F + G) q volume + eLpNorm (f - g) q volume := eLpNorm_sub_le hq
    _ ≤ (eLpNorm F q volume + eLpNorm G q volume) + eLpNorm (f - g) q volume :=
      add_le_add_left (eLpNorm_add_le hq) _
    _ ≤ _ := add_le_add_left (add_le_add_left hF _) _

/-- Inverse pullback by inward dilations tending to the identity is strongly
continuous on finite Lp of the whole space. -/
theorem tendsto_eLpNorm_comp_inv_smul_sub {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (hqTop : q ≠ ⊤)
    {f : Vec d → ℝ} (hf : MemLp f q volume) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1) (haL : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun n => eLpNorm (fun x => f ((a n)⁻¹ • x) - f x) q volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have hδ : 0 < ε / 3 := ENNReal.div_pos_iff.2 ⟨hε.ne', ENNReal.ofNat_ne_top⟩
  obtain ⟨g, hgc, hfg, hgm, hgp⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hqTop hδ.ne'
  filter_upwards [eventually_eLpNorm_comp_inv_smul_sub_le_of_compact hqTop hδ
    (ENNReal.div_ne_top hεt (by norm_num)).lt_top hgm hgc ha ha₁ haL] with n h1
  have hfgm : AEStronglyMeasurable (f - g) volume := (hf.sub hgp).aestronglyMeasurable
  exact (eLpNorm_inv_smul_sub_le hq hfgm (ha n) (ha₁ n)).trans
    ((add_le_add (add_le_add hfg h1) hfg).trans_eq (ENNReal.add_thirds ε))

end IsotropicDrift.Foundations.DeRham
