/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The additive regularization limit

The paper, Section 9 of an earlier version.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace IsotropicDrift.Foundations.HarnackCore

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {h : X → ℝ} {K : ℝ}

private theorem ae_log_sub_le_of_additive_regularization (hpos : ∀ᵐ x ∂μ, 0 < h x)
    (hcompare : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Real.log (h x + ε) - Real.log (h y + ε) ≤ K) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Real.log (h x) - Real.log (h y) ≤ K := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hall : ∀ᵐ x ∂μ, ∀ n, ∀ᵐ y ∂μ, Real.log (h x + ε n) - Real.log (h y + ε n) ≤ K :=
    ae_all_iff.2 (fun n => hcompare (ε n) (by dsimp only [ε]; positivity))
  filter_upwards [hpos, hall] with x hx hxc
  filter_upwards [hpos, ae_all_iff.2 hxc] with y hy hxy
  have ht (z : X) (hz : 0 < h z) :
      Tendsto (fun n => Real.log (h z + ε n)) atTop (𝓝 (Real.log (h z))) := by
    apply (Real.continuousAt_log hz.ne').tendsto.comp
    simpa only [add_zero] using tendsto_const_nhds.add hε
  exact le_of_tendsto ((ht x hx).sub (ht y hy)) (Eventually.of_forall hxy)

private theorem exists_ae_interval_of_pairwise_bound (hμ : μ ≠ 0) {f : X → ℝ}
    (hbound : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, f x - f y ≤ K) :
    ∃ lo : ℝ, ∀ᵐ x ∂μ, lo ≤ f x ∧ f x ≤ lo + K := by
  let : NeZero μ := ⟨hμ⟩
  obtain ⟨x, hx⟩ := hbound.exists
  have hlo : ∀ᵐ y ∂μ, f x - K ≤ f y := hx.mono fun _ hy => by linarith only [hy]
  have hthreshold : ∃ n : ℕ, ¬ (∀ᵐ y ∂μ, (n : ℝ) < f y) := by
    by_contra hn
    push Not at hn
    obtain ⟨y, hy⟩ := (ae_all_iff.mpr hn).exists
    obtain ⟨n, hn⟩ := exists_nat_gt (f y)
    exact (hy n).not_gt hn
  obtain ⟨n, hn⟩ := hthreshold
  have hhi : ∀ᵐ y ∂μ, f y ≤ K + n := by
    filter_upwards [hbound] with y hy
    by_contra hbad
    apply hn
    filter_upwards [hy] with z hz
    linarith only [hz, lt_of_not_ge hbad]
  have hcob := isCoboundedUnder_le_of_eventually_le (α := ℝᵒᵈ) (ae μ) hhi
  have hlow : ∀ᵐ z ∂μ, essInf f μ ≤ f z :=
    ae_essInf_le (isBoundedUnder_of_eventually_ge hlo)
  refine ⟨essInf f μ, ?_⟩
  filter_upwards [hlow, hbound] with y hy hy'
  have hyinf : f y - K ≤ essInf f μ :=
    le_essInf_of_ae_le _ (hy'.mono fun z hz => by linarith only [hz]) hcob
  exact ⟨hy, by linarith only [hyinf]⟩

/-- The limit in Section 9 of an earlier version with essential oscillation expressed by an a.e. interval. -/
theorem exists_ae_log_interval_of_additive_regularization (hpos : ∀ᵐ x ∂μ, 0 < h x)
    (hcompare : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Real.log (h x + ε) - Real.log (h y + ε) ≤ K) :
    ∃ lo hi : ℝ, hi - lo ≤ K ∧ ∀ᵐ x ∂μ, lo ≤ Real.log (h x) ∧ Real.log (h x) ≤ hi := by
  by_cases hμ : μ = 0
  · refine ⟨0, K, by rw [sub_zero], ?_⟩
    simp only [hμ, ae_zero, eventually_bot]
  obtain ⟨lo, hlo⟩ := exists_ae_interval_of_pairwise_bound hμ
    (ae_log_sub_le_of_additive_regularization hpos hcompare)
  exact ⟨lo, lo + K, by linarith only, hlo⟩

end IsotropicDrift.Foundations.HarnackCore

end
