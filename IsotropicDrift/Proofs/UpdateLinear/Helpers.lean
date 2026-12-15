/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation

/-!
# Membership of fields supported in a compact set (helpers for Section 11)
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem aestronglyMeasurable_of_zero_off {f : Vec d → ℝ} {K B : Set (Vec d)}
    (hK : MeasurableSet K) (hKB : K ⊆ B) (hf : AEStronglyMeasurable f (volume.restrict B))
    (hz : ∀ᵐ x ∂volume, x ∉ K → f x = 0) : AEStronglyMeasurable f volume := by
  have h1 : AEStronglyMeasurable f (volume.restrict K) :=
    hf.mono_measure (Measure.restrict_mono hKB le_rfl)
  have h2 : AEStronglyMeasurable (K.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff hK).mpr h1
  refine h2.congr ?_
  filter_upwards [hz] with x hx
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK]
  · rw [indicator_of_notMem hxK, hx hxK]

theorem memLp_of_bound_zero_off {f : Vec d → ℝ} {K : Set (Vec d)} (hK : IsCompact K) {C : ℝ}
    (p : ℝ≥0∞) (hf : AEStronglyMeasurable f volume) (hz : ∀ᵐ x ∂volume, x ∉ K → f x = 0)
    (hC : ∀ᵐ x ∂volume, ‖f x‖ ≤ C) : MemLp f p volume := by
  have hind : f =ᵐ[volume] K.indicator f := by
    filter_upwards [hz] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK, hx hxK]
  refine MemLp.ae_eq hind.symm ?_
  rw [memLp_indicator_iff_restrict hK.measurableSet]
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact MemLp.of_bound (hf.mono_measure Measure.restrict_le_self) C (ae_restrict_of_ae hC)

theorem memLp_of_dom_zero_off {f g : Vec d → ℝ} {K : Set (Vec d)} (hK : IsCompact K) {C : ℝ}
    {p : ℝ≥0∞} (hg : MemLp g p (volume.restrict K)) (hf : AEStronglyMeasurable f volume)
    (hz : ∀ᵐ x ∂volume, x ∉ K → f x = 0) (hle : ∀ᵐ x ∂volume, ‖f x‖ ≤ C * ‖g x‖) :
    MemLp f p volume := by
  have hind : f =ᵐ[volume] K.indicator f := by
    filter_upwards [hz] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK, hx hxK]
  refine MemLp.ae_eq hind.symm ?_
  rw [memLp_indicator_iff_restrict hK.measurableSet]
  exact MemLp.of_le_mul hg (hf.mono_measure Measure.restrict_le_self) (ae_restrict_of_ae hle)

end IsotropicDrift.Construction

end
