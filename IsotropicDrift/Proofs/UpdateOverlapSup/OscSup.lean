/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.MeasureTheory.Integral.Average
import IsotropicDrift.Proofs.UpdateOverlapSup.Interpolation

/-!
# Oscillation and a half-volume value bound a supremum

The last step of "Morrey's inequality and `|E_a ∩ B_{ε/9}| ≥ ½|B_{ε/9}|` bound `|u|` on
`B_{ε/9}(y) ∖ 𝒦_n`" (Section 11): if `v` (a representative of `u` on `B`) has
oscillation at most `ω` on `B`, and `G ⊆ B` has at least half the volume of `B` with
`∫_G u² ≤ |B| Y²`, then `|u| ≤ ω + 2Y` a.e. on `B`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlap

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Oscillation plus a value on a half-volume set bound the supremum.** `v` has oscillation at
most `ω` on `B`; it agrees with `u` a.e. on `B' ⊆ B`; `G ⊆ B'` has at least half the volume of `B`
and `∫_G |u|² ≤ |B| Y²`.  Then `|u| ≤ ω + 2Y` a.e. on `B'`. -/
theorem ovSup_enorm_le_of_osc {B B' G : Set α} (hB'm : MeasurableSet B') (hG : MeasurableSet G)
    (hB'B : B' ⊆ B) (hGB' : G ⊆ B') (hB0 : μ B ≠ 0) (hBt : μ B ≠ ∞) (hhalf : μ B / 2 ≤ μ G)
    {u v : α → ℝ} (hu : AEMeasurable u (μ.restrict B')) (hv : v =ᵐ[μ.restrict B'] u) {ω : ℝ}
    (hosc : ∀ x ∈ B, ∀ x' ∈ B, |v x - v x'| ≤ ω) {Y : ℝ≥0∞}
    (hY : ∫⁻ x in G, ‖u x‖ₑ ^ 2 ∂μ ≤ μ B * Y ^ 2) :
    ∀ᵐ x ∂μ.restrict B', ‖u x‖ₑ ≤ ENNReal.ofReal ω + 2 * Y := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null
    (show μ ({a | ¬v a = u a} ∩ B') = 0 by
      have := ae_iff.mp hv
      rwa [Measure.restrict_apply' hB'm] at this)
  have hGpos : μ G ≠ 0 := by
    intro h0
    rw [h0] at hhalf
    have : μ B / 2 = 0 := le_antisymm hhalf bot_le
    rw [ENNReal.div_eq_zero_iff] at this
    rcases this with h | h
    · exact hB0 h
    · exact absurd h (by norm_num)
  set G' : Set α := G \ N with hG'
  have hG'm : MeasurableSet G' := hG.diff hNm
  have hGG' : μ G' = μ G := by
    refine le_antisymm (measure_mono sdiff_subset) ?_
    exact (measure_mono (show G ⊆ G' ∪ N from fun x hx => by
      by_cases h : x ∈ N <;> simp [G', hx, h])).trans
      ((measure_union_le _ _).trans_eq (by rw [hN0, add_zero]))
  have hG't : μ G' ≠ ∞ := by
    rw [hGG']; exact ne_top_of_le_ne_top hBt (measure_mono (hGB'.trans hB'B))
  have hG'0 : μ G' ≠ 0 := by rw [hGG']; exact hGpos
  obtain ⟨x', hx'G', hx'⟩ := exists_le_setLAverage (μ := μ) (f := fun x => ‖u x‖ₑ ^ 2) hG'0 hG't
    ((hu.mono_measure (Measure.restrict_mono_set μ (sdiff_subset.trans hGB'))).enorm.pow_const 2)
  have hx'G : x' ∈ G := hx'G'.1
  have hx'N : x' ∉ N := hx'G'.2
  have hvx' : v x' = u x' := by
    by_contra h
    exact hx'N (hNsub ⟨h, hGB' hx'G⟩)
  have havg : ⨍⁻ a in G', ‖u a‖ₑ ^ 2 ∂μ ≤ 2 * Y ^ 2 := by
    rw [setLAverage_eq, hGG']
    have h1 : ∫⁻ a in G', ‖u a‖ₑ ^ 2 ∂μ ≤ ∫⁻ a in G, ‖u a‖ₑ ^ 2 ∂μ :=
      lintegral_mono_set sdiff_subset
    calc (∫⁻ a in G', ‖u a‖ₑ ^ 2 ∂μ) / μ G ≤ (μ B * Y ^ 2) / μ G := by
          gcongr; exact h1.trans hY
      _ ≤ (μ B * Y ^ 2) / (μ B / 2) := ENNReal.div_le_div_left hhalf _
      _ ≤ 2 * Y ^ 2 := by
          refine ENNReal.div_le_of_le_mul (le_of_eq ?_)
          calc μ B * Y ^ 2 = (2 * (μ B / 2)) * Y ^ 2 := by
                rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
                  ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
            _ = 2 * Y ^ 2 * (μ B / 2) := by ring
  have hux' : ‖u x'‖ₑ ≤ 2 * Y := by
    have h2 : ‖u x'‖ₑ ^ 2 ≤ (2 * Y) ^ 2 := by
      refine hx'.trans (havg.trans ?_)
      rw [mul_pow]
      gcongr
      norm_num
    exact ovSup_le_of_sq_le h2
  filter_upwards [hv, ae_restrict_mem hB'm] with x hx hxB
  have hx1 : |v x - v x'| ≤ ω := hosc x (hB'B hxB) x' (hB'B (hGB' hx'G))
  calc ‖u x‖ₑ = ‖v x‖ₑ := by rw [hx]
    _ ≤ ‖v x - v x'‖ₑ + ‖v x'‖ₑ := by
        have := enorm_add_le (v x - v x') (v x')
        simpa using this
    _ ≤ ENNReal.ofReal ω + 2 * Y := by
        refine add_le_add ?_ (by rw [hvx']; exact hux')
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hx1)

end IsotropicDrift.UpdateOverlap

end
