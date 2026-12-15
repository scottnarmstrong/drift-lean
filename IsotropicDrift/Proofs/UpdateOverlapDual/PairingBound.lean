/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.NormalizedLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The bound of the pairing `⨍_{V₂} φ u`

Section 11: from the two applications of `e.upd.vector` and `e.upd.compare`,
`⨍_{V₂} φ u = -σ⁻¹ ⨍_{V₂} φ(x) G(x) dx + O(2 err)` with `G(x) = s_W a_W(x)·Y_W`, and the
average of `φ G` is at most `sup |G|` as `⨍|φ| ≤ 1`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.UpdateOverlapDual

open PDE

variable {d : ℕ}

/-- `|⨍ φ G| ≤ g` when `|G| ≤ g` and `⨍ |φ| ≤ 1`. -/
theorem abs_avg_mul_le {V : Set (Vec d)} (hV0 : 0 < (volume V).toReal) {φ G : Vec d → ℝ} {g : ℝ}
    (hg : 0 ≤ g) (hVm : MeasurableSet V) (hφ : IntegrableOn φ V)
    (havg : (volume V).toReal⁻¹ * ∫ x in V, |φ x| ≤ 1) (hG : ∀ x ∈ V, |G x| ≤ g) :
    |(volume V).toReal⁻¹ * ∫ x in V, φ x * G x| ≤ g := by
  have h1 : |∫ x in V, φ x * G x| ≤ ∫ x in V, g * |φ x| := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
      (hφ.abs.const_mul g) ?_
    filter_upwards [ae_restrict_mem hVm] with x hx
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hG x hx) (abs_nonneg _)
  rw [integral_const_mul] at h1
  rw [abs_mul, abs_of_pos (inv_pos.mpr hV0)]
  calc (volume V).toReal⁻¹ * |∫ x in V, φ x * G x|
      ≤ (volume V).toReal⁻¹ * (g * ∫ x in V, |φ x|) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hV0.le)
    _ = g * ((volume V).toReal⁻¹ * ∫ x in V, |φ x|) := by ring
    _ ≤ g * 1 := mul_le_mul_of_nonneg_left havg hg
    _ = g := mul_one g

/-- **The pairing bound** (Section 11). -/
theorem pairing_bound {V : Set (Vec d)} (hV0 : 0 < (volume V).toReal) (hVm : MeasurableSet V)
    {φ ψ' ψ₀ G : Vec d → ℝ} {σ g err s1 s0 : ℝ} (hσ : 1 / 2 ≤ σ) (hg : 0 ≤ g)
    (hφ : IntegrableOn φ V) (havg : (volume V).toReal⁻¹ * ∫ x in V, |φ x| ≤ 1)
    (hG : ∀ x ∈ V, |G x| ≤ g)
    (hs : s1 - s0 = σ⁻¹ * ((volume V).toReal⁻¹ * ∫ x in V, φ x * G x))
    (h' : |(volume V).toReal⁻¹ * (∫ x in V, φ x * ψ' x) + s1| ≤ err)
    (h₀ : |(volume V).toReal⁻¹ * (∫ x in V, φ x * ψ₀ x) + s0| ≤ err)
    (hi' : IntegrableOn (fun x => φ x * ψ' x) V) (hi₀ : IntegrableOn (fun x => φ x * ψ₀ x) V) :
    |(volume V).toReal⁻¹ * ∫ x in V, φ x * (ψ' x - ψ₀ x)| ≤ 2 * err + 2 * g := by
  have hsub : (∫ x in V, φ x * (ψ' x - ψ₀ x)) =
      (∫ x in V, φ x * ψ' x) - ∫ x in V, φ x * ψ₀ x := by
    rw [← integral_sub hi' hi₀]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have havgG := abs_avg_mul_le hV0 hg hVm hφ havg hG
  have hσi : σ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hσi0 : 0 ≤ σ⁻¹ := inv_nonneg.mpr (by linarith)
  have hS : |s1 - s0| ≤ 2 * g := by
    rw [hs, abs_mul, abs_of_nonneg hσi0]
    have := mul_le_mul hσi havgG (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  rw [hsub, mul_sub]
  have e : (volume V).toReal⁻¹ * (∫ x in V, φ x * ψ' x) -
      (volume V).toReal⁻¹ * ∫ x in V, φ x * ψ₀ x =
      ((volume V).toReal⁻¹ * (∫ x in V, φ x * ψ' x) + s1) -
        ((volume V).toReal⁻¹ * (∫ x in V, φ x * ψ₀ x) + s0) - (s1 - s0) := by ring
  rw [e]
  calc _ ≤ |((volume V).toReal⁻¹ * (∫ x in V, φ x * ψ' x) + s1) -
        ((volume V).toReal⁻¹ * (∫ x in V, φ x * ψ₀ x) + s0)| + |s1 - s0| := abs_sub _ _
    _ ≤ (err + err) + 2 * g := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add h' h₀)
    _ = 2 * err + 2 * g := by ring

end IsotropicDrift.UpdateOverlapDual

end
