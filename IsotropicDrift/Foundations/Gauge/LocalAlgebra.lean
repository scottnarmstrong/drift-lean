/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gauge.LocalData
import IsotropicDrift.Foundations.SobolevAdapt.LocalProduct
import IsotropicDrift.Foundations.SobolevAdapt.InverseMultiplier

/-! # Local Sobolev operations for changes of gauge -/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Set Filter SobolevAdapt
open scoped ENNReal

private theorem hasWeakGradientOn_of_compact_subdomains {d : ℕ} {V : Set (Vec d)}
    (hV : IsOpen V) {f : Vec d → ℝ} {G : Vec d → Vec d}
    (h : ∀ U, IsOpen U → IsCompact (closure U) → closure U ⊆ V →
      HasWeakGradientOn U f G) :
    HasWeakGradientOn V f G := by
  intro i ψ hψ hψc hψV
  obtain ⟨W, hW, hWψ, hWV, hWc⟩ :=
    exists_open_between_and_isCompact_closure hψc hV hψV
  have hWV' : W ⊆ V := subset_closure.trans hWV
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV.measurableSet hWV',
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV.measurableSet hWV']
  · exact h W hW hWc hWV i ψ hψ hψc hWψ
  · exact fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun hy => hx.2 (hWψ hy)), mul_zero]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hy =>
      hx.2 (hWψ (tsupport_fderiv_apply_subset ℝ (basisVec i) hy))), mul_zero]

/-- Assemble Sobolev data with prescribed values and gradient from compact subdomains. -/
theorem localSobolev_of_compact_subdomains {d : ℕ} {V : Set (Vec d)}
    (hV : IsOpen V) {p : ℝ≥0∞} {f : Vec d → ℝ} {G : Vec d → Vec d}
    (h : ∀ U, IsOpen U → IsCompact (closure U) → closure U ⊆ V →
      ∃ w : W1pFunction U p, w.toFun = f ∧ w.grad = G) :
    W1pLoc V p f ∧ HasWeakGradientOn V f G ∧
      ∀ i, MemLpLocOn V p (fun x => G x i) := by
  refine ⟨?_, hasWeakGradientOn_of_compact_subdomains hV ?_, ?_⟩
  · intro U hU hUc hUV
    obtain ⟨w, hw, _⟩ := h U hU hUc hUV
    exact ⟨w, hw ▸ EventuallyEq.rfl⟩
  · intro U hU hUc hUV
    obtain ⟨w, hw, hg⟩ := h U hU hUc hUV
    exact hw ▸ hg ▸ w.hasWeakGradient
  · intro i K hK hKV
    obtain ⟨U, hU, hKU, hUV, hUc⟩ := exists_open_between_and_isCompact_closure hK hV hKV
    obtain ⟨w, _, hg⟩ := h U hU hUc hUV
    rw [← hg]
    exact (w.gradMemLp i).mono_measure (Measure.restrict_mono_set _ hKU)

private theorem two_le_gauge_exp {d : ℕ} (hd : 3 ≤ d) :
    (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hd'])

/-- The local Sobolev product rule with prescribed gradients. -/
theorem localSobolev_mul {d : ℕ} (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V)
    {f g : Vec d → ℝ} {Df Dg : Vec d → Vec d}
    (hf : W1pLoc V (ENNReal.ofReal (2 * d)) f) (hg : W1pLoc V (ENNReal.ofReal (2 * d)) g)
    (hwf : HasWeakGradientOn V f Df) (hwg : HasWeakGradientOn V g Dg)
    (hDf : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Df x i))
    (hDg : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Dg x i)) :
    W1pLoc V (ENNReal.ofReal (2 * d)) (fun x => f x * g x) ∧
      HasWeakGradientOn V (fun x => f x * g x)
        (fun x i => f x * Dg x i + g x * Df x i) ∧
      ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => f x * Dg x i + g x * Df x i) := by
  apply localSobolev_of_compact_subdomains hV
  intro U hU hUc hUV
  obtain ⟨v, hv, hdv⟩ := exists_w1pFunction_on_compact_subdomain hU hUc hUV hf hwf hDf
  obtain ⟨w, hw, hdw⟩ := exists_w1pFunction_on_compact_subdomain hU hUc hUV hg hwg hDg
  have hfin : volume U ≠ ⊤ := ((measure_mono subset_closure).trans_lt hUc.measure_lt_top).ne
  have hft := memLp_top_of_w1pLoc (by omega : 0 < d) hV hU hUc hUV hf
  have hgt := memLp_top_of_w1pLoc (by omega : 0 < d) hV hU hUc hUV hg
  have hfv : MemLpOn U (ENNReal.ofReal (2 * d)) f := hv ▸ v.memLp
  have hgv : MemLpOn U (ENNReal.ofReal (2 * d)) g := hw ▸ w.memLp
  have hfp (i : Fin d) : MemLpOn U (ENNReal.ofReal (2 * d)) (fun x => Df x i) :=
    hdv ▸ v.gradMemLp i
  have hgp (i : Fin d) : MemLpOn U (ENNReal.ofReal (2 * d)) (fun x => Dg x i) :=
    hdw ▸ w.gradMemLp i
  have hweak := hasWeakGradientOn_mul hU (w1pToH1 hfin (two_le_gauge_exp hd) v)
    (w1pToH1 hfin (two_le_gauge_exp hd) w)
  change HasWeakGradientOn U (fun x => v.toFun x * w.toFun x)
    (fun x i => v.toFun x * w.grad x i + w.toFun x * v.grad x i) at hweak
  rw [hv, hw, hdv, hdw] at hweak
  exact ⟨⟨_, _, hft.fun_mul hgv, fun i => (hft.fun_mul (hgp i)).add
    (hgt.fun_mul (hfp i)), hweak⟩, rfl, rfl⟩

/-- Positive continuous local Sobolev densities have a Sobolev reciprocal. -/
theorem localSobolev_inv {d : ℕ} (hd : 3 ≤ d) {V : Set (Vec d)} (hV : IsOpen V)
    {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : W1pLoc V (ENNReal.ofReal (2 * d)) f) (hwf : HasWeakGradientOn V f Df)
    (hDf : ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => Df x i))
    (hfc : ContinuousOn f V) (hpos : ∀ x ∈ V, 0 < f x) :
    W1pLoc V (ENNReal.ofReal (2 * d)) (fun x => (f x)⁻¹) ∧
      HasWeakGradientOn V (fun x => (f x)⁻¹) (fun x i => -((f x) ^ 2)⁻¹ * Df x i) ∧
      ∀ i, MemLpLocOn V (ENNReal.ofReal (2 * d)) (fun x => -((f x) ^ 2)⁻¹ * Df x i) := by
  apply localSobolev_of_compact_subdomains hV
  intro U hU hUc hUV
  obtain ⟨w, hw, hdw⟩ := exists_w1pFunction_on_compact_subdomain hU hUc hUV hf hwf hDf
  have hfin : volume U ≠ ⊤ := ((measure_mono subset_closure).trans_lt hUc.measure_lt_top).ne
  have hb : ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volumeOn U, c ≤ w.toFun x := by
    by_cases hn : (closure U).Nonempty
    · obtain ⟨x, hx, hmin⟩ := hUc.exists_isMinOn hn (hfc.mono hUV)
      refine ⟨f x, hpos x (hUV hx), ?_⟩
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      rw [hw]
      exact hmin (subset_closure hy)
    · refine ⟨1, zero_lt_one, ?_⟩
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      exact (hn ⟨y, subset_closure hy⟩).elim
  obtain ⟨c, hc, hb⟩ := hb
  obtain ⟨z, hz, hdz, _⟩ := exists_w1p_inv hU hfin (two_le_gauge_exp hd) w hc hb
  exact ⟨z, by rw [hz, hw], by rw [hdz, hw, hdw]⟩

end IsotropicDrift.Foundations
