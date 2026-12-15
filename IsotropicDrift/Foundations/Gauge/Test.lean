/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Gauge.LocalData
import PDEFoundation.Sobolev.W1p.Product

/-! # Compact tests multiplied by a gauge density -/

public section

namespace IsotropicDrift.Foundations

open PDE MeasureTheory Set
open scoped ENNReal

private theorem memLpOn_of_zero_off {d : ℕ} {U V : Set (Vec d)} (hU : IsOpen U)
    {p : ℝ≥0∞} {f : Vec d → ℝ} (hf : MemLpOn U p f)
    (hz : ∀ x ∉ U, f x = 0) : MemLpOn V p f := by
  have hi : U.indicator f = f := by
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hz x hx]
  have hm := (memLp_indicator_iff_restrict (μ := volume) hU.measurableSet).mpr hf
  rw [hi] at hm
  exact hm.restrict V

/-- Multiplying a compact test by a local Sobolev density gives a compact
Sobolev test with the stated product gradient. -/
theorem exists_w1p_compact_gauge_test {d : ℕ} {V : Set (Vec d)} (hV : IsOpen V)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {ρ : Vec d → ℝ} {Dρ : Vec d → Vec d}
    (hρ : W1pLoc V p ρ) (hweak : HasWeakGradientOn V ρ Dρ)
    (hD : ∀ i, MemLpLocOn V p (fun x => Dρ x i)) (φ : WeakTestFunction V) :
    ∃ w : W1pFunction V p,
      w.toFun = (fun x => ρ x * φ.toFun x) ∧
      w.grad = (fun x i => φ.toFun x * Dρ x i + ρ x * φ.partialDeriv i x) ∧
      HasCompactSupport w.toFun ∧ tsupport w.toFun ⊆ V := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let f (x : Vec d) := ρ x * φ.toFun x
  let G (x : Vec d) (i : Fin d) := φ.toFun x * Dρ x i + ρ x * φ.partialDeriv i x
  have hf0 (x : Vec d) (hx : x ∉ tsupport φ.toFun) : f x = 0 := by
    simp only [f, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hG0 (x : Vec d) (hx : x ∉ tsupport φ.toFun) (i : Fin d) : G x i = 0 := by
    have hdz : φ.partialDeriv i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hx' =>
        hx (tsupport_fderiv_apply_subset ℝ (basisVec i) hx'))
    simp only [G, image_eq_zero_of_notMem_tsupport hx, hdz, zero_mul, mul_zero, add_zero]
  have hpair (U : Set (Vec d)) (hU : IsOpen U) (hUc : IsCompact (closure U))
      (hUV : closure U ⊆ V) : ∃ w : W1pFunction U p, w.toFun = f ∧ w.grad = G := by
    obtain ⟨v, hv, hvg⟩ := exists_w1pFunction_on_compact_subdomain hU hUc hUV hρ hweak hD
    let w := v.mulContDiffHasCompactSupport φ.contDiff φ.hasCompactSupport
    refine ⟨w, ?_, ?_⟩
    · rw [W1pFunction.mulContDiffHasCompactSupport_toFun]
      exact funext fun x => by rw [hv, mul_comm]
    · rw [W1pFunction.mulContDiffHasCompactSupport_grad, hv, hvg]
      rfl
  obtain ⟨U, hU, hφU, hUV, hUc⟩ :=
    exists_open_between_and_isCompact_closure φ.hasCompactSupport hV φ.tsupport_subset
  obtain ⟨w, hw, hwg⟩ := hpair U hU hUc hUV
  have hfm := memLpOn_of_zero_off (V := V) hU (hw ▸ w.memLp) fun x hx => hf0 x (fun hy => hx (hφU hy))
  have hgm (i : Fin d) : MemLpOn V p (fun x => G x i) :=
    memLpOn_of_zero_off (V := V) hU (hwg ▸ w.gradMemLp i) fun x hx => hG0 x (fun hy => hx (hφU hy)) i
  have hg : HasWeakGradientOn V f G := by
    intro i ψ hψ hψc hψV
    obtain ⟨W, hW, hWψ, hWV, hWc⟩ :=
      exists_open_between_and_isCompact_closure hψc hV hψV
    obtain ⟨v, hv, hvg⟩ := hpair W hW hWc hWV
    have hWV' : W ⊆ V := subset_closure.trans hWV
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV.measurableSet hWV',
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV.measurableSet hWV']
    · rw [← hv, ← hvg]
      exact v.hasWeakGradient i ψ hψ hψc hWψ
    · exact fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hWψ h)), mul_zero]
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h =>
        hx.2 (hWψ (tsupport_fderiv_apply_subset ℝ (basisVec i) h))), mul_zero]
  have hs : tsupport f ⊆ tsupport φ.toFun :=
    closure_minimal (fun x hx => by by_contra hn; exact hx (hf0 x hn)) (isClosed_tsupport _)
  exact ⟨⟨f, G, hfm, hgm, hg⟩, rfl, rfl, φ.hasCompactSupport.of_isClosed_subset
    (isClosed_tsupport _) hs, hs.trans φ.tsupport_subset⟩

end IsotropicDrift.Foundations
