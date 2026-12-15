/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.UnitCore.CollarBarrier

/-!
# Combining the two comparisons for the repair profile

The homogeneous part is bounded on the core exterior and the forced part
on the exterior of its support balls. The latter comparison extends over
the support balls using the cap bound and the potential's unit value on
its conductor, as in Section 13.
-/

public section

open PDE MeasureTheory Set Filter

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift

/-- Combine the two maximum-principle inequalities of Section 13. The barriers include their respective amplitudes. -/
theorem ae_abs_add_le_barrier_sum {d : ℕ} (hd : 3 ≤ d)
    {W H G O₁ O₂ : Set (Vec d)} (hW : IsOpen W) (hWb : Bornology.IsBounded W)
    (hH : IsCompact H) (hG : IsCompact G) (hHG : H ⊆ G)
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hHO : H ⊆ O₁) (hGO : G ⊆ O₂)
    (v_h v_f : H10Function W) (b_h b_f : H1Function W)
    (hb₁ : ∀ᵐ x ∂volumeOn W, 0 ≤ b_h x)
    (hb₂ : ∀ᵐ x ∂volumeOn W, 0 ≤ b_f x)
    (hc₁ : ∀ᵐ x ∂volumeOn ((W \ H) ∩ O₁), |v_h x| ≤ b_h x)
    (hc₂ : ∀ᵐ x ∂volumeOn ((W \ G) ∩ O₂), |v_f x| ≤ b_f x)
    {L : ℝ} (hcap : ∀ᵐ x ∂volumeOn W, |v_f x| ≤ L)
    (hGcap : ∀ᵐ x ∂volumeOn G, L ≤ b_f x)
    {a : CoeffField d} {κ M : ℝ} (hκ : 0 < κ)
    (ha₁ : IsBoundedCoercive a (W \ H) κ M) (ha₂ : IsBoundedCoercive a (W \ G) κ M)
    (hv₁ : IsWeakDivergenceFormH10SolutionOn a (W \ H)
      (v_h.toH1Function.restrict (hW.sdiff hH.isClosed) sdiff_subset) 0 0)
    (hB₁ : ∀ φ : H10Function (W \ H), (∀ᵐ x ∂volumeOn (W \ H), 0 ≤ φ x) →
      0 ≤ ∫ x in W \ H, vecDot (matVecMul (a x) (b_h.grad x)) (φ.grad x))
    (hv₂ : IsWeakDivergenceFormH10SolutionOn a (W \ G)
      (v_f.toH1Function.restrict (hW.sdiff hG.isClosed) sdiff_subset) 0 0)
    (hB₂ : ∀ φ : H10Function (W \ G), (∀ᵐ x ∂volumeOn (W \ G), 0 ≤ φ x) →
      0 ≤ ∫ x in W \ G, vecDot (matVecMul (a x) (b_f.grad x)) (φ.grad x)) :
    ∀ᵐ x ∂volumeOn (W \ H), |v_h x + v_f x| ≤ b_h x + b_f x := by
  have hh := ae_abs_le_of_punctured_collar_barrier hd hW hWb hH hO₁ hHO v_h b_h hb₁ hc₁
    hκ ha₁ hv₁ hB₁
  have hf := ae_abs_le_of_punctured_collar_barrier hd hW hWb hG hO₂ hGO v_f b_f hb₂ hc₂
    hκ ha₂ hv₂ hB₂
  let Ω := W \ H
  have hGm := hG.isClosed.measurableSet
  have hOut : ∀ᵐ x ∂volumeOn Ω, x ∉ G → |v_f x| ≤ b_f x := by
    apply (ae_restrict_iff' hGm.compl).mp
    rw [Measure.restrict_restrict hGm.compl]
    have he : Gᶜ ∩ Ω = W \ G := by
      ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, fun hh => h.2 (hHG hh)⟩⟩
    rwa [he]
  have hIn : ∀ᵐ x ∂volumeOn Ω, x ∈ G → L ≤ b_f x := by
    apply (ae_restrict_iff' hGm).mp
    rw [Measure.restrict_restrict hGm]
    exact ae_mono (Measure.restrict_mono_set volume inter_subset_left) hGcap
  filter_upwards [hh, hOut, hIn,
    ae_mono (Measure.restrict_mono_set volume (sdiff_subset : Ω ⊆ W)) hcap] with x hx ho hi hc
  have hfx : |v_f x| ≤ b_f x := by
    by_cases h : x ∈ G
    · exact hc.trans (hi h)
    · exact ho h
  exact (abs_add_le _ _).trans (add_le_add hx hfx)

end IsotropicDrift.Foundations.UnitCore
