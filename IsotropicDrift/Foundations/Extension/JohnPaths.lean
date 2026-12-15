/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.UniformPaths

/-!
# Paths to a component root

Section 4 of an earlier version. The root clearance and the uniform paths give
a common-length family of John paths, after holding each path constant
once it reaches the root.
-/

public section

open Set Metric PDE

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

/-- John paths to a fixed center with common parameter length (T) and
depth at least (c t) at time (t). -/
@[expose] def HasJohnPaths (V : Set (Vec d)) (a : Vec d) (T c : ℝ) : Prop :=
  ∀ x ∈ V, ∃ γ : ℝ → Vec d, γ 0 = x ∧ γ T = a ∧ LipschitzOnWith 1 γ (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, c * t ≤ infDist (γ t) Vᶜ

/-- A uniform path domain with root depth at least (b) and radius at most
(M b) has John paths with common duration ((A M+1)b). -/
theorem hasJohnPaths_of_uniformPaths {a : Vec d} {b A κ M : ℝ} (hb : 0 < b)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (ha : a ∈ V)
    (har : b ≤ infDist a Vᶜ) (hR : ∀ x ∈ V, dist x a ≤ M * b)
    (hpath : HasUniformPaths V A κ) :
    HasJohnPaths V a ((A * M + 1) * b) (κ / (2 * (A * M + 1))) := by
  intro x hx
  obtain ⟨L, γ, hL, hlen, h₀, h₁, hlip, hdep⟩ := hpath x hx a ha
  let D := A * M + 1
  let T := D * b
  let c := κ / (2 * D)
  have hD : 1 ≤ D := le_add_of_nonneg_left (mul_nonneg hA hM)
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcκ : c ≤ κ := div_le_self hκ.le (by linarith)
  have hLT : L ≤ T := by
    refine (hlen.trans (mul_le_mul_of_nonneg_left (hR x hx) hA)).trans ?_
    dsimp [T, D]
    linarith
  have hct (t : ℝ) (ht : t ≤ T) : c * t ≤ κ * (b / 2) := by
    apply (mul_le_mul_of_nonneg_left ht hc).trans_eq
    dsimp [c, T]
    field_simp
  let τ := fun t : ℝ => min t L
  refine ⟨γ ∘ τ, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, τ, min_eq_left hL] using h₀
  · change γ (min T L) = a
    rw [min_eq_right hLT, h₁]
  · have hτ : LipschitzWith 1 τ := LipschitzWith.id.min_const L
    have hm {t : ℝ} (ht : t ∈ Icc 0 T) : τ t ∈ Icc 0 L :=
      ⟨le_min ht.1 hL, min_le_right _ _⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have h := hlip.dist_le_mul (τ s) (hm hs) (τ t) (hm ht)
    rw [NNReal.coe_one, one_mul] at h
    exact h.trans (hτ.dist_le_mul s t)
  · intro t ht
    by_cases hlt : L ≤ t
    · change c * t ≤ infDist (γ (min t L)) Vᶜ
      rw [min_eq_right hlt, h₁]
      exact (hct t ht.2).trans ((by nlinarith : κ * (b / 2) ≤ b).trans har)
    change c * t ≤ infDist (γ (min t L)) Vᶜ
    rw [min_eq_left (le_of_not_ge hlt)]
    have htL : t ∈ Icc 0 L := ⟨ht.1, le_of_not_ge hlt⟩
    by_cases hmid : t ≤ L - t
    · have h := hdep t htL
      rw [min_eq_left hmid] at h
      exact (mul_le_mul_of_nonneg_right hcκ ht.1).trans h
    by_cases htail : L - t ≤ b / 2
    · have hdist := hlip.dist_le_mul L (right_mem_Icc.mpr hL) t htL
      rw [h₁, NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htL.2)] at hdist
      have h := infDist_le_infDist_add_dist (x := a) (y := γ t) (s := Vᶜ)
      have hbd := hct t ht.2
      linarith [show κ * (b / 2) ≤ b / 2 from mul_le_of_le_one_left (by positivity) hκ₁]
    · have h := hdep t htL
      rw [min_eq_right (le_of_not_ge hmid)] at h
      exact (hct t ht.2).trans ((mul_le_mul_of_nonneg_left (le_of_not_ge htail) hκ.le).trans h)

end IsotropicDrift.Foundations.Extension
