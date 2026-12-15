/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
import IsotropicDrift.Foundations.Params.BaseRows
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Density.ContactScale
import IsotropicDrift.Proofs.Density.Scales

/-!
# The scale facts used for the mean density

All numerical facts about `r_n`, `L_n`, `ε_n`, `Υ` and `Λ_n M_g` used in Section 15,
which hold for every large base exponent.
-/

@[expose] public section

open Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The numerical facts of Section 15. -/
def DensityScales (p : ConstructionParams d) : Prop :=
  40 ≤ p.S.mBase ∧ 2 ≤ p.K.upsilon p.α ∧
  (∀ n, 60 ≤ p.S.r n ^ (p.K.tau p.α / 2)) ∧
  (∀ n, p.S.r (n + 1) ^ (p.K.delta1 p.α - p.K.tau p.α) ≤
    p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α) / 2) ∧
  p.S.r 0 ^ (p.K.delta1 p.α - p.K.tau p.α) ≤ 1 / 8 ∧
  (∀ n, p.S.eps (n + 1) ≤ p.S.eps n / 2) ∧
  ∀ n, p.E.cDepth ^ (n + 1) * Mg p n ≤
    (10 : ℝ) ^ (-4 : ℤ) * p.S.r n ^ (11 * p.K.delta1 p.α / 10 - 3 * p.K.tau p.α / 2)

theorem delta1_le_half {K : DimensionalConstants d} {α : ℝ} (hd : 3 ≤ d) (hα : 1 < α) :
    0 < K.delta1 α ∧ K.delta1 α ≤ K.tau α / 2 := by
  have ht := K.tau_pos hα
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [K.delta1_eq]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [ht, hd3]

private theorem halving {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (hd : 3 ≤ d) (hm : 40 ≤ S.mBase) (hbase : 2 ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α ^ 2 / 4))
    (n : ℕ) : 2 ≤ S.bigL n ^ (K.tau α - K.delta1 α) := by
  have ht := K.tau_pos S.one_lt_alpha
  obtain ⟨hδ, hδ2⟩ := delta1_le_half (K := K) hd S.one_lt_alpha
  have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
  have hr1 : 1 ≤ S.r n := one_le_pow₀ (by norm_num)
  have hL := bigL_ge_r_rpow S hm n
  have hL1 : 1 ≤ S.bigL n := (Real.one_le_rpow hr1 (by positivity)).trans hL
  calc
    (2 : ℝ) ≤ ((3 : ℝ) ^ S.mBase) ^ (K.tau α ^ 2 / 4) := hbase
    _ ≤ S.r n ^ (K.tau α ^ 2 / 4) :=
      Real.rpow_le_rpow (by positivity) (base_le_r S n) (by positivity)
    _ = (S.r n ^ (K.tau α / 2)) ^ (K.tau α / 2) := by
      rw [← Real.rpow_mul hr.le]
      congr 1
      ring
    _ ≤ S.bigL n ^ (K.tau α / 2) := Real.rpow_le_rpow (by positivity) hL (by positivity)
    _ ≤ S.bigL n ^ (K.tau α - K.delta1 α) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hδ2])

private theorem r_succ_eq {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (n : ℕ) :
    S.r (n + 1) = S.bigL n * S.r n := by
  have hr : S.r n ≠ 0 := by unfold ScaleParameters.r; positivity
  rw [ScaleParameters.bigL, div_mul_cancel₀ _ hr]

/-- The numerical facts hold for every large base exponent. -/
theorem eventually_densityScales (K : DimensionalConstants d) (E : ExtraConstants d) {α : ℝ}
    (hd : 3 ≤ d) (hα : 1 < α) :
    ∀ᶠ m in atTop, ∀ S : ScaleParameters K α, S.mBase = m → ∀ η Lam : ℝ,
      DensityScales ⟨K, E, α, S, η, Lam⟩ := by
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_eps_quarter K hα
  filter_upwards [eventually_density_scales K E hd hα, eventually_ge_atTop M] with m h hm S hS η Lam
  obtain ⟨h40, hb2, hb60, hn⟩ := h S hS
  have hMm : M ≤ S.mBase := hS ▸ hm
  have hδ := delta1_le_half (K := K) hd hα
  have ht := K.tau_pos hα
  refine ⟨h40, two_le_upsilon K hd hα, fun n => (hn n).1, ?_, ?_, ?_, fun n => (hn n).2 η Lam⟩
  · intro n
    have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
    have hL := halving S hd h40 hb2 n
    have hL0 : 0 < S.bigL n := by
      have hr' : 0 < S.r (n + 1) := by unfold ScaleParameters.r; positivity
      exact div_pos hr' hr
    change S.r (n + 1) ^ (K.delta1 α - K.tau α) ≤ S.r n ^ (K.delta1 α - K.tau α) / 2
    rw [r_succ_eq, Real.mul_rpow hL0.le hr.le]
    have hs : S.bigL n ^ (K.delta1 α - K.tau α) = (S.bigL n ^ (K.tau α - K.delta1 α))⁻¹ := by
      rw [← Real.rpow_neg hL0.le]
      congr 1
      ring
    rw [hs]
    have hrp := Real.rpow_pos_of_pos hr (K.delta1 α - K.tau α)
    have hinv : (S.bigL n ^ (K.tau α - K.delta1 α))⁻¹ ≤ 1 / 2 := by
      rw [← one_div, one_div_le_one_div (by linarith only [hL]) (by norm_num)]
      exact hL
    nlinarith only [hinv, hrp]
  · have hr60 := (hn 0).1
    have hr1 : 1 ≤ S.r 0 := one_le_pow₀ (by norm_num)
    have h1 : S.r 0 ^ (K.tau α / 2) ≤ S.r 0 ^ (K.tau α - K.delta1 α) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hδ.2])
    have hs : S.r 0 ^ (K.delta1 α - K.tau α) = (S.r 0 ^ (K.tau α - K.delta1 α))⁻¹ := by
      rw [← Real.rpow_neg (by linarith only [hr1])]
      congr 1
      ring
    rw [hs]
    have : (60 : ℝ) ≤ S.r 0 ^ (K.tau α - K.delta1 α) := by linarith only [h1, hr60]
    calc
      _ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [this])
      _ = 1 / 8 := by norm_num
  · intro n
    obtain ⟨_, _, h4⟩ := hM S hMm n
    have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
    have : 0 ≤ S.eps n := by
      unfold ScaleParameters.eps
      exact div_nonneg (Real.rpow_nonneg hr.le _) (by norm_num)
    linarith only [h4, this]

end IsotropicDrift.Construction

end
