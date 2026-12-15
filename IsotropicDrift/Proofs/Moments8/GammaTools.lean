/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsBigOGammaOne
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
import IsotropicDrift.Foundations.DriftLimit.LDrift
import IsotropicDrift.Foundations.MomentComb.Sizes
import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Proofs.Moments8.Tiles
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# `Γ₁` bounds of the normalized norms of the drift increments (Section 14)

`e.mom.sizes`: "Let `j ≥ 0` and tile an integer-centered cube `Q'` of side `ℓ` by the at most
`3^d max(1, ℓ/r_j)^d` cubes `x + r_j □₀` … Minkowski's inequality for the moment of order `p/(2d)`
over the tiles and Lemma `l.drift` bound the `p`-th moment of `‖Δ_j‖_{L̲^{2d}(Q')}` … Markov's
inequality … gives the first bound in
`‖Δ_j‖_{L̲^{2d}(Q')} ≤ O_{Γ₁}(C η r_j^{-α} max(1, r_j/ℓ)^{1/2})`,
`r_0 ‖b_{m_0}‖_{L̲^{2d}(4u)} ≤ O_{Γ₁}(C η r_0)`."

* `mom8_cube_gamma`: the first bound, for `b_{m'} - b_m` on `cube z ℓ`, from `l_drift` and
  `comparison_sizes` (the tiles are the `(2q+1)^d` cubes of `mom8_exists_grid`);
* `mom8_base_gamma`: the second bound, from the first bound of `l_drift` on the concentric cube of
  side `3^{m+2} ⊇ 4u` at the restriction cost `(9/4)^{1/2} = 3/2`;
* `mom8_gamma_mono`, `mom8_gamma_scale`: monotonicity in `A` and multiplication by a constant.

The constants depend on `d` only.
-/

public section

open MeasureTheory IsotropicDrift.DriftLimit IsotropicDrift.Foundations.MomentComb
open scoped ENNReal

namespace IsotropicDrift.Moments8

variable {d : ℕ}

/-- `O_{Γ₁}(A)` is monotone in `A`. -/
theorem mom8_gamma_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞}
    {A A' : ℝ} (h : IsBigOGammaOne P X A) (hA : A ≤ A') : IsBigOGammaOne P X A' := by
  intro t ht
  refine le_trans (measure_mono ?_) (h t ht)
  intro ω hω
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hA (zero_le_one.trans ht))) hω

/-- A nonnegative real multiple of the real part of an `O_{Γ₁}(A)` variable is `O_{Γ₁}(cA)`. -/
theorem mom8_gamma_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ≥0∞}
    {A c : ℝ} (hc : 0 ≤ c) (h : IsBigOGammaOne P Y A) :
    IsBigOGammaOne P (fun ω => ENNReal.ofReal (c * (Y ω).toReal)) (c * A) := by
  intro t ht
  refine le_trans (measure_mono ?_) (h t ht)
  intro ω hω
  have hω : ENNReal.ofReal (t * (c * A)) < ENNReal.ofReal (c * (Y ω).toReal) := hω
  rcases hc.eq_or_lt with rfl | hc0
  · simp at hω
  · have h1 : ENNReal.ofReal (c * (Y ω).toReal) ≤ ENNReal.ofReal c * Y ω := by
      rw [ENNReal.ofReal_mul hc]
      exact mul_le_mul_right ENNReal.ofReal_toReal_le _
    have h2 : ENNReal.ofReal (t * (c * A)) = ENNReal.ofReal c * ENNReal.ofReal (t * A) := by
      rw [← ENNReal.ofReal_mul hc]; congr 1; ring
    have h3 := lt_of_lt_of_le (h2 ▸ hω) h1
    exact lt_of_mul_lt_mul_left h3 bot_le

private theorem mom8_rpow_pow_neg (α : ℝ) (m : ℕ) :
    ((3 : ℝ) ^ m) ^ (-α) = (3 : ℝ) ^ (-(α * m)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

/-- **e.mom.sizes, first bound** (Section 14): `‖b_{m'} - b_m‖_{L̲^{2d}(z + ℓ □₀)}` is
`O_{Γ₁}(C η r^{-α} max(1, r/ℓ)^{1/2})`, `r = 3^m`, `C = C(d)`. -/
theorem mom8_cube_gamma (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 1 < α → ∀ lam η : ℝ, 0 < lam → 0 < η →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
        IsRandomEnvironment a bs → ScaleDecomposition P lam η α a bs →
        ∀ m m' : ℕ, m ≤ m' → ∀ (z : Fin d → ℤ) (ℓ : ℝ), 0 < ℓ →
          IsBigOGammaOne P
            (fun ω => avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ℓ)
              (fun x => PDE.vecEuclideanNorm (bs m' ω x - bs m ω x)))
            (C * (η * lam) * ((3 : ℝ) ^ m) ^ (-α) * (max 1 (((3 : ℝ) ^ m) / ℓ)) ^ (1 / 2 : ℝ)) := by
  have hd0 : 0 < d := by omega
  obtain ⟨Cb, hCb, hl⟩ := l_drift d hd
  obtain ⟨C, hC, hsz⟩ := comparison_sizes d (by omega) Cb hCb
  refine ⟨C, hC, ?_⟩
  intro α hα lam η hlam hη Ω _ P _ a bs henv hscale m m' hmm z ℓ hℓ
  have hr : (0 : ℝ) < 3 ^ m := by positivity
  have hv : Measurable (Function.uncurry fun ω x =>
      PDE.vecEuclideanNorm (bs m' ω x - bs m ω x)) :=
    (PDE.continuous_vecEuclideanNorm (d := d)).measurable.comp ((henv.2 m').sub (henv.2 m))
  obtain ⟨q, hq1, hq2⟩ := mom8_exists_grid hr hℓ
  have hzero : ∀ A : ℝ, IsBigOGammaOne P (fun _ : Ω => (0 : ℝ≥0∞)) A := by
    intro A t ht
    simp
  have key := hsz P (Finset.univ : Finset (Fin d → Fin (2 * q + 1))) ((3 : ℝ) ^ m) ℓ 1
    (η * lam) α
    (fun j ω => avgLpNorm (2 * d : ℕ) (cube (latticePoint (tileCenter z m q j)) (3 ^ m))
      (fun x => PDE.vecEuclideanNorm (bs m' ω x - bs m ω x)))
    (fun ω => avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ℓ)
      (fun x => PDE.vecEuclideanNorm (bs m' ω x - bs m ω x)))
    (fun _ => 0) (fun _ => 0) hr hℓ one_pos (mul_pos hη hlam)
    (fun j _ => measurable_avgLpNorm_sections hv hd0 _)
    (measurable_avgLpNorm_sections hv hd0 _).aemeasurable
    (fun j _ => by
      have h := (hl α hα lam η hlam hη Ω P a bs henv hscale m m' hmm
        (tileCenter z m q j)).2
      rwa [mom8_rpow_pow_neg])
    (hzero _) (by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ)) hq2 d
      push_cast at h ⊢
      exact h)
    (fun ω => mom8_avgLp_pow_le_tiles hd0 z m q hℓ hq1
      (hv.comp measurable_prodMk_left)) (fun ω => by simp)
  exact key.1

/-- **e.mom.sizes, second bound** (Section 14): `‖b_m‖_{L̲^{2d}(4 · 3^m cube)}` is
`O_{Γ₁}(C₀ η λ)`, `C₀ = (3/2) C_β(d)`: the first bound of `l_drift` on the concentric cube of side
`3^{m+2} ⊇ 4u`, at restriction cost `(9/4)^{1/2}`. -/
theorem mom8_base_gamma (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 1 < α → ∀ lam η : ℝ, 0 < lam → 0 < η →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d),
        IsRandomEnvironment a bs → ScaleDecomposition P lam η α a bs →
        ∀ (m : ℕ) (z : Fin d → ℤ),
          IsBigOGammaOne P
            (fun ω => avgLpNorm (2 * d : ℕ) (cube (latticePoint z) (4 * (3 : ℝ) ^ m))
              (fun x => PDE.vecEuclideanNorm (bs m ω x)))
            (C * (η * lam)) := by
  have hd0 : 0 < d := by omega
  obtain ⟨Cb, hCb, hl⟩ := l_drift d hd
  refine ⟨(3 / 2) * Cb, by positivity, ?_⟩
  intro α hα lam η hlam hη Ω _ P _ a bs henv hscale m z
  have h0 := (hl α hα lam η hlam hη Ω P a bs henv hscale m m le_rfl z).1
  intro t ht
  refine le_trans (measure_mono ?_) (h0 t ht)
  intro ω hω
  have hω : ENNReal.ofReal (t * (3 / 2 * Cb * (η * lam))) <
      avgLpNorm (2 * d : ℕ) (cube (latticePoint z) (4 * (3 : ℝ) ^ m))
        (fun x => PDE.vecEuclideanNorm (bs m ω x)) := hω
  have hr : (0 : ℝ) < 3 ^ m := by positivity
  have hres := avgLpNorm_cube_le hd0 (latticePoint z) (R := 4 * (3 : ℝ) ^ m)
    (S := (3 : ℝ) ^ (m + 2)) (by positivity)
    (by rw [pow_add]; nlinarith only [hr]) (fun x => PDE.vecEuclideanNorm (bs m ω x))
  have hratio : (((3 : ℝ) ^ (m + 2)) / (4 * 3 ^ m)) ^ (1 / 2 : ℝ) = 3 / 2 := by
    rw [show ((3 : ℝ) ^ (m + 2)) / (4 * 3 ^ m) = (3 / 2) ^ 2 by
      rw [pow_add]; field_simp; norm_num]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
  rw [hratio] at hres
  have h2 : ENNReal.ofReal (t * (3 / 2 * Cb * (η * lam))) =
      ENNReal.ofReal (3 / 2) * ENNReal.ofReal (t * (Cb * (η * lam))) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have h3 := lt_of_lt_of_le hω hres
  rw [h2] at h3
  exact lt_of_mul_lt_mul_left h3 bot_le

end IsotropicDrift.Moments8

end
