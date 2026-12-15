/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments5.ZCover
public import IsotropicDrift.Proofs.Moments5.CellCount
public import IsotropicDrift.Proofs.Moments5.NormTools
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The drift term of `l.truncation` on `Z` (Section 14)

"Covering `Z` by unmarked cells, the drift term of the lemma is at most
`C T₀ R (ε_h/r_h + T₀ ‖Δ‖) ≤ C + C T₀² R ‖Δ‖`." Here the real-variable core: if a nonnegative function
`fl` (the flux magnitude) satisfies `fl ≤ S (e + T₀ Δ)` on `Z ⊆ V`, with `‖e‖_{L̲^{2d}(q)} ≤ E` on the
cells meeting `Z`, then `|Z|^{1/(2d)} ‖fl‖_{L^{2d}(Z)} ≤ 4 R S (E + T₀ ‖Δ‖_{L̲^{2d}(4U)})`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem sparse_ofReal_two_mul (d : ℕ) : ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_natCast]; push_cast; rfl

/-- **The drift term on `Z`.** -/
theorem sparse_drift_Z (hd : 0 < d) {xU : Vec d} {r R Rs T0 S E : ℝ} (hr : 0 < r) (hRs0 : 0 < Rs)
    (hrR : r ≤ R / 20) (hRs : Rs ≤ 19 / 10 * R) (hS : 0 ≤ S) (hT0 : 0 ≤ T0) (hE : 0 ≤ E)
    {Z : Set (Vec d)} (hZm : MeasurableSet Z) (hZV : Z ⊆ Metric.ball xU Rs)
    (en Δn fl : Vec d → ℝ) (hen0 : ∀ x, 0 ≤ en x) (hΔ0 : ∀ x, 0 ≤ Δn x)
    (hen : AEStronglyMeasurable en (volume.restrict Z))
    (hΔfin : avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) Δn ≠ ∞)
    (hflm : AEStronglyMeasurable fl (volume.restrict Z))
    (hfl : ∀ x ∈ Z, |fl x| ≤ S * (en x + T0 * Δn x))
    (hcells : ∀ j, (momCell r j ∩ Z).Nonempty →
      avgLpNorm (2 * d : ℕ) (momCell r j) en ≤ ENNReal.ofReal E) :
    (volume Z).toReal ^ (1 / (2 * (d : ℝ))) *
        (eLpNorm fl (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict Z)).toReal ≤
      4 * R * S * (E + T0 * (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) Δn).toReal) := by
  have hR : 0 < R := by linarith only [hr, hrR]
  have hp : 2 * d ≠ 0 := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sparse_ofReal_two_mul]
  set A : ℝ := Real.sqrt (4 * R) with hA
  have hA0 : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hAA : A * A = 4 * R := Real.mul_self_sqrt (by positivity)
  set X := (avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) Δn).toReal with hX
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  have hexp : (1 : ℝ) / ((2 * d : ℕ) : ℝ) = 1 / (2 * (d : ℝ)) := by push_cast; rfl
  -- the cube `4U`
  have hvA : volume (IsotropicDrift.cube xU (4 * R)) = ENNReal.ofReal ((4 * R) ^ d) :=
    sparse_volume_cube xU (by positivity)
  have hcubeBall : IsotropicDrift.cube xU (4 * R) = Metric.ball xU (4 * R / 2) :=
    sparse_cube_eq_ball xU (by positivity)
  have hZcube : Z ⊆ IsotropicDrift.cube xU (4 * R) := by
    intro z hz
    rw [hcubeBall]
    exact Metric.ball_subset_ball (by linarith only [hRs, hR]) (hZV hz)
  -- (1) the volume of `Z`
  have hvZ : (volume Z).toReal ^ (1 / (2 * (d : ℝ))) ≤ A := by
    have h1 : (volume Z).toReal ≤ (4 * R) ^ d := by
      have := ENNReal.toReal_mono (by rw [hvA]; exact ENNReal.ofReal_ne_top)
        (measure_mono hZcube)
      rwa [hvA, ENNReal.toReal_ofReal (by positivity)] at this
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg h1 (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hA, Real.sqrt_eq_rpow]
    congr 1; field_simp
  -- (2) the norm of `e` on `Z`
  obtain ⟨J, hJZ, hJcov, hJcard⟩ := sparse_cells_cover hr xU (t := Rs) hRs0.le (Z := Z)
    (fun x hx i => by
      have := norm_le_pi_norm (x - xU) i
      rw [Real.norm_eq_abs] at this
      have h2 := hZV hx
      rw [Metric.mem_ball, dist_eq_norm] at h2
      exact lt_of_le_of_lt this h2)
  have hen_le : eLpNorm en (2 * d : ℕ) (volume.restrict Z) ≤ ENNReal.ofReal (A * E) := by
    refine (sparse_eLp_cover_cells hp hr J hJcov hE (fun j hj => hcells j (hJZ j hj)) hen).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hE)
    have h1 : (J.card : ℝ) * r ^ d ≤ (4 * R) ^ d := by
      calc (J.card : ℝ) * r ^ d ≤ (2 * Rs / r + 2) ^ d * r ^ d :=
            mul_le_mul_of_nonneg_right hJcard (by positivity)
        _ = (2 * Rs + 2 * r) ^ d := by
            rw [← mul_pow]; congr 1; field_simp
        _ ≤ (4 * R) ^ d := pow_le_pow_left₀ (by positivity) (by linarith only [hRs, hrR, hR]) d
    rw [hexp]
    refine (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hA, Real.sqrt_eq_rpow]
    congr 1; field_simp
  -- (3) the norm of `Δ` on `Z`
  have hΔ_le : eLpNorm Δn (2 * d : ℕ) (volume.restrict Z) ≤ ENNReal.ofReal (A * X) := by
    have hU0 : volume (IsotropicDrift.cube xU (4 * R)) ≠ 0 := by
      rw [hvA]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hUt : volume (IsotropicDrift.cube xU (4 * R)) ≠ ∞ := by rw [hvA]; exact ENNReal.ofReal_ne_top
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hZcube)).trans ?_
    rw [sparse_eLp_eq hU0 hUt, hvA]
    have hfin : avgLpNorm (2 * d : ℕ) (IsotropicDrift.cube xU (4 * R)) Δn =
        ENNReal.ofReal X := (ENNReal.ofReal_toReal hΔfin).symm
    rw [hfin, hexp, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hX0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hA, Real.sqrt_eq_rpow]
    refine le_of_eq ?_
    congr 1; field_simp
  -- (4) the flux
  have hflux : eLpNorm fl (2 * d : ℕ) (volume.restrict Z) ≤
      ENNReal.ofReal (S * (A * E + T0 * (A * X))) := by
    have hae : ∀ᵐ x ∂volume.restrict Z, ‖fl x‖ ≤ S * ‖(en + T0 • Δn) x‖ := by
      filter_upwards [ae_restrict_mem hZm] with x hx
      have := hfl x hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (add_nonneg (hen0 x) (mul_nonneg hT0 (hΔ0 x)))]
      exact this
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hflm hae _).trans ?_
    have hsum : eLpNorm (en + T0 • Δn) (2 * d : ℕ) (volume.restrict Z) ≤
        ENNReal.ofReal (A * E) + ENNReal.ofReal T0 * ENNReal.ofReal (A * X) := by
      have hp1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (by omega : 1 ≤ 2 * d)
      refine (eLpNorm_add_le hp1).trans (add_le_add hen_le ?_)
      refine le_trans (eLpNorm_const_smul_le (c := T0) (f := Δn)) ?_
      rw [Real.enorm_eq_ofReal hT0]
      exact mul_le_mul_right hΔ_le _
    refine (mul_le_mul_right hsum _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hT0, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hS]
  have hfl_real : (eLpNorm fl (2 * d : ℕ) (volume.restrict Z)).toReal ≤
      S * (A * E + T0 * (A * X)) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hflux
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hpow : 0 ≤ (volume Z).toReal ^ (1 / (2 * (d : ℝ))) := by positivity
  calc (volume Z).toReal ^ (1 / (2 * (d : ℝ))) *
        (eLpNorm fl (2 * d : ℕ) (volume.restrict Z)).toReal
      ≤ A * (S * (A * E + T0 * (A * X))) :=
        mul_le_mul hvZ hfl_real ENNReal.toReal_nonneg hA0.le
    _ = (A * A) * S * (E + T0 * X) := by ring
    _ = 4 * R * S * (E + T0 * X) := by rw [hAA]

end IsotropicDrift.Construction

end
