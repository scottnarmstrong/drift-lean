/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Foundations.DriftLimit.MomentCubes
import IsotropicDrift.Foundations.Gamma.Moments
import PDEFoundation.Geometry.EuclideanBall.Topology

/-! # Increment moments at, above and below their own scale -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.DriftLimit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {lam η α : ℝ} {a : Ω → PDE.Vec d → PDE.Mat d}
variable {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}

noncomputable def driftCubeNorm (z : Fin d → ℤ) (k : ℕ) (f : PDE.Vec d → PDE.Vec d) : ℝ≥0∞ :=
  avgLpNorm (2 * d : ℕ) (cube (latticePoint z) ((3 : ℝ) ^ k)) (fun x => PDE.vecEuclideanNorm (f x))

theorem measurable_driftCubeNorm (hd : 0 < d) {f : Ω → PDE.Vec d → PDE.Vec d}
    (hf : Measurable (Function.uncurry f)) (z : Fin d → ℤ) (k : ℕ) :
    Measurable (fun ω => driftCubeNorm z k (f ω)) :=
  measurable_avgLpNorm_sections (v := fun ω x => PDE.vecEuclideanNorm (f ω x))
    (PDE.measurable_vecEuclideanNorm.comp hf) hd _

theorem moment_increment_own (hd : 0 < d) (henv : IsRandomEnvironment a bs)
    (hscale : ScaleDecomposition P lam η α a bs) (hA : 0 ≤ η * lam)
    {p : ℝ} (hp : 1 ≤ p) (z : Fin d → ℤ) (l : ℕ) :
    moment P p (fun ω => driftCubeNorm z l (increment bs l ω)) ≤
      ENNReal.ofReal (2 * p * (η * lam * (3 : ℝ) ^ (-(α * l)))) :=
  Foundations.lintegral_rpow_le_of_tail
    (measurable_driftCubeNorm hd (measurable_increment henv.2 l) z l).aemeasurable
    (mul_nonneg hA (Real.rpow_nonneg (by norm_num) _)) ((hscale l).2 z) hp

theorem moment_increment_le_of_le (hd : 0 < d) (henv : IsRandomEnvironment a bs)
    (hscale : ScaleDecomposition P lam η α a bs) (hA : 0 ≤ η * lam)
    {p : ℝ} (hp : 2 * (d : ℝ) ≤ p) (z : Fin d → ℤ) {l k : ℕ} (hlk : l ≤ k) :
    moment P p (fun ω => driftCubeNorm z k (increment bs l ω)) ≤
      ENNReal.ofReal (2 * p * (η * lam * (3 : ℝ) ^ (-(α * l)))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact moment_avgLpNorm_le_of_tiles P hd
    (v := fun ω x => PDE.vecEuclideanNorm (increment bs l ω x))
    (PDE.measurable_vecEuclideanNorm.comp (measurable_increment henv.2 l)) hp z hlk
    (fun z' => moment_increment_own hd henv hscale hA (by linarith only [hd', hp]) z' l)

theorem triadic_ratio_rpow (m j : ℕ) :
    (((3 : ℝ) ^ (m + j)) / (3 : ℝ) ^ m) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ ((j : ℝ) / 2) := by
  rw [pow_add, mul_comm ((3 : ℝ) ^ m), mul_div_cancel_right₀ _ (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv, one_mul, div_eq_mul_inv]

theorem moment_increment_le_of_add (hd : 0 < d) (henv : IsRandomEnvironment a bs)
    (hscale : ScaleDecomposition P lam η α a bs) (hA : 0 ≤ η * lam)
    {p : ℝ} (hp : 1 ≤ p) (z : Fin d → ℤ) (m j : ℕ) :
    moment P p (fun ω => driftCubeNorm z m (increment bs (m + j) ω)) ≤
      ENNReal.ofReal (2 * p * (η * lam * (3 : ℝ) ^ (-(α * m))) *
        (3 : ℝ) ^ ((1 / 2 - α) * j)) := by
  let X (ω : Ω) := driftCubeNorm z (m + j) (increment bs (m + j) ω)
  let c : ℝ := (3 : ℝ) ^ ((j : ℝ) / 2)
  have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
  have hX : Measurable X := measurable_driftCubeNorm hd (measurable_increment henv.2 _) _ _
  have hle (ω : Ω) : driftCubeNorm z m (increment bs (m + j) ω) ≤ ENNReal.ofReal c * X ω := by
    simpa only [c, X, driftCubeNorm, triadic_ratio_rpow] using
      avgLpNorm_cube_le hd (latticePoint z) (R := (3 : ℝ) ^ m) (S := (3 : ℝ) ^ (m + j))
        (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m j))
        (fun x => PDE.vecEuclideanNorm (increment bs (m + j) ω x))
  calc
    _ ≤ moment P p (fun ω => ENNReal.ofReal c * X ω) := moment_mono P (zero_le_one.trans hp) hle
    _ = ENNReal.ofReal c * moment P p X := moment_mul P (zero_lt_one.trans_le hp) _ _ hX
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (2 * p * (η * lam * (3 : ℝ) ^ (-(α * (m + j : ℕ))))) :=
      mul_le_mul_of_nonneg_left (moment_increment_own hd henv hscale hA hp z (m + j)) bot_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul hc]
      congr 1
      dsimp [c]
      rw [Nat.cast_add, show -(α * ((m : ℝ) + j)) = -(α * m) + -(α * j) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      have hpow : (3 : ℝ) ^ ((j : ℝ) / 2) * (3 : ℝ) ^ (-(α * j)) =
          (3 : ℝ) ^ ((1 / 2 - α) * j) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        congr 1
        ring
      rw [← hpow]
      ring

end IsotropicDrift.DriftLimit
