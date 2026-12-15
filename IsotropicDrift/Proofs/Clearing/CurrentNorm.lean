/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.EuclideanGradient
public import PDEFoundation.Measure.BallVolume
public import PDEFoundation.Measure.NormalizedLp
import IsotropicDrift.Foundations.NeumannForms.InwardGradBound
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Norm estimates for the observation current -/

public section

open PDE Set MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem current_norm_le_add_norm_sub {G F : Vec d → Vec d} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hG : GradMemLpOn univ p G) :
    eLpNorm (fun x => vecEuclideanNorm (G x)) p volume ≤
      eLpNorm (fun x => vecEuclideanNorm (G x - F x)) p volume +
        eLpNorm (fun x => vecEuclideanNorm (F x)) p volume := by
  let D := fun x => vecEuclideanNorm (G x - F x)
  let A := fun x => vecEuclideanNorm (F x)
  have hG' : MemLp (fun x => vecEuclideanNorm (G x)) p volume := by
    simpa only [volumeOn, Measure.restrict_univ] using hG.memLp_vecEuclideanNorm
  refine (eLpNorm_mono_ae_real (g := D + A) hG'.aestronglyMeasurable (ae_of_all _ fun x => ?_)).trans
    (eLpNorm_add_le hp)
  rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
  simpa only [D, A, Pi.add_apply, sub_add_cancel] using vecEuclideanNorm_add_le (G x - F x) (F x)

/-- A current on a macroscopic ball has the exponent-lowering factor
`R^(1/4)` for the pair of exponents used in Section 8. -/
theorem current_norm_three_le {d : ℕ} (hd : 3 ≤ d) {x : Vec d} {R A : ℝ}
    (hR : 0 < R) (hA : 0 < A) {G : Vec d → Vec d}
    (hG : GradMemLpOn univ (ENNReal.ofReal (12 * (d : ℝ) / (4 * d - 3))) G)
    (hS : Function.support G ⊆ euclideanBall x (A * R)) :
    GradMemLpOn univ 3 G ∧
      eLpNorm (fun x => vecEuclideanNorm (G x)) 3 volume ≤
        (volume (euclideanBall 0 (1 : ℝ) : Set (Vec d))) ^ (1 / (4 * (d : ℝ))) *
          ENNReal.ofReal (A ^ (1 / 4 : ℝ)) * ENNReal.ofReal (R ^ (1 / 4 : ℝ)) *
          eLpNorm (fun x => vecEuclideanNorm (G x))
            (ENNReal.ofReal (12 * (d : ℝ) / (4 * d - 3))) volume := by
  let t : ℝ := 12 * (d : ℝ) / (4 * d - 3)
  let B := euclideanBall x (A * R)
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : (3 : ℝ) ≤ t := by
    dsimp [t]
    rw [le_div_iff₀ (by linarith only [hdR])]
    linarith
  have hExp : (3 : ℝ≥0∞) ≤ ENNReal.ofReal t := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal ht
  have hV : volume B ≠ ∞ := volume_euclideanBall_ne_top _ (mul_pos hA hR).le
  have hGp (i : Fin d) : MemLp (fun y => G y i) (ENNReal.ofReal t) volume := by
    simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using hG i
  have hgm : MemLp (fun y => vecEuclideanNorm (G y)) (ENNReal.ofReal t) volume := by
    simpa only [volumeOn, Measure.restrict_univ] using hG.memLp_vecEuclideanNorm
  refine ⟨fun i => ?_, ?_⟩
  · rw [MemLpOn, volumeOn, Measure.restrict_univ]
    exact (hGp i).mono_exponent_of_measure_support_ne_top
      (fun y hy => congrFun (Function.notMem_support.mp (fun h => hy (hS h))) i) hV hExp
  · have hSupp : Function.support (fun y => vecEuclideanNorm (G y)) ⊆ B := by
      intro y hy
      apply hS
      intro he
      exact hy (vecEuclideanNorm_eq_zero_iff.mpr he)
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B) hExp
      (hgm.restrict B).aestronglyMeasurable
    simp only [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset hgm.aestronglyMeasurable hSupp, ENNReal.toReal_ofNat,
      ] at h
    rw [ENNReal.toReal_ofReal (show 0 ≤ t by linarith only [ht])] at h
    have hex : 1 / 3 - 1 / t = 1 / (4 * (d : ℝ)) := by
      dsimp [t]
      field_simp
      ring
    rw [hex, show B = euclideanBall x (A * R) from rfl,
      volume_euclideanBall_eq_unit_mul_of_pos x (mul_pos hA hR), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    have he : (d : ℝ) * (1 / (4 * (d : ℝ))) = 1 / 4 := by field_simp
    rw [he, Real.mul_rpow hA.le hR.le, ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)] at h
    dsimp only [t] at h
    exact h.trans_eq (by ac_rfl)

/-- Hölder's inequality for the native Euclidean vector pairing. -/
theorem abs_setIntegral_vecDot_le_conjugate_norms {U : Set (Vec d)}
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {F G : Vec d → Vec d}
    (hF : GradMemLpOn U (ENNReal.ofReal p) F) (hG : GradMemLpOn U (ENNReal.ofReal q) G) :
    |∫ x in U, vecDot (F x) (G x)| ≤
      (eLpNormOn U (ENNReal.ofReal p) (fun x => vecEuclideanNorm (F x))).toReal *
        (eLpNormOn U (ENNReal.ofReal q) (fun x => vecEuclideanNorm (G x))).toReal := by
  let P := ENNReal.ofReal p
  let Q := ENNReal.ofReal q
  let : ENNReal.HolderConjugate P Q := hpq.ennrealOfReal
  let f := fun x => vecEuclideanNorm (F x)
  let g := fun x => vecEuclideanNorm (G x)
  have hf : MemLpOn U P f := hF.memLp_vecEuclideanNorm
  have hg : MemLpOn U Q g := hG.memLp_vecEuclideanNorm
  have hInt (a b : Vec d → ℝ) (ha : MemLpOn U P a) (hb : MemLpOn U Q b) :
      Integrable (fun x => a x * b x) (volumeOn U) :=
    memLp_one_iff_integrable.mp (ha.fun_mul (r := 1) hb)
  have hdot : Integrable (fun x => vecDot (F x) (G x)) (volumeOn U) := by
    unfold vecDot
    exact integrable_finsetSum _ (fun i _ => hInt _ _ (hF i) (hG i))
  have hg' : MemLp g (ENNReal.ofReal (Real.conjExponent p)) (volumeOn U) := by
    rw [hpq.conjExponent_eq]
    exact hg
  calc
    _ ≤ ∫ x in U, |vecDot (F x) (G x)| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun x => vecDot (F x) (G x)) (μ := volumeOn U)
    _ ≤ ∫ x in U, f x * g x := integral_mono hdot.abs (hInt _ _ hf hg)
      (fun x => abs_vecDot_le_vecEuclideanNorm_mul (F x) (G x))
    _ ≤ |∫ x in U, f x * g x| := le_abs_self _
    _ ≤ _ := by
      simpa only [eLpNormOn, hpq.conjExponent_eq] using
        Foundations.NeumannForms.abs_integral_mul_le_eLpNorm hpq.lt hf hg'

end IsotropicDrift.Construction
