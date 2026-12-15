/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Foundations.HarnackCore.BallTools
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# `L^{2d}` norm of a bounded field on a subset of a ball (Section 11)

`‖g‖_{L^{2d}(D)} ≤ |D|^{1/(2d)} ‖g‖_∞` and `|D|^{1/(2d)} ≤ c_d r^{1/2}` for `D ⊆ B_r(x)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The volume of the unit ball, as a real number. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ := (volume (eBall (0 : PDE.Vec d) 1)).toReal

theorem unitBallVolume_nonneg (d : ℕ) : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg

theorem aesm_vecEuclideanNorm_of_memLp {S : Set (PDE.Vec d)} {q : ℝ≥0∞} {G : PDE.Vec d → PDE.Vec d}
    (hG : VecMemLp q S G) :
    AEStronglyMeasurable (fun x => PDE.vecEuclideanNorm (G x)) (volume.restrict S) := by
  have h : ∀ i, AEStronglyMeasurable (fun x => G x i) (volume.restrict S) :=
    fun i => (hG i).aestronglyMeasurable
  have hs : AEStronglyMeasurable (fun x => ∑ i, (G x i) ^ 2) (volume.restrict S) :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (h i).pow 2
  have := Real.continuous_sqrt.comp_aestronglyMeasurable hs
  simpa only [PDE.vecEuclideanNorm, PDE.vecNormSq_eq_sum_sq] using this

/-- `‖g‖_{L^{2d}(D)} ≤ (ω_d)^{1/(2d)} r^{1/2} G` for `D ⊆ B_r(c)` and `|g| ≤ G` a.e. on `D`. -/
theorem vecLpNorm_le_of_sup (hd : 0 < d) {D : Set (PDE.Vec d)} (hDm : MeasurableSet D)
    {c : PDE.Vec d} {r G : ℝ}
    (hr : 0 < r) (hD : D ⊆ eBall c r) {g : PDE.Vec d → PDE.Vec d}
    (hg2 : VecMemLp (2 * d : ℕ) D g)
    (hg : ∀ᵐ x ∂volume, x ∈ D → PDE.vecEuclideanNorm (g x) ≤ G) :
    vecLpNorm (2 * d : ℕ) D g ≤
      ENNReal.ofReal ((unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * r ^ (1 / 2 : ℝ) * G) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  unfold vecLpNorm
  have hae : ∀ᵐ x ∂volume.restrict D, ‖PDE.vecEuclideanNorm (g x)‖ ≤ G := by
    have h1 := (ae_restrict_iff' hDm).mpr hg
    exact h1.mono fun x hx => by rwa [Real.norm_of_nonneg (PDE.vecEuclideanNorm_nonneg _)]
  refine (eLpNorm_le_of_ae_bound (aesm_vecEuclideanNorm_of_memLp hg2) hae).trans ?_
  have hvol : (volume.restrict D) Set.univ ≤ ENNReal.ofReal (r ^ d * unitBallVolume d) := by
    rw [Measure.restrict_apply_univ]
    refine (measure_mono hD).trans ?_
    rw [volume_eBall_scale (0 : PDE.Vec d) c one_pos hr, div_one, unitBallVolume,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (volume_eBall_ne_top _ _)]
  have hexp : (((2 * d : ℕ) : ℝ≥0∞).toReal)⁻¹ = 1 / (2 * (d : ℝ)) := by
    simp
  rw [hexp]
  calc (volume.restrict D) Set.univ ^ (1 / (2 * (d : ℝ))) * ENNReal.ofReal G
      ≤ (ENNReal.ofReal (r ^ d * unitBallVolume d)) ^ (1 / (2 * (d : ℝ))) * ENNReal.ofReal G := by
        gcongr
    _ = ENNReal.ofReal ((unitBallVolume d) ^ (1 / (2 * (d : ℝ))) * r ^ (1 / 2 : ℝ) * G) := by
        have hω := unitBallVolume_nonneg d
        have hrd : 0 ≤ r ^ d * unitBallVolume d := mul_nonneg (pow_nonneg hr.le d) hω
        have hexp0 : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) := by positivity
        have hfac : 0 ≤ unitBallVolume d ^ (1 / (2 * (d : ℝ))) * r ^ (1 / 2 : ℝ) :=
          mul_nonneg (Real.rpow_nonneg hω _) (Real.rpow_nonneg hr.le _)
        rw [ENNReal.ofReal_rpow_of_nonneg hrd hexp0, ← ENNReal.ofReal_mul (Real.rpow_nonneg hrd _)]
        congr 1
        rw [Real.mul_rpow (by positivity) (unitBallVolume_nonneg d),
          ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        have : (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 := by field_simp
        rw [this]
        ring

end IsotropicDrift.Construction

end
