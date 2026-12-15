/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.UnitCore.VolumePowers
import IsotropicDrift.Foundations.UnitCore.ForcedCorrection
import IsotropicDrift.Foundations.UnitCore.ForceScale

/-!
# Applying the additive estimate at the repair scale

The support balls supply the volume gain, (i) controls multiplication by
the density, and (T2) supplies the ordinary drift norm. The calculation
gives the exact cap r^(-2.60 τ) in Section 13.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift

private theorem volume_support_bound {d J : ℕ} (hd : 0 < d)
    {Z : Set (Vec d)} (z : Fin J → Vec d) (ρ : Fin J → ℝ) {a W₀ : ℝ}
    (ha : 0 < a) (hW : (J : ℝ) ≤ W₀) (hρ : ∀ j, 0 ≤ ρ j ∧ ρ j ≤ a)
    (hZ : Z ⊆ ⋃ j, euclideanBall (z j) (4 * ρ j)) :
    (volume Z).toReal ^ (1 / (2 * (d : ℝ))) ≤
      ((volume (euclideanBall (0 : Vec d) 1)).toReal ^ (1 / (2 * (d : ℝ))) *
        (4 : ℝ) ^ (1 / 2 : ℝ)) * W₀ ^ (1 / (2 * (d : ℝ))) * a ^ (1 / 2 : ℝ) := by
  let R := 4 * a
  let V := volume (euclideanBall (0 : Vec d) R)
  have hR : 0 < R := mul_pos (by norm_num) ha
  have hfinite : V ≠ ∞ := volume_euclideanBall_ne_top _ hR.le
  have hvol : volume Z ≤ ∑ _j : Fin J, V := by
    refine (measure_mono hZ).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      _ ≤ volume (euclideanBall (z j) R) :=
        measure_mono (euclideanBall_mono (mul_nonneg (by norm_num) (hρ j).1)
          (mul_le_mul_of_nonneg_left (hρ j).2 (by norm_num)))
      _ = V := by rw [volume_euclideanBall_eq_unit_mul_of_pos _ hR]
                  exact (volume_euclideanBall_eq_unit_mul_of_pos _ hR).symm
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => hfinite) hvol
  rw [ENNReal.toReal_sum (fun _ _ => hfinite)] at hreal
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hreal
  have hvol' : (volume Z).toReal ≤ W₀ * V.toReal :=
    hreal.trans (mul_le_mul_of_nonneg_right hW ENNReal.toReal_nonneg)
  have hW₀ : 0 ≤ W₀ := (Nat.cast_nonneg J).trans hW
  calc
    _ ≤ (W₀ * V.toReal) ^ (1 / (2 * (d : ℝ))) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hvol' (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hW₀ ENNReal.toReal_nonneg]
      change _ * (volume (euclideanBall (0 : Vec d) R)).toReal ^ (1 / (2 * (d : ℝ))) = _
      rw [volume_ball_power_two_dim hd (0 : Vec d) hR]
      dsimp only [R]
      rw [Real.mul_rpow (by norm_num) ha.le]
      ring

/-- The zero-trace forced correction of the paper, with the quantitative
cap from e.rep.caps and e.rep.sizes. The threshold is fixed before the
stage data. -/
theorem eventually_exists_scaled_correction (d : ℕ) (hd : 3 ≤ d)
    (Λ C_count : ℝ) (hΛ : 0 ≤ Λ) (hCount : 0 ≤ C_count) (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ r : ℝ in atTop,
    ∀ (T L ε r_max W₀ A : ℝ), 0 < T → r ≤ T → T ^ (τ / 2) ≤ L →
      0 ≤ ε → ε ≤ 0.0001 * T ^ (-τ) →
      0 < r_max → 4 * r_max ≤ 0.01 * r ^ (-(2.25 * τ)) * T →
      1 ≤ W₀ → W₀ ≤ C_count * Real.log r →
      0 ≤ A → A ≤ r ^ (0.0005 * τ) →
    ∀ (U E Z : Set (Vec d)), IsOpen U → Bornology.IsBounded U →
      MeasurableSet E → MeasurableSet Z → Z ⊆ E → E ⊆ U →
    ∀ (J : ℕ) (z : Fin J → Vec d) (ρ : Fin J → ℝ), (J : ℝ) ≤ W₀ → (∀ j, 0 ≤ ρ j ∧ ρ j ≤ r_max) →
      Z ⊆ (⋃ j, euclideanBall (z j) (4 * ρ j)) →
    ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ → IsBoundedCoercive a U κ M →
      (∀ᵐ x ∂volumeOn E, ∀ v : Vec d,
        (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
      (∀ w : H10Function U,
        (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Z)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn E)).toReal) →
    ∀ F : Vec d → Vec d, MemDriftLpOn U F → (∀ᵐ x ∂volumeOn (U \ Z), F x = 0) →
      T ^ (1 / 2 : ℝ) *
        (eLpNorm (fun x => vecEuclideanNorm (F x)) (driftExponent d) (volumeOn U)).toReal ≤
          2 * ε * L ^ (-(5 / 4 : ℝ)) →
    ∀ u : H1Function U, (∀ᵐ x ∂volumeOn U, |u x| ≤ A) →
    ∃ v : H10Function U,
      IsWeakDivergenceFormH10SolutionOn a U v.toH1Function 0 (fun x => u x • F x) ∧
        ∀ᵐ x ∂volumeOn U, |v x| ≤ r ^ (-(2.60 * τ)) := by
  obtain ⟨C, hC, hsol⟩ := exists_forced_correction_bound d hd
  let β := (volume (euclideanBall (0 : Vec d) 1)).toReal ^ (1 / (2 * (d : ℝ))) * (4 : ℝ) ^ (1 / 2 : ℝ)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  let C' := 2 * C * Λ * β
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  filter_upwards [eventually_forced_scale_le d hd C' C_count hC' hCount τ hτ] with r hscale
  intro T L ε r_max W₀ A hT hrT hL hε hε' hmax hmax' hW hW' hA hA' U E Z hU hUb hEm hZm hZE hEU
    J z ρ hJ hρ hZ a κ M hκ ha hSharp hSob F hF hzero hT2 u hu
  let p := driftExponent d
  let μ := volumeOn U
  let ν := volumeOn Z
  let P := fun x => u x • F x
  let f := fun x => vecEuclideanNorm (F x)
  have hν : ν ≤ μ := Measure.restrict_mono_set volume (hZE.trans hEU)
  have hP : AEStronglyMeasurable P μ := u.memL2.aestronglyMeasurable.smul hF.1
  have hf' : MemLp (A • f) p μ := hF.2.const_smul A
  have hdom : ∀ᵐ x ∂μ, ‖vecEuclideanNorm (P x)‖ ≤ ‖(A • f) x‖ := by
    filter_upwards [hu] with x hx
    change ‖vecEuclideanNorm (u x • F x)‖ ≤ ‖A * vecEuclideanNorm (F x)‖
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
      Real.norm_of_nonneg (mul_nonneg hA (vecEuclideanNorm_nonneg _)), vecEuclideanNorm_smul]
    exact mul_le_mul_of_nonneg_right hx (vecEuclideanNorm_nonneg _)
  have hPLp : MemLp (fun x => vecEuclideanNorm (P x)) p μ :=
    hf'.mono (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hP) hdom
  have hzero' : ∀ᵐ x ∂volumeOn (U \ Z), P x = 0 :=
    hzero.mono fun x hx => by simp only [P, hx, smul_zero]
  let Q := (eLpNorm f p μ).toReal
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hnorm : (eLpNorm (fun x => vecEuclideanNorm (P x)) p ν).toReal ≤ A * Q := by
    have hh := ENNReal.toReal_mono (hf'.mono_measure hν).eLpNorm_ne_top
      (eLpNorm_mono_ae (hPLp.aestronglyMeasurable.mono_measure hν) (ae_mono hν hdom))
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hA] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hF.2.eLpNorm_ne_top
      (eLpNorm_mono_measure _ hν)) hA)
  obtain ⟨v, hv, hvb⟩ := hsol U E Z hU hUb hEm hZm hZE hEU a κ M Λ hκ hΛ ha hSharp hSob P hP hPLp hzero'
  refine ⟨v, hv, ?_⟩
  have hvolume := volume_support_bound (by omega : 0 < d) z ρ hmax hJ hρ hZ
  have hQ' : r_max ^ (1 / 2 : ℝ) * Q ≤ (r_max / T) ^ (1 / 2 : ℝ) * (2 * ε * L ^ (-(5 / 4 : ℝ))) := by
    calc
      _ = (r_max / T) ^ (1 / 2 : ℝ) * (T ^ (1 / 2 : ℝ) * Q) := by
        rw [Real.div_rpow hmax.le hT.le, ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hT _).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hT2 (Real.rpow_nonneg (div_nonneg hmax.le hT.le) _)
  refine hvb.mono fun x hx => hx.trans ?_
  calc
    _ ≤ (C * Λ) * (β * W₀ ^ (1 / (2 * (d : ℝ))) * r_max ^ (1 / 2 : ℝ)) * (A * Q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hvolume (by positivity)) hnorm ENNReal.toReal_nonneg (by positivity)
    _ = (C * Λ * β * W₀ ^ (1 / (2 * (d : ℝ))) * A) * (r_max ^ (1 / 2 : ℝ) * Q) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hQ' (by positivity)).trans
      ((show _ = C' * W₀ ^ (1 / (2 * (d : ℝ))) * A * (r_max / T) ^ (1 / 2 : ℝ) *
          ε * L ^ (-(5 / 4 : ℝ)) by dsimp only [C']; ring).trans_le
        (hscale T L ε r_max W₀ A hrT hL hε hε' hmax.le hmax' hW hW' hA hA'))

end IsotropicDrift.Foundations.UnitCore
