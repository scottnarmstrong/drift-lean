/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.MorreyGrowth
public import PDEFoundation.Analysis.Inequalities.Bridges.ExponentLowering
public import PDEFoundation.Measure.LpPower
public import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-! # Sobolev–Morrey on round balls

The Hölder exponent `1 - d / p` comes from the volume factor in Hölder's
inequality applied to the square of the Euclidean gradient. This also gives
the Lipschitz endpoint when `p = ∞`.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE MeasureTheory
open scoped ENNReal

variable {d : ℕ}

private theorem gradient_growth_bound {p : ℝ≥0∞} (hp : 2 ≤ p)
    (hβ : 0 ≤ 1 / 2 - 1 / p.toReal)
    {U : Set (Vec d)} {g : Vec d → Vec d}
    (hg : GradMemLpOn U p g) {y : Vec d} {s : ℝ} (hs : 0 < s)
    (hsub : euclideanBall y s ⊆ U) :
    (∫ x in euclideanBall y s, vecNormSq (g x)) ≤
      ((eLpNorm (fun x => vecEuclideanNorm (g x)) p (volumeOn U)).toReal *
        (volume (euclideanBall (0 : Vec d) 1)).toReal ^ (1 / 2 - 1 / p.toReal)) ^ 2 *
        s ^ ((d : ℝ) - 2 + 2 * (1 - d / p.toReal)) := by
  let V := euclideanBall y s
  let f := fun x => vecEuclideanNorm (g x)
  let β := 1 / 2 - 1 / p.toReal
  let : IsFiniteMeasure (volumeOn V) := isFiniteMeasure_volumeOn_euclideanBall y hs.le
  have hf : MemLp f p (volumeOn U) := hg.memLp_vecEuclideanNorm
  have hfV : MemLp f p (volumeOn V) := hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hfV.aestronglyMeasurable
  have huniv : volumeOn V Set.univ = volume V := by
    simp only [volumeOn, Measure.restrict_apply_univ]
  rw [huniv, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hcompare
  have hsvol : volume V ^ β ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hβ (volume_euclideanBall_ne_top y hs.le)
  have hcompareR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hfV.eLpNorm_ne_top hsvol) hcompare
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hcompareR
  have hmono := ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono (μ := volume) hsub le_rfl) (p := p))
  have hnorm :
      (eLpNorm f 2 (volumeOn V)).toReal ≤
        (eLpNorm f p (volumeOn U)).toReal * (volume V).toReal ^ β :=
    hcompareR.trans (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hpoint (x : Vec d) : vecNormSq (g x) = f x ^ 2 := (vecEuclideanNorm_sq (g x)).symm
  simp only [hpoint]
  change (∫ x in V, f x ^ 2) ≤ _
  rw [← toReal_eLpNorm_two_sq_eq_integral_sq (hfV.mono_exponent hp)]
  calc
    _ ≤ ((eLpNorm f p (volumeOn U)).toReal * (volume V).toReal ^ β) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm 2
    _ = _ := by
      have hpow : (s ^ (d : ℝ)) ^ β = s ^ ((d : ℝ) * β) :=
        (Real.rpow_mul hs.le _ _).symm
      dsimp only [V]
      rw [volume_euclideanBall_toReal_eq_unit_mul_of_pos y hs,
        ← Real.rpow_natCast s d, Real.mul_rpow (Real.rpow_nonneg hs.le _) ENNReal.toReal_nonneg, hpow]
      rw [show (eLpNorm f p (volumeOn U)).toReal *
          (s ^ ((d : ℝ) * β) * (volume (euclideanBall (0 : Vec d) 1)).toReal ^ β) =
          ((eLpNorm f p (volumeOn U)).toReal *
            (volume (euclideanBall (0 : Vec d) 1)).toReal ^ β) *
              s ^ ((d : ℝ) * β) by ring,
        mul_pow, ← Real.rpow_natCast (s ^ ((d : ℝ) * β)) 2, ← Real.rpow_mul hs.le]
      congr 2
      dsimp only [β]
      ring

/-- A W¹ᵖ function on a round ball has a Euclidean Hölder representative on
the half ball, with the gradient bound and exponent uniform over every
centre and radius. The same formula gives exponent one for `p = ∞`. -/
theorem exists_holder_on_halfBall_of_w1p (hd : 2 ≤ d) {p : ℝ≥0∞}
    (hp : (d : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : W1pFunction (euclideanBall c R) p,
        ∃ v : Vec d → ℝ,
          v =ᵐ[volumeOn (euclideanBall c (R / 2))] u.toFun ∧
          EuclideanHolderSeminormLE (euclideanBall c (R / 2)) v (1 - d / p.toReal)
            (C * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p
              (volumeOn (euclideanBall c R))).toReal) := by
  let α : ℝ := 1 - d / p.toReal
  let β : ℝ := 1 / 2 - 1 / p.toReal
  let V : ℝ := (volume (euclideanBall (0 : Vec d) 1)).toReal
  have hd₂ : (2 : ℝ≥0∞) ≤ (d : ℝ≥0∞) := by exact_mod_cast hd
  have hp₂ : (2 : ℝ≥0∞) ≤ p := hd₂.trans hp.le
  have hα : 0 < α := by
    rcases eq_or_ne p ∞ with rfl | hpt
    · norm_num [α]
    · have hpd := ENNReal.toReal_strict_mono hpt hp
      rw [ENNReal.toReal_natCast] at hpd
      have hpos : 0 < p.toReal := (by positivity : 0 < (d : ℝ)).trans hpd
      exact sub_pos.mpr ((div_lt_one₀ hpos).mpr hpd)
  have hα₁ : α ≤ 1 := sub_le_self _ (by positivity)
  have hβ : 0 ≤ β := by
    rcases eq_or_ne p ∞ with rfl | hpt
    · norm_num [β]
    · have hpr := ENNReal.toReal_mono hpt hp₂
      norm_num at hpr
      dsimp only [β]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hpr)
  have hV : 0 < V := volume_euclideanBall_toReal_pos 0 (by norm_num)
  obtain ⟨C, hC, hm⟩ := exists_morrey_growth_on_ball hd
  refine ⟨C * α⁻¹ * V ^ β, by positivity, ?_⟩
  intro c R hR u
  let B := euclideanBall c R
  let G := (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p (volumeOn B)).toReal
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  let uh : H1Function B :=
    (Ch1Bridges.W1pFunction.lower (volume_euclideanBall_ne_top c hR.le) hp₂ u).toH1Function
  obtain ⟨v, M, hvae, _, hv, hM⟩ :=
    hm α ((G * V ^ β) ^ 2) hα hα₁ (sq_nonneg _) c R hR uh (by
      intro y hy s hs hsr
      have hsub : euclideanBall y s ⊆ B := by
        apply euclideanBall_subset_of_center_norm_add_le hs hR
        have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (half_pos hR)).mp hy
        linarith only [hy', hsr]
      exact gradient_growth_bound hp₂ hβ u.gradMemLp hs hsub)
  rw [Real.sqrt_sq (mul_nonneg hG (Real.rpow_nonneg hV.le _))] at hM
  exact ⟨v, hvae, hv.mono_const (hM.trans_eq (by ring))⟩

end IsotropicDrift.Foundations.Scaling
