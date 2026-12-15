/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.RadialKernel
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
import PDEFoundation.Analysis.Inequalities.Trudinger.Shells
import PDEFoundation.Measure.BallMaximalStrongNorm
import PDEFoundation.Sobolev.Inequalities.ConvexRieszOperator

/-!
# Critical (L^2) bound for the order-one Riesz potential

The potential controls oscillation on annular patches. The proof
splits the kernel at a radius chosen from the (L^2) norm of the datum and
the ball maximal function, then uses the strong (L^2) maximal bound.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

private noncomputable def kernel (x y : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d))

/-- The extended nonnegative order-one Riesz potential on the native vector carrier. -/
@[expose] noncomputable def rieszLIntegral (g : Vec d → ℝ) (x : Vec d) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d)) * ENNReal.ofReal (g y)

/-- The extended potential of a measurable representative is measurable. -/
theorem measurable_rieszLIntegral {g : Vec d → ℝ} (hg : Measurable g) :
    Measurable (rieszLIntegral g) := by
  have heq : rieszLIntegral g = lintegralRieszOn (Set.univ : Set (Vec d))
      (fun x => ENNReal.ofReal (g x)) := by
    funext x
    unfold rieszLIntegral lintegralRieszOn
    rw [Measure.restrict_univ]
  rw [heq]
  exact measurable_lintegralRieszOn _ hg.ennreal_ofReal.aemeasurable

private theorem measurable_kernel (x : Vec d) : Measurable (kernel x) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_vecEuclideanNorm.comp (continuous_const.sub continuous_id)).measurable.pow_const _)

private theorem eLpNorm_two_eq_lintegral_ofReal_sq {g : Vec d → ℝ}
    (hg : Measurable g) (hgn : ∀ y, 0 ≤ g y) :
    eLpNorm g 2 volume = (∫⁻ y, ENNReal.ofReal (g y) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hgn _)]

private theorem setLIntegral_le_ballMax_mul_volume {g : Vec d → ℝ} (hgn : ∀ y, 0 ≤ g y)
    (x : Vec d) {m ρ : ℝ} (hρ : 0 < ρ)
    (hm : uncenteredBallMaximal g x ≤ ENNReal.ofReal m) :
    ∫⁻ y in euclideanBall x ρ, ENNReal.ofReal (g y) ≤
      ENNReal.ofReal m * volume (euclideanBall x ρ) := by
  have hx : x ∈ euclideanBall x ρ := by
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hρ, sub_self,
      (vecEuclideanNorm_eq_zero_iff.mpr rfl)]
    exact hρ
  have h := (lintegralAverage_le_uncenteredBallMaximal g hρ hx).trans hm
  simp only [abs_of_nonneg (hgn _)] at h
  have hpos := volume_euclideanBall_pos x hρ
  have hfin := volume_euclideanBall_ne_top x hρ.le
  calc
    _ = volume (euclideanBall x ρ) *
        ((volume (euclideanBall x ρ))⁻¹ *
          ∫⁻ y in euclideanBall x ρ, ENNReal.ofReal (g y)) := by
        rw [ENNReal.mul_inv_cancel_left hpos.ne' hfin]
    _ ≤ volume (euclideanBall x ρ) * ENNReal.ofReal m := mul_le_mul_right h _
    _ = _ := mul_comm _ _

private theorem lintegral_far_le (hd : 3 ≤ d) (x : Vec d) {g : Vec d → ℝ}
    (hg : Measurable g) (hgn : ∀ y, 0 ≤ g y) {ε n : ℝ} (hε : 0 < ε) (_hn : 0 ≤ n)
    (hN : eLpNorm g 2 volume ≤ ENNReal.ofReal n) :
    ∫⁻ y in (euclideanBall x ε)ᶜ, kernel x y * ENNReal.ofReal (g y) ≤
      ENNReal.ofReal (((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal / (d - 2))
        ^ (1 / (2 : ℝ)) * ε ^ (1 - (d : ℝ) / 2) * n) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hbase : 0 ≤ (d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal / (d - 2) :=
    div_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg) (by linarith)
  let S := (euclideanBall x ε)ᶜ
  have hk2 : ∫⁻ y in S, kernel x y ^ (2 : ℝ) =
      ENNReal.ofReal (((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal / (d - 2)) *
        ε ^ (2 - (d : ℝ))) := by
    calc
      _ = ∫⁻ y in (euclideanBall x ε)ᶜ,
          ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (2 - 2 * (d : ℝ))) := by
        refine lintegral_congr fun y => ?_
        rw [kernel, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _) (by norm_num),
          ← Real.rpow_mul (vecEuclideanNorm_nonneg _)]
        congr 2
        ring
      _ = _ := by
        rw [lintegral_riesz_sq_outside_ball hd x hε]
        congr 1
        ring
  calc
    _ ≤ (∫⁻ y in S, kernel x y ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫⁻ y in S, ENNReal.ofReal (g y) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
        (measurable_kernel x).aemeasurable hg.ennreal_ofReal.aemeasurable
    _ ≤ (∫⁻ y in S, kernel x y ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * eLpNorm g 2 volume := by
      rw [eLpNorm_two_eq_lintegral_ofReal_sq hg hgn]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)) _
    _ ≤ (∫⁻ y in S, kernel x y ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * ENNReal.ofReal n :=
      mul_le_mul_right hN _
    _ = _ := by
      rw [hk2, ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg hbase (Real.rpow_nonneg hε.le _)) (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hbase (Real.rpow_nonneg hε.le _)) _),
        Real.mul_rpow hbase (Real.rpow_nonneg hε.le _),
        ← Real.rpow_mul hε.le, show (2 - (d : ℝ)) * (1 / 2) = 1 - d / 2 by ring]

private theorem balance_powers {d n m : ℝ} (hd : 2 < d) (hn : 0 < n) (hm : 0 < m) :
    (n / m) ^ (2 / d) * m = n ^ (2 / d) * m ^ (1 - 2 / d) ∧
    ((n / m) ^ (2 / d)) ^ (1 - d / 2) * n = n ^ (2 / d) * m ^ (1 - 2 / d) := by
  constructor
  · rw [Real.div_rpow hn.le hm.le, Real.rpow_sub hm, Real.rpow_one]
    ring
  · have hα : 2 / d * (1 - d / 2) = 2 / d - 1 := by field_simp
    rw [← Real.rpow_mul (div_nonneg hn.le hm.le), hα, Real.div_rpow hn.le hm.le,
      Real.rpow_sub hn, Real.rpow_one, div_eq_mul_inv (n ^ (2 / d) / n),
      ← Real.rpow_neg hm.le]
    rw [show -(2 / d - 1) = 1 - 2 / d by ring]
    field_simp

private noncomputable def nearConstant (d : ℕ) : ℝ :=
  (2 : ℝ) ^ d * (volume (euclideanBall (0 : Vec d) 1)).toReal

private noncomputable def farConstant (d : ℕ) : ℝ :=
  ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal / (d - 2)) ^ (1 / (2 : ℝ))

private theorem rieszLIntegral_le_of_pos (hd : 3 ≤ d) {g : Vec d → ℝ}
    (hg : Measurable g) (hgn : ∀ y, 0 ≤ g y) (x : Vec d) {n m : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hN : eLpNorm g 2 volume ≤ ENNReal.ofReal n)
    (hM : uncenteredBallMaximal g x ≤ ENNReal.ofReal m) :
    rieszLIntegral g x ≤ ENNReal.ofReal ((nearConstant d + farConstant d) *
      n ^ (2 / (d : ℝ)) * m ^ (1 - 2 / (d : ℝ))) := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  let ε := (n / m) ^ (2 / (d : ℝ))
  have hε : 0 < ε := Real.rpow_pos_of_pos (div_pos hn hm) _
  let B := euclideanBall x ε
  have hB : MeasurableSet B := measurableSet_euclideanBall _ _
  have hnear := Trudinger.lintegral_near_le (by omega) x hε hm.le hg.ennreal_ofReal
    (fun ρ hρ => setLIntegral_le_ballMax_mul_volume hgn x hρ hM)
  have hfar := lintegral_far_le hd x hg hgn hε hn.le hN
  have hU := volume_euclideanBall_ne_top (0 : Vec d) zero_le_one
  have hSplit :
      rieszLIntegral g x = (∫⁻ y in B, kernel x y * ENNReal.ofReal (g y)) +
        ∫⁻ y in Bᶜ, kernel x y * ENNReal.ofReal (g y) :=
    (lintegral_add_compl _ hB).symm
  rw [hSplit]
  refine (add_le_add hnear hfar).trans_eq ?_
  have hN' : ENNReal.ofReal ((2 : ℝ) ^ d * ε * m) * volume (euclideanBall (0 : Vec d) 1) =
      ENNReal.ofReal ((2 : ℝ) ^ d * ε * m * (volume (euclideanBall (0 : Vec d) 1)).toReal) := by
    symm
    rw [ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) ^ d * ε * m by positivity), ENNReal.ofReal_toReal hU]
  rw [hN', ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have hn' : ε * m = n ^ (2 / (d : ℝ)) * m ^ (1 - 2 / (d : ℝ)) :=
    (balance_powers hd' hn hm).1
  have hm' : ε ^ (1 - (d : ℝ) / 2) * n = n ^ (2 / (d : ℝ)) * m ^ (1 - 2 / (d : ℝ)) :=
    (balance_powers hd' hn hm).2
  have hnearAlg : (2 : ℝ) ^ d * ε * m * (volume (euclideanBall (0 : Vec d) 1)).toReal =
      nearConstant d * (ε * m) := by unfold nearConstant; ring
  change _ + farConstant d * ε ^ (1 - (d : ℝ) / 2) * n = _
  rw [hnearAlg, hn', mul_assoc (farConstant d), hm']
  ring

private theorem rieszLIntegral_le (hd : 3 ≤ d) {g : Vec d → ℝ}
    (hg : Measurable g) (hgn : ∀ y, 0 ≤ g y) (x : Vec d)
    (hN : eLpNorm g 2 volume ≠ ∞) (hM : uncenteredBallMaximal g x ≠ ∞) :
    rieszLIntegral g x ≤
      ENNReal.ofReal (nearConstant d + farConstant d) *
      eLpNorm g 2 volume ^ (2 / (d : ℝ)) *
      uncenteredBallMaximal g x ^ (1 - 2 / (d : ℝ)) := by
  let n := (eLpNorm g 2 volume).toReal
  let m := (uncenteredBallMaximal g x).toReal
  let θ := 2 / (d : ℝ)
  let C := nearConstant d + farConstant d
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : 0 < 1 - θ := by
    dsimp [θ]
    exact sub_pos.mpr ((div_lt_one (by linarith)).2 hd')
  have hC : 0 ≤ C := by
    unfold C nearConstant farConstant
    have h : 0 < (d : ℝ) - 2 := sub_pos.mpr hd'
    positivity
  have hn := ENNReal.ofReal_toReal hN
  have hm := ENNReal.ofReal_toReal hM
  change ENNReal.ofReal n = eLpNorm g 2 volume at hn
  change ENNReal.ofReal m = uncenteredBallMaximal g x at hm
  have hn0 : 0 ≤ n := ENNReal.toReal_nonneg
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  rw [← hn, ← hm, ENNReal.ofReal_rpow_of_nonneg hn0 hθ.le,
    ENNReal.ofReal_rpow_of_nonneg hm0 hθ'.le,
    ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (C * (n + t) ^ θ * (m + t) ^ (1 - θ))
  have hcont : Continuous F := ENNReal.continuous_ofReal.comp
    ((continuous_const.mul ((Real.continuous_rpow_const hθ.le).comp
      (continuous_const.add continuous_id))).mul
        ((Real.continuous_rpow_const hθ'.le).comp (continuous_const.add continuous_id)))
  have hlimit : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (C * n ^ θ * m ^ (1 - θ)))) := by
    simpa only [ContinuousWithinAt, F, add_zero] using hcont.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)
  apply ge_of_tendsto hlimit
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  refine rieszLIntegral_le_of_pos hd hg hgn x
    (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg ht')
    (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg ht') ?_ ?_
  · rw [← hn]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ht'.le)
  · rw [← hm]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ht'.le)

/-- Multiplication of a nonnegative field by a constant factors out of its finite-exponent norm. -/
theorem eLpNorm_ennreal_const_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} (hf : Measurable f) {p c : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    eLpNorm (fun x => c * f x) p μ = c * eLpNorm f p μ := by
  have hpos := ENNReal.toReal_pos hp hp'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp' (hf.const_mul c).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp' hf.aestronglyMeasurable]
  simp only [enorm_eq_self]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
  rw [lintegral_const_mul _ (hf.pow_const _), ENNReal.mul_rpow_of_nonneg _ _
    (one_div_nonneg.mpr hpos.le), ← ENNReal.rpow_mul, mul_one_div_cancel hpos.ne', ENNReal.rpow_one]

/-- Strong (L^2)-to-critical-Sobolev bound for the order-one Riesz potential. -/
theorem exists_rieszLIntegral_two_bound (hd : 3 ≤ d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {g : Vec d → ℝ}, Measurable g → (∀ y, 0 ≤ g y) →
      MemLp g 2 volume →
      eLpNorm (rieszLIntegral g) (ENNReal.ofReal (sobolevConjugate d 2)) volume ≤
        C * eLpNorm g 2 volume := by
  let θ := 2 / (d : ℝ)
  let K := ENNReal.ofReal (nearConstant d + farConstant d)
  let M := ENNReal.ofReal (2 * (((3 : ℝ) ^ d * 2 / (2 - 1)) ^ (1 / (2 : ℝ))))
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ' : 0 < 1 - θ := by
    dsimp [θ]
    exact sub_pos.mpr ((div_lt_one (by linarith)).2 hd')
  refine ⟨K * M ^ (1 - θ), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by dsimp [M]; finiteness), ?_⟩
  intro g hg hgn hg2
  let N := eLpNorm g 2 volume
  let F := uncenteredBallMaximal g
  have hFmeas : Measurable F := measurable_uncenteredBallMaximal g
  have hM : eLpNorm F 2 volume ≤ M * N := by
    have hu : MemLp g (ENNReal.ofReal 2) volume := by simpa only [ENNReal.ofReal_ofNat] using hg2
    simpa only [ENNReal.ofReal_ofNat] using eLpNorm_uncenteredBallMaximal_le g (by norm_num) hu
  have hF : MemLp F 2 volume :=
    hM.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg2.eLpNorm_lt_top)
  have hFpow : (∫⁻ x, F x ^ (2 : ℝ)) < ∞ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hF.eLpNorm_lt_top
    simpa only [enorm_eq_self, ENNReal.toReal_ofNat] using h
  have hm : ∀ᵐ x ∂volume, F x ≠ ∞ := by
    filter_upwards [ae_lt_top (hFmeas.pow_const (2 : ℝ)) hFpow.ne] with x hx
    intro he
    rw [he, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hx
    exact (lt_irrefl _) hx
  have hJ := measurable_rieszLIntegral hg
  have hq0 := sobolevConjugate_pos (by norm_num : (0 : ℝ) < 2) hd'
  have hp : (ENNReal.ofReal (sobolevConjugate d 2)) * ENNReal.ofReal (1 - θ) = 2 := by
    have hpow : sobolevConjugate d 2 * (1 - θ) = 2 := by
      unfold sobolevConjugate θ
      field_simp [ne_of_gt (show 0 < (d : ℝ) - 2 from sub_pos.mpr hd'),
        ne_of_gt (show 0 < (d : ℝ) from by linarith)]
    rw [← ENNReal.ofReal_mul (sobolevConjugate_pos (by norm_num) hd').le, hpow, ENNReal.ofReal_ofNat]
  calc
    _ ≤ eLpNorm (fun x => (K * N ^ θ) * F x ^ (1 - θ))
        (ENNReal.ofReal (sobolevConjugate d 2)) volume := by
      apply eLpNorm_mono_enorm_ae hJ.aestronglyMeasurable
      filter_upwards [hm] with x hx
      simp only [enorm_eq_self]
      exact rieszLIntegral_le hd hg hgn x hg2.eLpNorm_ne_top hx
    _ = (K * N ^ θ) * (eLpNorm F 2 volume) ^ (1 - θ) := by
      rw [eLpNorm_ennreal_const_mul
        (hFmeas.pow_const (1 - θ)) (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top]
      congr 1
      simpa only [enorm_eq_self, hp] using
        eLpNorm_enorm_rpow (p := ENNReal.ofReal (sobolevConjugate d 2))
          F hFmeas.aestronglyMeasurable hθ'
    _ ≤ (K * N ^ θ) * (M * N) ^ (1 - θ) :=
      mul_le_mul_right (ENNReal.rpow_le_rpow hM hθ'.le) _
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ'.le]
      calc
        _ = K * M ^ (1 - θ) * (N ^ θ * N ^ (1 - θ)) := by ring
        _ = _ := by
          rw [← ENNReal.rpow_add_of_nonneg θ (1 - θ) hθ.le hθ'.le,
            show θ + (1 - θ) = 1 by ring, ENNReal.rpow_one]

end IsotropicDrift.Foundations.Poincare
