/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.KernelSize
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.Convolution
import PDEFoundation.Measure.EuclideanRadialPowerLp

/-!
# Order-zero bounds for the supported potential

The kernel bound following Section 4 of an earlier version (e.homotopy) gives pointwise integrability
for the manuscript's exponent p = 2d.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.DeRham

open PDE

private theorem measurable_rayWeight {d : ℕ} {θ : Vec d → ℝ} (hθ : Measurable θ) :
    Measurable (fun xz : Vec d × Vec d => rayWeight θ xz.1 xz.2) := by
  have hm : Measurable (fun p : (Vec d × Vec d) × ℝ =>
      p.2 * (1 + p.2) ^ (d - 2) * θ (p.1.1 + p.2 • (p.1.1 - p.1.2))) := by
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem measurable_rayKernel_apply {d : ℕ} {θ : Vec d → ℝ}
    (hθ : Measurable θ) (i : Fin d) :
    Measurable (fun p : Vec d × Vec d => rayKernel θ p.1 p.2 i) := by
  change Measurable (fun p : Vec d × Vec d =>
    rayWeight θ p.1 p.2 * (p.1 i - p.2 i))
  exact (measurable_rayWeight hθ).mul
    (((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd))

/-- Each potential entry is measurable for Borel current and averaging density. -/
theorem measurable_skewHomotopy_apply {d : ℕ} {θ : Vec d → ℝ} {J : Vec d → Vec d}
    (hθ : Measurable θ) (hJ : Measurable J) (i j : Fin d) :
    Measurable (fun x => skewHomotopy θ J x i j) := by
  have hcoord (k : Fin d) : Measurable (fun p : Vec d × Vec d => J p.2 k) :=
    (measurable_pi_apply k).comp (hJ.comp measurable_snd)
  have h := ((measurable_rayKernel_apply hθ i).mul (hcoord j)).sub
    ((measurable_rayKernel_apply hθ j).mul (hcoord i))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The truncated Riesz majorant of the undifferentiated kernel. -/
@[expose] noncomputable def truncatedRayMajorant {d : ℕ} (r : ℝ) (w : Vec d) : ℝ :=
  (euclideanBall (0 : Vec d) r).indicator
    (fun u : Vec d => vecEuclideanNorm u ^ ((1 : ℝ) - d)) w

/-- The truncated Riesz majorant is nonnegative. -/
theorem truncatedRayMajorant_nonneg {d : ℕ} (r : ℝ) (w : Vec d) :
    0 ≤ truncatedRayMajorant r w := by
  unfold truncatedRayMajorant
  exact indicator_nonneg (fun _ _ => Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _) _

/-- The majorant belongs to the conjugate space required for pointwise
evaluation whenever its power is locally integrable. -/
theorem memLp_truncatedRayMajorant {d : ℕ} (hd : 0 < d)
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (hqd : -(d : ℝ) < (1 - d) * q) :
    MemLp (truncatedRayMajorant (d := d) r) (ENNReal.ofReal q) volume := by
  exact ((memLp_indicator_iff_restrict (isOpen_euclideanBall (0 : Vec d) r).measurableSet).2
    ((memLp_vecEuclideanNorm_rpow_euclideanBall_iff hd hr hq).2 hqd))

/-- Pointwise majorization of the skew integrand on an enclosing round ball. -/
theorem ray_entry_bound {d : ℕ} {θ : Vec d → ℝ} {J : Vec d → Vec d}
    {c x z : Vec d} {R M : ℝ} (hd : 2 ≤ d) (hR : 0 < R) (hM : 0 ≤ M)
    (hx : x ∈ euclideanBall c R) (hθ : Function.support θ ⊆ euclideanBall c R)
    (hθM : ∀ y, |θ y| ≤ M) (hJ : Function.support J ⊆ euclideanBall c R)
    (i j : Fin d) :
    |rayKernel θ x z i * J z j - rayKernel θ x z j * J z i| ≤
      (2 * (M * (2 * R)^2 * (4 * R)^(d - 2))) *
        (vecEuclideanNorm (J z) * truncatedRayMajorant (3 * R) (x - z)) := by
  have hnonneg : 0 ≤ (2 * (M * (2 * R)^2 * (4 * R)^(d - 2))) *
      (vecEuclideanNorm (J z) * truncatedRayMajorant (3 * R) (x - z)) :=
    mul_nonneg (by positivity)
      (mul_nonneg (vecEuclideanNorm_nonneg _) (truncatedRayMajorant_nonneg _ _))
  by_cases hzs : z ∈ Function.support J
  · by_cases hne : x = z
    · subst z
      simpa [rayKernel] using hnonneg
    have hz := hJ hzs
    have hdist := vecEuclideanNorm_sub_le_ball_diameter hR hx hz
    have hw : x - z ∈ euclideanBall 0 (3 * R) := by
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), sub_zero]
      linarith
    have he : truncatedRayMajorant (3 * R) (x - z) =
        (vecEuclideanNorm (x - z)^(d - 1))⁻¹ := by
      have hn : (1 : ℝ) - d = -((d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        ring
      rw [truncatedRayMajorant, indicator_of_mem hw, hn,
        Real.rpow_neg (vecEuclideanNorm_nonneg _), Real.rpow_natCast]
    have hk := vecEuclideanNorm_rayKernel_le hd hR hM hx hz hne hθ hθM
    have hprod (k l : Fin d) : |rayKernel θ x z k * J z l| ≤
        vecEuclideanNorm (rayKernel θ x z) * vecEuclideanNorm (J z) := by
      rw [abs_mul]
      exact mul_le_mul (abs_apply_le_vecEuclideanNorm _ _) (abs_apply_le_vecEuclideanNorm _ _)
        (abs_nonneg _) (vecEuclideanNorm_nonneg _)
    calc
      _ ≤ |rayKernel θ x z i * J z j| + |rayKernel θ x z j * J z i| := abs_sub _ _
      _ ≤ _ + _ := add_le_add (hprod i j) (hprod j i)
      _ ≤ _ := by
        rw [he, ← two_mul]
        have h := mul_le_mul_of_nonneg_right hk (vecEuclideanNorm_nonneg (J z))
        rw [div_eq_mul_inv] at h
        exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  · have hz0 : J z = 0 := Function.notMem_support.mp hzs
    simpa only [hz0, Pi.zero_apply, mul_zero, sub_self, abs_zero] using hnonneg

/-- For conjugate exponents with (d−1)q < d, each potential entry has an
integrable kernel section on the ball and a uniform pointwise norm bound. -/
private theorem integrable_skewHomotopy_integrand_and_enorm_le_aux
    {d : ℕ} {θ : Vec d → ℝ} {J : Vec d → Vec d} {c x : Vec d} {R M q : ℝ}
    {p : ℝ≥0∞} [p.HolderConjugate (ENNReal.ofReal q)]
    (hd : 2 ≤ d) (hR : 0 < R) (hM : 0 ≤ M) (hq : 0 < q)
    (hqd : -(d : ℝ) < (1 - d) * q) (hx : x ∈ euclideanBall c R)
    (hθ : Measurable θ) (hθB : Function.support θ ⊆ euclideanBall c R)
    (hθM : ∀ y, |θ y| ≤ M) (hJB : Function.support J ⊆ euclideanBall c R)
    (hJ : MemLp (fun z => vecEuclideanNorm (J z)) p volume)
    (i j : Fin d) (hJi : AEStronglyMeasurable (fun z => J z i) volume)
    (hJj : AEStronglyMeasurable (fun z => J z j) volume) :
    Integrable (fun z => rayKernel θ x z i * J z j - rayKernel θ x z j * J z i) ∧
    ‖skewHomotopy θ J x i j‖ₑ ≤ ENNReal.ofReal (2 * (M * (2 * R)^2 * (4 * R)^(d - 2))) *
      (eLpNorm (fun z => vecEuclideanNorm (J z)) p volume *
       eLpNorm (truncatedRayMajorant (d := d) (3 * R)) (ENNReal.ofReal q) volume) := by
  let C := 2 * (M * (2 * R)^2 * (4 * R)^(d - 2))
  let g : Vec d → ℝ := truncatedRayMajorant (3 * R)
  let v : Vec d → ℝ := fun z => vecEuclideanNorm (J z)
  let F : Vec d → ℝ := fun z => rayKernel θ x z i * J z j - rayKernel θ x z j * J z i
  let B : Vec d → ℝ := fun z => v z * g (x - z)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg : MemLp g (ENNReal.ofReal q) volume :=
    memLp_truncatedRayMajorant (by omega) (by positivity) hq hqd
  have hB : Integrable B :=
    ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℝ ℝ) hJ hg x
  have hBz (z : Vec d) : 0 ≤ B z :=
    mul_nonneg (vecEuclideanNorm_nonneg _) (truncatedRayMajorant_nonneg _ _)
  have hpoint (z : Vec d) : ‖F z‖ ≤ C * B z := by
    rw [Real.norm_eq_abs]
    exact ray_entry_bound hd hR hM hx hθB hθM hJB i j
  have hm (k : Fin d) : Measurable (fun z => rayKernel θ x z k) :=
    (measurable_rayKernel_apply hθ k).comp (measurable_const.prodMk measurable_id)
  have hF : Integrable F :=
    (hB.const_mul C).mono'
      (((hm i).aestronglyMeasurable.mul hJj).sub ((hm j).aestronglyMeasurable.mul hJi))
      (ae_of_all _ hpoint)
  refine ⟨hF, ?_⟩
  have hBnorm : eLpNorm B 1 volume ≤ eLpNorm v p volume * eLpNorm g (ENNReal.ofReal q) volume := by
    have h := eLpNorm_convolution_integrand_le (p := p) (q := ENNReal.ofReal q) (r := 1)
      (L := ContinuousLinearMap.mul ℝ ℝ)
      hJ.aestronglyMeasurable hg.aestronglyMeasurable x
    calc
      eLpNorm B 1 volume ≤ _ := h
      _ ≤ _ := by
        have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by simp
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (by positivity)) (by positivity)
  calc
    _ = ‖∫ z, F z‖ₑ := rfl
    _ ≤ ∫⁻ z, ‖F z‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, ENNReal.ofReal C * ‖B z‖ₑ := by
      refine lintegral_mono fun z => ?_
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC,
        Real.norm_of_nonneg (hBz z)]
      exact ENNReal.ofReal_le_ofReal (hpoint z)
    _ = ENNReal.ofReal C * eLpNorm B 1 volume := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, eLpNorm_one_eq_lintegral_enorm hB.aestronglyMeasurable]
    _ ≤ _ := mul_le_mul_of_nonneg_left hBnorm (by positivity)

/-- For finite p > d, including p = 2d, each kernel section on the ball is
integrable and each potential entry is bounded uniformly in the observation point. -/
theorem integrable_skewHomotopy_integrand_and_enorm_le
    {d : ℕ} {θ : Vec d → ℝ} {J : Vec d → Vec d} {c x : Vec d} {R M p : ℝ}
    (hd : 2 ≤ d) (hp : (d : ℝ) < p) (hR : 0 < R) (hM : 0 ≤ M)
    (hx : x ∈ euclideanBall c R)
    (hθ : Measurable θ) (hθB : Function.support θ ⊆ euclideanBall c R)
    (hθM : ∀ y, |θ y| ≤ M) (hJB : Function.support J ⊆ euclideanBall c R)
    (hJ : MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume)
    (hJm : AEMeasurable J volume) (i j : Fin d) :
    Integrable (fun z => rayKernel θ x z i * J z j - rayKernel θ x z j * J z i) ∧
    ‖skewHomotopy θ J x i j‖ₑ ≤ ENNReal.ofReal (2 * (M * (2 * R)^2 * (4 * R)^(d - 2))) *
      (eLpNorm (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume *
       eLpNorm (truncatedRayMajorant (d := d) (3 * R))
         (ENNReal.ofReal (Real.conjExponent p)) volume) := by
  have hdp : (1 : ℝ) < p := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hconj := Real.HolderConjugate.conjExponent hdp
  have := hconj.ennrealOfReal
  have hqd : -(d : ℝ) < (1 - d) * Real.conjExponent p := by
    rw [Real.conjExponent, ← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hdp)]
    linarith only [hp]
  exact integrable_skewHomotopy_integrand_and_enorm_le_aux hd hR hM hconj.symm.pos hqd hx
    hθ hθB hθM hJB hJ i j
    ((measurable_pi_apply i).comp_aemeasurable hJm).aestronglyMeasurable
    ((measurable_pi_apply j).comp_aemeasurable hJm).aestronglyMeasurable

end IsotropicDrift.Foundations.DeRham
