/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.BallGreen
public import IsotropicDrift.Foundations.NewtonGreen.GreenGradient
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Kelvin reflection of a source across the sphere

For a source `g` on an annular set `A ⊂ B_R(c) \ B_{R/2}(c)` the image part of the
Dirichlet Green potential is the Newtonian potential of the reflected density
`q ↦ g(q*) (R/|q - c|)^{d+2}` on the reflected set, and the reflection does not
increase the `L^p` norm for `p ≥ 2`. This reduces the boundary part of the
`W^{2,p}` estimate on a ball to the whole-space estimate.
-/

public section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

private theorem vecNormSq_pos_of_ne {c v : Vec d} (hv : v ≠ c) : 0 < vecNormSq (v - c) :=
  lt_of_le_of_ne (vecNormSq_nonneg _) fun h =>
    hv (sub_eq_zero.mp (vecNormSq_eq_zero h.symm))

private theorem vecNormSq_kelvinPole_sub {c v : Vec d} {R : ℝ} (hv : v ≠ c) :
    vecNormSq (kelvinPole c R v - c) = R ^ 4 / vecNormSq (v - c) := by
  have hq := (vecNormSq_pos_of_ne hv).ne'
  rw [kelvinPole, add_sub_cancel_left, vecNormSq_smul]
  field_simp

private theorem kelvinPole_ne_center {c v : Vec d} {R : ℝ} (hR : 0 < R) (hv : v ≠ c) :
    kelvinPole c R v ≠ c := by
  intro h
  have h' := vecNormSq_kelvinPole_sub (R := R) hv
  rw [h, sub_self] at h'
  have h0 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
  rw [h0] at h'
  exact (div_pos (pow_pos hR 4) (vecNormSq_pos_of_ne hv)).ne h'

/-- Kelvin reflection in a sphere is an involution away from the centre. -/
theorem kelvinPole_kelvinPole {c v : Vec d} {R : ℝ} (hR : 0 < R) (hv : v ≠ c) :
    kelvinPole c R (kelvinPole c R v) = v := by
  have hq := (vecNormSq_pos_of_ne hv).ne'
  have h : R ^ 2 / vecNormSq (kelvinPole c R v - c) * (R ^ 2 / vecNormSq (v - c)) = 1 := by
    rw [vecNormSq_kelvinPole_sub hv]
    field_simp
  rw [show kelvinPole c R (kelvinPole c R v) =
      c + (R ^ 2 / vecNormSq (kelvinPole c R v - c)) • (kelvinPole c R v - c) from rfl,
    show kelvinPole c R v - c = (R ^ 2 / vecNormSq (v - c)) • (v - c) from
      add_sub_cancel_left _ _]
  rw [show vecNormSq ((R ^ 2 / vecNormSq (v - c)) • (v - c)) =
      vecNormSq (kelvinPole c R v - c) by
    rw [kelvinPole, add_sub_cancel_left], smul_smul, h, one_smul, add_sub_cancel]

private noncomputable def kelvinMatrix (c : Vec d) (R : ℝ) (v : Vec d) : Mat d :=
  (R ^ 2 / vecNormSq (v - c)) •
    (1 + replicateCol Unit ((-2 / vecNormSq (v - c)) • (v - c)) *
      replicateRow Unit (v - c))

private theorem abs_det_kelvinMatrix {c v : Vec d} {R : ℝ} (hv : v ≠ c) :
    |(kelvinMatrix c R v).det| = (R ^ 2 / vecNormSq (v - c)) ^ d := by
  have hq := vecNormSq_pos_of_ne hv
  have hdot : (v - c) ⬝ᵥ ((-2 / vecNormSq (v - c)) • (v - c)) = -2 := by
    rw [dotProduct_smul, smul_eq_mul]
    change -2 / vecNormSq (v - c) * vecNormSq (v - c) = -2
    rw [div_mul_cancel₀ _ hq.ne']
  rw [kelvinMatrix, det_smul, det_one_add_replicateCol_mul_replicateRow, hdot,
    Fintype.card_fin, abs_mul, abs_pow, abs_of_nonneg (div_nonneg (sq_nonneg R) hq.le)]
  norm_num

private theorem hasFDerivAt_kelvinPole {c v : Vec d} {R : ℝ} (hv : v ≠ c) :
    HasFDerivAt (kelvinPole c R)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (kelvinMatrix c R v))) v := by
  have hq := (vecNormSq_pos_of_ne hv).ne'
  refine hasFDerivAt_pi'' fun i => ?_
  have hu : HasFDerivAt (fun w : Vec d => w i - c i)
      (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ) v :=
    (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt.sub_const (c i)
  have hn : HasFDerivAt (fun w : Vec d => vecNormSq (w - c))
      (∑ j, (2 * (v j - c j)) • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ)) v := by
    have h : HasFDerivAt (fun w : Vec d => ∑ j, (w j - c j) * (w j - c j))
        (∑ j, ((v j - c j) • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ) +
          (v j - c j) • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ))) v :=
      HasFDerivAt.fun_sum fun j _ =>
        (((ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ).hasFDerivAt.sub_const (c j)).mul
          ((ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ).hasFDerivAt.sub_const (c j)))
    refine h.congr_fderiv (Finset.sum_congr rfl fun j _ => ?_)
    rw [← add_smul, two_mul]
  have hinv := (hasDerivAt_inv hq).comp_hasFDerivAt v hn
  have h := (((hinv.const_mul (R ^ 2)).mul hu).const_add (c i))
  have hfun : (fun w => kelvinPole c R w i) = fun w =>
      c i + R ^ 2 * ((fun t : ℝ => t⁻¹) ∘ fun w => vecNormSq (w - c)) w * (w i - c i) := by
    funext w
    simp only [kelvinPole, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Function.comp_apply, div_eq_mul_inv]
  rw [hfun]
  refine h.congr_fderiv ?_
  ext z
  simp only [Function.comp_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, _root_.sum_apply, smul_eq_mul]
  have hmul : (kelvinMatrix c R v *ᵥ z) i =
      R ^ 2 / vecNormSq (v - c) * (z i + (-2 / vecNormSq (v - c)) * (v i - c i) *
        ∑ j, (v j - c j) * z j) := by
    unfold kelvinMatrix
    rw [smul_mulVec, Pi.smul_apply, add_mulVec, Pi.add_apply, one_mulVec, smul_eq_mul]
    congr 2
    simp only [mulVec, dotProduct, mul_apply, replicateCol_apply, replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : (∑ j, 2 * (v j - c j) * z j) = 2 * ∑ j, (v j - c j) * z j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  change _ = (kelvinMatrix c R v *ᵥ z) i
  rw [hmul, hsum]
  field_simp

private theorem injOn_kelvinPole {c : Vec d} {R : ℝ} (hR : 0 < R) {A : Set (Vec d)}
    (hA : ∀ v ∈ A, v ≠ c) : InjOn (kelvinPole c R) A := by
  intro v hv w hw h
  rw [← kelvinPole_kelvinPole hR (hA v hv), h, kelvinPole_kelvinPole hR (hA w hw)]

private theorem image_kelvinPole {c : Vec d} {R : ℝ} (hR : 0 < R) {A : Set (Vec d)}
    (hA : ∀ v ∈ A, v ≠ c) :
    kelvinPole c R '' A = {c}ᶜ ∩ kelvinPole c R ⁻¹' A := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨kelvinPole_ne_center hR (hA v hv), ?_⟩
    change kelvinPole c R (kelvinPole c R v) ∈ A
    rwa [kelvinPole_kelvinPole hR (hA v hv)]
  · rintro ⟨hq, hq'⟩
    exact ⟨kelvinPole c R q, hq', kelvinPole_kelvinPole hR hq⟩

private theorem measurable_kelvinPole (c : Vec d) (R : ℝ) : Measurable (kelvinPole c R) := by
  unfold kelvinPole
  have h : Measurable fun p : Vec d => vecNormSq (p - c) :=
    (contDiff_vecNormSq.continuous.comp (continuous_id.sub continuous_const)).measurable
  exact measurable_const.add ((measurable_const.div h).smul
    (measurable_id.sub measurable_const))

/-- The reflected density of a source on `A`, supported on the reflected set. -/
@[expose] noncomputable def kelvinSource (c : Vec d) (R : ℝ) (A : Set (Vec d))
    (g : Vec d → ℝ) : Vec d → ℝ :=
  (kelvinPole c R '' A).indicator fun q =>
    g (kelvinPole c R q) * (R / vecEuclideanNorm (q - c)) ^ (d + 2)

/-- The reflected density of a measurable source is measurable. -/
theorem measurable_kelvinSource {c : Vec d} {R : ℝ} (hR : 0 < R) {A : Set (Vec d)}
    (hAm : MeasurableSet A) (hA : ∀ v ∈ A, v ≠ c) {g : Vec d → ℝ} (hg : Measurable g) :
    Measurable (kelvinSource c R A g) := by
  unfold kelvinSource
  refine Measurable.indicator ?_ ?_
  · exact (hg.comp (measurable_kelvinPole c R)).mul ((measurable_const.div
      (measurable_vecEuclideanNorm.comp (measurable_id.sub measurable_const))).pow_const _)
  · rw [image_kelvinPole hR hA]
    exact (measurableSet_singleton c).compl.inter (measurable_kelvinPole c R hAm)

/-- The reflected density is supported within distance `2R` of the centre. -/
theorem kelvinSource_eq_zero {c : Vec d} {R : ℝ} (hR : 0 < R) {A : Set (Vec d)}
    (hA : ∀ v ∈ A, R / 2 ≤ vecEuclideanNorm (v - c)) (g : Vec d → ℝ) {q : Vec d}
    (hq : q ∉ euclideanClosedBall c (2 * R)) : kelvinSource c R A g q = 0 := by
  refine indicator_of_notMem (fun h => hq ?_) _
  obtain ⟨v, hv, rfl⟩ := h
  have hvR := hA v hv
  have hv0 : v ≠ c := by
    intro h
    rw [h, sub_self] at hvR
    have h0 : vecEuclideanNorm (0 : Vec d) = 0 := by
      simp [vecEuclideanNorm, vecNormSq, vecDot]
    linarith only [hvR, h0, hR]
  rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)]
  refine (sq_le_sq₀ (vecEuclideanNorm_nonneg _) (by positivity)).mp ?_
  rw [vecEuclideanNorm_sq, vecNormSq_kelvinPole_sub hv0,
    div_le_iff₀ (vecNormSq_pos_of_ne hv0), ← vecEuclideanNorm_sq]
  have h2 : (R / 2) ^ 2 ≤ vecEuclideanNorm (v - c) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hvR 2
  calc R ^ 4 = (2 * R) ^ 2 * (R / 2) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

private theorem jacobian_weight {c v : Vec d} {R : ℝ} (hR : 0 < R) (hv : v ≠ c) :
    (R / vecEuclideanNorm (kelvinPole c R v - c)) = vecEuclideanNorm (v - c) / R := by
  have hn : 0 < vecEuclideanNorm (v - c) :=
    vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have h : vecEuclideanNorm (kelvinPole c R v - c) = R ^ 2 / vecEuclideanNorm (v - c) := by
    refine (sq_eq_sq₀ (vecEuclideanNorm_nonneg _) (by positivity)).mp ?_
    rw [vecEuclideanNorm_sq, vecNormSq_kelvinPole_sub hv, div_pow, vecEuclideanNorm_sq,
      ← pow_mul]
  rw [h]
  field_simp

/-- Reflection does not increase the `L^p` norm, `p ≥ 2`, for sources inside the ball. -/
theorem eLpNorm_kelvinSource_le {c : Vec d} {R p : ℝ} (hR : 0 < R) (hp : 2 ≤ p)
    {A : Set (Vec d)} (hAm : MeasurableSet A) (hA : ∀ v ∈ A, v ≠ c)
    (hAR : ∀ v ∈ A, vecEuclideanNorm (v - c) ≤ R) {g : Vec d → ℝ} (hg : Measurable g) :
    eLpNorm (kelvinSource c R A g) (ENNReal.ofReal p) volume ≤
      eLpNorm g (ENNReal.ofReal p) (volume.restrict A) := by
  have hp0 : 0 < p := by linarith
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hm := measurable_kelvinSource hR hAm hA hg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top
      hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  let I := kelvinPole c R '' A
  have hIm : MeasurableSet I := by
    dsimp only [I]
    rw [image_kelvinPole hR hA]
    exact (measurableSet_singleton c).compl.inter (measurable_kelvinPole c R hAm)
  have hsupp : (∫⁻ q, ‖kelvinSource c R A g q‖ₑ ^ p) =
      ∫⁻ q in I, ‖kelvinSource c R A g q‖ₑ ^ p := by
    refine (setLIntegral_eq_of_support_subset fun q hq => ?_).symm
    by_contra h
    refine hq ?_
    change ‖kelvinSource c R A g q‖ₑ ^ p = 0
    rw [show kelvinSource c R A g q = 0 from indicator_of_notMem h _, enorm_zero,
      ENNReal.zero_rpow_of_pos hp0]
  rw [hsupp, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm
    (fun v hv => (hasFDerivAt_kelvinPole (hA v hv)).hasFDerivWithinAt)
    (injOn_kelvinPole hR hA)]
  refine setLIntegral_mono (hg.enorm.pow_const p) fun v hv => ?_
  have hvc := hA v hv
  have hq := vecNormSq_pos_of_ne hvc
  have hn : 0 < vecEuclideanNorm (v - c) :=
    vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hvc)
  let t : ℝ := vecEuclideanNorm (v - c) / R
  have ht : 0 < t := div_pos hn hR
  have ht1 : t ≤ 1 := (div_le_one hR).mpr (hAR v hv)
  have hdet : |(LinearMap.toContinuousLinearMap
      (Matrix.toLin' (kelvinMatrix c R v))).det| = t ^ (-(2 * (d : ℝ))) := by
    change |LinearMap.det (Matrix.toLin' (kelvinMatrix c R v))| = _
    rw [LinearMap.det_toLin', abs_det_kelvinMatrix hvc, ← vecEuclideanNorm_sq,
      Real.rpow_neg ht.le,
      show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_mul, ← inv_pow]
    congr 1
    dsimp only [t]
    rw [div_pow, inv_div]
  have hval : kelvinSource c R A g (kelvinPole c R v) = g v * t ^ (d + 2) := by
    change (kelvinPole c R '' A).indicator _ (kelvinPole c R v) = _
    rw [indicator_of_mem (mem_image_of_mem _ hv), kelvinPole_kelvinPole hR hvc,
      jacobian_weight hR hvc]
  rw [hdet, hval, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    Real.enorm_of_nonneg (pow_nonneg ht.le _),
    ENNReal.ofReal_rpow_of_nonneg (pow_nonneg ht.le _) hp0.le, mul_left_comm,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  refine mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
  refine Real.rpow_le_one ht.le ht1 ?_
  push_cast
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith only [hp, hd]

/-- The image part of the Green derivative potential of `g` is the Newtonian
derivative potential of the reflected density. -/
theorem integral_ballGreenImageDeriv_mul_eq_newton (hd : 3 ≤ d) {c x : Vec d} {R : ℝ}
    (hR : 0 < R)
    (hx : x ∈ euclideanClosedBall c R) {A : Set (Vec d)} (hAm : MeasurableSet A)
    (hA : ∀ v ∈ A, v ≠ c) (hAB : A ⊆ euclideanBall c R) (i : Fin d) (g : Vec d → ℝ) :
    (∫ v in A, ballGreenImageDeriv c R i x v * g v) =
      -∫ q, newtonKernel (x - q) i * kelvinSource c R A g q := by
  have hIm : MeasurableSet (kelvinPole c R '' A) := by
    rw [image_kelvinPole hR hA]
    exact (measurableSet_singleton c).compl.inter (measurable_kelvinPole c R hAm)
  have hsupp : (∫ q, newtonKernel (x - q) i * kelvinSource c R A g q) =
      ∫ q in kelvinPole c R '' A, newtonKernel (x - q) i * kelvinSource c R A g q := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
    rw [show kelvinSource c R A g q = 0 from indicator_of_notMem hq _, mul_zero]
  rw [hsupp, integral_image_eq_integral_abs_det_fderiv_smul volume hAm
    (fun v hv => (hasFDerivAt_kelvinPole (hA v hv)).hasFDerivWithinAt)
    (injOn_kelvinPole hR hA), ← integral_neg]
  refine setIntegral_congr_fun hAm fun v hv => ?_
  have hvc := hA v hv
  have hvB := hAB hv
  have hq := vecNormSq_pos_of_ne hvc
  have hn : 0 < vecEuclideanNorm (v - c) :=
    vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hvc)
  let t : ℝ := vecEuclideanNorm (v - c) / R
  have ht : 0 < t := div_pos hn hR
  have hxk : x - kelvinPole c R v ≠ 0 := by
    intro h
    exact kelvinPole_notMem_closedBall hR hvc hvB (sub_eq_zero.mp h ▸ hx)
  have hdet : |(LinearMap.toContinuousLinearMap
      (Matrix.toLin' (kelvinMatrix c R v))).det| = t ^ (-(2 * (d : ℝ))) := by
    change |LinearMap.det (Matrix.toLin' (kelvinMatrix c R v))| = _
    rw [LinearMap.det_toLin', abs_det_kelvinMatrix hvc, ← vecEuclideanNorm_sq,
      Real.rpow_neg ht.le,
      show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      pow_mul, ← inv_pow]
    congr 1
    dsimp only [t]
    rw [div_pow, inv_div]
  have hval : kelvinSource c R A g (kelvinPole c R v) = g v * t ^ (d + 2) := by
    change (kelvinPole c R '' A).indicator _ (kelvinPole c R v) = _
    rw [indicator_of_mem (mem_image_of_mem _ hv), kelvinPole_kelvinPole hR hvc,
      jacobian_weight hR hvc]
  have hcoef : (vecNormSq (v - c) / R ^ 2) ^ (1 - (d : ℝ) / 2) =
      t ^ (-(2 * (d : ℝ))) * t ^ (d + 2) := by
    rw [← vecEuclideanNorm_sq, ← div_pow, ← Real.rpow_natCast t (d + 2),
      ← Real.rpow_add ht, show (vecEuclideanNorm (v - c) / R) = t from rfl,
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  have hder : ballGreenImageDeriv c R i x v =
      -((vecNormSq (v - c) / R ^ 2) ^ (1 - (d : ℝ) / 2) *
        newtonKernel (x - kelvinPole c R v) i) := by
    have hfun : (fun y => ballGreenImage c R y v) = fun y =>
        (vecNormSq (v - c) / R ^ 2) ^ (1 - (d : ℝ) / 2) *
          fundamental (y - kelvinPole c R v) :=
      funext fun y => ballGreenImage_eq_kelvin hR hvc
    rw [← euclideanCoordDeriv_ballGreenImage hR hx hvB, hfun]
    have h := ((hasFDerivAt_fundamental hd hxk).comp x
      ((hasFDerivAt_id x).sub_const (kelvinPole c R v))).const_mul
        ((vecNormSq (v - c) / R ^ 2) ^ (1 - (d : ℝ) / 2))
    have hg : fderiv ℝ fundamental (x - kelvinPole c R v) (basisVec i) =
        -newtonKernel (x - kelvinPole c R v) i :=
      congrFun (classicalGradient_fundamental hd hxk) i
    rw [(hasFDerivAt_fundamental hd hxk).fderiv] at hg
    unfold euclideanCoordDeriv
    change fderiv ℝ (fun y => (vecNormSq (v - c) / R ^ 2) ^ (1 - (d : ℝ) / 2) *
      (fundamental ∘ fun w => id w - kelvinPole c R v) y) x (basisVec i) = _
    rw [h.fderiv, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      hg, smul_eq_mul, mul_neg]
  change ballGreenImageDeriv c R i x v * g v =
    -(|(LinearMap.toContinuousLinearMap (Matrix.toLin' (kelvinMatrix c R v))).det| •
      (newtonKernel (x - kelvinPole c R v) i * kelvinSource c R A g (kelvinPole c R v)))
  rw [hder, hdet, hval, hcoef, smul_eq_mul]
  ring

end IsotropicDrift.Foundations.NewtonForms
