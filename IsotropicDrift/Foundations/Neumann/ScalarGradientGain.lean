/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.SecondOrderBound
public import IsotropicDrift.Foundations.Neumann.FluxAffine
import PDEFoundation.PDE.DirichletGradientConvergence

/-!
# The subcritical gain for the scalar Neumann lift

Section 4 of an earlier version uses the gain from (L^p) into
(L^{dp/(d-p)}) for the gradient. At (p=5/2) the exponent is
(5d/(2d-5)). For the raw norms the estimate is invariant under dilation.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

private theorem self_le_conjugate {p : ℝ} (_hp : 2 ≤ p) (hpd : p < d) :
    p ≤ sobolevConjugate d p := by
  unfold sobolevConjugate
  apply (le_div_iff₀ (sub_pos.mpr hpd)).2
  nlinarith [sq_nonneg p]

private theorem exists_conjugate_gradient_bound_on_template (hd : 2 ≤ d) {a b p : ℝ}
    (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p) (hpd : p < d) :
    let U := roundAnnulus (0 : Vec d) a b
    let q := ENNReal.ofReal (sobolevConjugate d p)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H1Function U) {f : Vec d → ℝ} (_ : IsWeakSolution u f 0)
      (_ : MemLp f (ENNReal.ofReal p) (volumeOn U)),
      eLpNorm (fun x => vecEuclideanNorm (u.grad x)) q (volumeOn U) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (volumeOn U) := by
  let U := roundAnnulus (0 : Vec d) a b
  let p' := ENNReal.ofReal p
  let q' := sobolevConjugate d p
  let q := ENNReal.ofReal q'
  have hq : 2 ≤ q' := hp.trans (self_le_conjugate hp hpd)
  have hp₂ : (2 : ℝ≥0∞) ≤ p' := by
    simpa only [p', ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  have hq₂ : (2 : ℝ≥0∞) ≤ q := by
    simpa only [q, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq
  let : Fact (1 ≤ p') := ⟨one_le_two.trans hp₂⟩
  let : Fact (1 ≤ q) := ⟨one_le_two.trans hq₂⟩
  have ho : IsOpen U := isOpen_roundAnnulus ..
  have hv : 0 < volume U :=
    ho.measure_pos volume (roundAnnulus_nonempty (by omega : 0 < d) 0 ha.le hab)
  have hb := ha.trans hab
  have ht : volume U < ∞ :=
    (measure_mono (roundAnnulus_subset_ball 0 a hb)).trans_lt
      (isOpenBoundedConvexDomain_euclideanBall 0 hb).volume_lt_top
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr ht.ne
  obtain ⟨K, hK, hPoi⟩ := exists_centered_poincare_on_roundAnnulus hd ha hab
  have hPoi' (u : H1Function U) :
      (∫ x in U, (u x - integralAverage U u) ^ 2) ≤
        (Real.sqrt K) ^ 2 * ∫ x in U, vecNormSq (u.grad x) := by
    rw [Real.sq_sqrt hK]
    exact hPoi 0 u
  obtain ⟨P, hP⟩ := exists_scalarGradientResponse hv ht (Real.sqrt_nonneg _) hPoi'
  let X := (lpMean (U := U) hp).ker
  let : CompleteSpace X := (lpMean (U := U) hp).isClosed_ker.completeSpace_coe
  let J : HilbertVectorLp U q →L[ℝ] HilbertVectorLp U 2 := lpInclusion hq
  let T : X →L[ℝ] HilbertVectorLp U 2 := P.comp ((lpInclusion hp).comp X.subtypeL)
  have hT (x : X) (u : H1Function U) {f : Vec d → ℝ} (hu : IsWeakSolution u f 0)
      (hF : ⇑(x : ScalarLp U p') =ᵐ[volumeOn U] f) (hG : GradMemLpOn U q u.grad) :
      J hG.toHilbertVectorLp = T x := by
    have hE : lpInclusion hp (x : ScalarLp U p') = hu.1.toLp f := by
      apply MeasureTheory.Lp.ext
      rw [lpInclusion_coeFn]
      exact hF.trans hu.1.coeFn_toLp.symm
    change lpInclusion hq hG.toHilbertVectorLp = P (lpInclusion hp (x : ScalarLp U p'))
    rw [hE, hP hu]
    apply MeasureTheory.Lp.ext
    rw [lpInclusion_coeFn]
    exact hG.coeFn_toHilbertVectorLp.trans u.gradMemL2.coeFn_toHilbertVectorLp.symm
  have hReg {f : Vec d → ℝ} {u : H1Function U} (hu : IsWeakSolution u f 0)
      (hf : MemLp f p' (volumeOn U)) : GradMemLpOn U q u.grad :=
    hu.gradMemLpOn_sobolevConjugate_roundAnnulus_zero hd ha hab hp hpd hf
  have hR (x : X) : T x ∈ LinearMap.range J.toLinearMap := by
    let f : Vec d → ℝ := (x : ScalarLp U p')
    have hm : MeanZeroOn U f := by
      rw [MeanZeroOn, ← lpMean_apply hp (x : ScalarLp U p')]
      exact x.2
    have hf : MemLp f p' (volumeOn U) := MeasureTheory.Lp.memLp _
    obtain ⟨u, _, hu, _⟩ := exists_weakSolution_of_poincare hv ht (Real.sqrt_nonneg _) hPoi'
      (hf.mono_exponent hp₂) hm (fun _ => MemLp.zero : GradMemLpOn U 2 (0 : Vec d → Vec d))
    exact ⟨(hReg hu hf).toHilbertVectorLp, hT x u hu Filter.EventuallyEq.rfl (hReg hu hf)⟩
  obtain ⟨Q, hQ⟩ := exists_bounded_lift J (lpInclusion_injective hq) T hR
  refine ⟨‖Q‖, norm_nonneg _, fun u f hu hf => ?_⟩
  have hFm : lpMean hp (hf.toLp f) = 0 := by
    rw [lpMean_apply, integral_congr_ae hf.coeFn_toLp]
    exact hu.meanZeroOn ht
  let x : X := ⟨hf.toLp f, hFm⟩
  have hG := hReg hu hf
  have hEq : Q x = hG.toHilbertVectorLp :=
    lpInclusion_injective hq ((hQ x).trans (hT x u hu hf.coeFn_toLp hG).symm)
  have hN := Q.le_opNorm x
  rw [hEq, GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm] at hN
  change (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) q (volumeOn U)).toReal ≤
    ‖Q‖ * ‖hf.toLp f‖ at hN
  rw [← ENNReal.ofReal_toReal hG.memLp_vecEuclideanNorm.eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← MeasureTheory.Lp.norm_toLp f hf,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hN

private theorem inverse_jacobian_conjugate_factor {p R : ℝ} (hp : 2 ≤ p) (hpd : p < d)
    (hR : 0 < R) :
    ENNReal.ofReal R * (ENNReal.ofReal ((R^d)⁻¹) ^ (1 / (ENNReal.ofReal p).toReal)) =
       ENNReal.ofReal ((R^d)⁻¹) ^ (1 / (ENNReal.ofReal (sobolevConjugate d p)).toReal) := by
  have hq := sobolevConjugate_pos (by linarith : 0 < p) hpd
  have hD : (0 : ℝ) < d := by linarith
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p), ENNReal.toReal_ofReal hq.le,
    ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul hR.le]
  congr 1
  have hE (t : ℝ) : ((R ^ d)⁻¹) ^ t = R ^ (-(d : ℝ) * t) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le]
    congr 1
    ring
  rw [hE, hE]
  calc
    _ = R ^ (1 : ℝ) * R ^ (-(d : ℝ) * (1 / p)) := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_add hR]
      congr 1
      rw [one_div, one_div, inv_sobolevConjugate (by linarith : 0 < p) hpd]
      field_simp [hD.ne']
      ring

/-- The scalar lift on any scaled annulus gains the subcritical Sobolev
exponent with the same bound as on the centered template. -/
theorem exists_scalar_gradient_conjugate_bound_on_scaled_roundAnnulus
    (hd : 2 ≤ d) {a b p : ℝ} (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p) (hpd : p < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ} (_ : 0 < R),
      let U := roundAnnulus z (R * a) (R * b)
      ∀ (u : H1Function U) {f : Vec d → ℝ} (_ : IsWeakSolution u f 0)
        (_ : MemLp f (ENNReal.ofReal p) (volumeOn U)),
        eLpNorm (fun x => vecEuclideanNorm (u.grad x))
            (ENNReal.ofReal (sobolevConjugate d p)) (volumeOn U) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) (volumeOn U) := by
  obtain ⟨C, hC, hTemplate⟩ := exists_conjugate_gradient_bound_on_template hd ha hab hp hpd
  refine ⟨C, hC, fun z R hR => ?_⟩
  dsimp only
  rw [← translate_roundAnnulus z, ← smul_roundAnnulus_zero hR]
  intro u f hu hf
  let q := ENNReal.ofReal (sobolevConjugate d p)
  let k := ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / q.toReal)
  have hk : 0 < k := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
  have hkTop : k ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  obtain ⟨v, hv, hsol⟩ := hu.pullback_affine z hR
  have hzero : (fun x => (0 : Vec d → Vec d) (R • x + z)) = 0 := by
    funext x
    exact (Pi.zero_apply (M := fun _ : Vec d => Vec d) (R • x + z))
  rw [hzero] at hsol
  have hf' := ((memLp_comp_affine_iff z hR f).mpr hf).const_mul R
  have h := hTemplate v hsol hf'
  have hN : eLpNorm (fun x => R * f (R • x + z)) (ENNReal.ofReal p)
      (volumeOn (roundAnnulus (0 : Vec d) a b)) =
      k * eLpNorm f (ENNReal.ofReal p) (volumeOn (translateSet z (R • roundAnnulus 0 a b))) := by
    change eLpNorm (R • (fun x : Vec d => f (R • x + z))) (ENNReal.ofReal p) _ = _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hR.le,
      eLpNorm_comp_affine_eq z hR, ← mul_assoc, inverse_jacobian_conjugate_factor (d := d) hp hpd hR]
  rw [hN, hv, eLpNorm_comp_affine_eq z hR q (fun x => vecEuclideanNorm (u.grad x))] at h
  apply (ENNReal.mul_le_mul_iff_right hk.ne' hkTop).mp
  exact h.trans_eq (by ac_rfl)

/-- The explicit (5/2) scalar lift used in Section 4 of an earlier version. -/
theorem exists_scalar_gradient_five_halves_bound_on_scaled_roundAnnulus
    (hd : 3 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ} (_ : 0 < R),
      let U := roundAnnulus z (R * a) (R * b)
      ∀ (u : H1Function U) {f : Vec d → ℝ} (_ : IsWeakSolution u f 0)
        (_ : MemLp f (ENNReal.ofReal (5/2)) (volumeOn U)),
        eLpNorm (fun x => vecEuclideanNorm (u.grad x))
            (ENNReal.ofReal (5 * (d : ℝ) / (2 * (d : ℝ) - 5))) (volumeOn U) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal (5/2)) (volumeOn U) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpd : (5/2 : ℝ) < d := by linarith
  have h : sobolevConjugate d (5/2) = 5 * (d : ℝ) / (2 * (d : ℝ) - 5) := by
    unfold sobolevConjugate
    have h₁ : (d : ℝ) - 5/2 ≠ 0 := by linarith
    have h₂ : 2 * (d : ℝ) - 5 ≠ 0 := by linarith
    field_simp
  simpa only [h] using exists_scalar_gradient_conjugate_bound_on_scaled_roundAnnulus
    (by omega : 2 ≤ d) ha hab (by norm_num : (2 : ℝ) ≤ 5/2) hpd

end IsotropicDrift.Foundations.Neumann
