/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.Shell
public import PDEFoundation.Analysis.Newtonian.Potential.Smooth

/-! # Distributional fundamental solution and truncation

These are the weak identities for the Green function estimates, Section 2 of an earlier version and
Section 8 of an earlier version. Smooth compactly supported tests use EllipticRegularityLean's coordinate Laplacian.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Convolution

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE PDE.NewtonRepresentation

noncomputable section

variable {d : ℕ}

/-- The fundamental solution is locally Lebesgue integrable. -/
theorem locallyIntegrable_fundamental (hd : 3 ≤ d) :
    LocallyIntegrable (fundamental : Vec d → ℝ) volume := by
  let _ : NeZero d := ⟨by omega⟩
  intro x
  let R := vecEuclideanNorm x + 1
  have hR : 0 < R := by dsimp [R]; linarith [vecEuclideanNorm_nonneg x]
  refine ⟨euclideanBall 0 R, (isOpen_euclideanBall _ _).mem_nhds ?_, ?_⟩
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_zero]
    dsimp [R]
    linarith
  · change IntegrableOn (fun y : Vec d => fundamental y) (euclideanBall 0 R)
    simp only [fundamental_eq_radial]
    exact (integrableOn_radialPower_ball (by linarith : -(d : ℝ) < 2 - (d : ℝ)) hR).const_mul _

private theorem tendsto_integral_regPotential_mul (hd : 3 ≤ d) {f : Vec d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (x : Vec d) :
    Tendsto (fun ε : ℝ => ∫ y, -regPotential d ε (x - y) * f y) (𝓝[>] 0)
      (𝓝 (∫ y, fundamental (x - y) * f y)) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hfu := locallyIntegrable_fundamental hd
  have hint : Integrable (fun y => fundamental (x - y) * f y) := by
    have h := hfc.convolutionExists_right L hfu hf x
    change Integrable (fun y => fundamental y * f (x - y)) at h
    rw [← integrable_comp_sub_left _ x] at h
    simpa [L] using h
  have hd2 : d ≠ 2 := by omega
  have hr : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hcoef : 0 ≤ newtonConst d / ((d : ℝ) - 2) :=
    div_nonneg newtonConst_nonneg (by linarith)
  have hformula (ε : ℝ) (z : Vec d) :
      -regPotential d ε z =
        (newtonConst d / ((d : ℝ) - 2)) * (vecNormSq z + ε ^ 2) ^ (1 - (d : ℝ) / 2) := by
    unfold regPotential regG
    rw [ite_eq_right hd2, show 1 - (d : ℝ) / 2 = -((d : ℝ) - 2) / 2 by ring]
    field_simp [show (d : ℝ) - 2 ≠ 0 by linarith]
  have hdpos : 0 < d := by omega
  let _ : NeZero d := ⟨hdpos.ne'⟩
  have hneq : ∀ᵐ y ∂(volume : Measure (Vec d)), x ≠ y := by
    filter_upwards [(countable_singleton x).ae_notMem (volume : Measure (Vec d))] with y hy
    exact fun h => hy (h.symm)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => |fundamental (x - y) * f y|) ?_ ?_ hint.abs ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (((contDiff_one_regPotential (ne_of_gt hε)).continuous.comp
      (continuous_const.sub continuous_id)).neg.mul hf).aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards [hneq] with y hy
    have hz : 0 < vecNormSq (x - y) := lt_of_le_of_ne (vecNormSq_nonneg _)
      (fun h => hy (sub_eq_zero.mp (vecNormSq_eq_zero h.symm)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hformula, fundamental,
      abs_of_nonneg (mul_nonneg hcoef (Real.rpow_nonneg (by positivity) _)),
      abs_of_nonneg (mul_nonneg hcoef (Real.rpow_nonneg hz.le _))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hz (le_add_of_nonneg_right (sq_nonneg ε)) (by linarith)) hcoef) (abs_nonneg _)
  · filter_upwards [hneq] with y hy
    have hz : 0 < vecNormSq (x - y) := lt_of_le_of_ne (vecNormSq_nonneg _)
      (fun h => hy (sub_eq_zero.mp (vecNormSq_eq_zero h.symm)))
    have hcont : ContinuousAt (fun ε : ℝ => -regPotential d ε (x - y) * f y) 0 := by
      simp_rw [hformula]
      exact (continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.pow 2)).rpow_const
        (Or.inl (by simpa using hz.ne')))).mul continuousAt_const
    simpa only [neg_regPotential_zero hd] using hcont.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

private theorem regPotential_laplacian_pair {ε : ℝ} (hε : ε ≠ 0)
    {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (x : Vec d) :
    (∫ y, -regPotential d ε (x - y) * (-euclideanCoordLaplacian f y)) =
      ∫ y, vecDot (regKernel ε (x - y)) (classicalGradient f y) := by
  have hpot := contDiff_comp_sub_left (contDiff_one_regPotential (d := d) hε) x
  have hpder (y : Vec d) (i : Fin d) :
      fderiv ℝ (fun t => regPotential d ε (x - t)) y (basisVec i) =
        -regKernel ε (x - y) i := by
    rw [fderiv_comp_sub_left_apply ((contDiff_one_regPotential hε).differentiable (by simp)),
      fderiv_regPotential_apply hε, vecDot_basisVec_right]
  have hterm (i : Fin d) :
      (∫ y, regPotential d ε (x - y) * euclideanCoordSecondDeriv i i f y) =
        ∫ y, regKernel ε (x - y) i * classicalGradient f y i := by
    have h := integral_mul_fderiv_eq hpot
      ((contDiff_euclideanCoordDeriv hf i).of_le (by exact_mod_cast le_top))
      (hasCompactSupport_euclideanCoordDeriv hfc i) (basisVec i)
    rw [← integral_neg] at h
    unfold euclideanCoordSecondDeriv
    rw [h]
    apply integral_congr_ae
    filter_upwards with y
    rw [hpder]
    simp [euclideanCoordDeriv]
  simp only [neg_mul_neg, euclideanCoordLaplacian, Finset.mul_sum, vecDot]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => hterm i
  · intro i _
    exact ((contDiff_regKernel_comp hε i x).continuous.mul
      (contDiff_euclideanCoordDeriv hf i).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_euclideanCoordDeriv hfc i).mul_left
  · intro i _
    exact integrable_mul_fderiv hpot.continuous
      ((contDiff_euclideanCoordDeriv hf i).of_le (by exact_mod_cast le_top))
      (hasCompactSupport_euclideanCoordDeriv hfc i) (basisVec i)

/-- Integration by parts for the singular Newtonian column and its weak derivative. -/
theorem integral_fundamental_coordDeriv (hd : 3 ≤ d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (p : Vec d) (i : Fin d) :
    (∫ x, fundamental (x - p) * euclideanCoordDeriv i f x) =
      ∫ x, newtonKernel (x - p) i * f x := by
  have h := tendsto_integral_regPotential_mul hd (contDiff_euclideanCoordDeriv hf i).continuous
    (hasCompactSupport_euclideanCoordDeriv hfc i) p
  have hk := (tendsto_integral_regKernel_apply_mul (by omega : 0 < d)
    hf.continuous hfc i p).neg
  have heq : (∫ x, fundamental (p - x) * euclideanCoordDeriv i f x) =
      ∫ x, fundamental (x - p) * euclideanCoordDeriv i f x := by
    congr 1
    funext x
    rw [← neg_sub x p, fundamental_neg]
  rw [heq] at h
  have hkeq : -(∫ x, newtonKernel (p - x) i * f x) =
      ∫ x, newtonKernel (x - p) i * f x := by
    rw [← integral_neg]
    congr 1
    funext x
    have hneg (z : Vec d) : newtonKernel (-z) = -newtonKernel z := by
      rw [newtonKernel_eq, newtonKernel_eq, vecEuclideanNorm_neg]
      simp
    rw [← neg_sub x p, hneg, Pi.neg_apply, neg_mul, neg_neg]
  rw [hkeq] at hk
  refine tendsto_nhds_unique h (hk.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := ne_of_gt hε
  have hpot : ContDiff ℝ 1 (fun x => -regPotential d ε (p - x)) :=
    (contDiff_comp_sub_left (contDiff_one_regPotential hε') p).neg
  change -(∫ x, regKernel ε (p - x) i * f x) =
    ∫ x, -regPotential d ε (p - x) * fderiv ℝ f x (basisVec i)
  rw [integral_mul_fderiv_eq hpot (hf.of_le (by exact_mod_cast le_top)) hfc (basisVec i)]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    beta_reduce
    rw [fderiv_fun_neg, neg_apply,
      fderiv_comp_sub_left_apply ((contDiff_one_regPotential hε').differentiable (by simp)),
      fderiv_regPotential_apply hε', vecDot_basisVec_right, neg_neg]

/-- The negative coordinate Laplacian of a smooth test is continuous. -/
theorem continuous_neg_laplacian {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (fun y => -euclideanCoordLaplacian f y) :=
  (continuous_finsetSum _ fun i _ => (contDiff_euclideanCoordSecondDeriv hf i i).continuous).neg

/-- The negative coordinate Laplacian preserves compact support. -/
theorem hasCompactSupport_neg_laplacian {f : Vec d → ℝ} (hfc : HasCompactSupport f) :
    HasCompactSupport (fun y => -euclideanCoordLaplacian f y) := by
  refine HasCompactSupport.intro hfc fun y hy => ?_
  unfold euclideanCoordLaplacian
  suffices (∑ i : Fin d, euclideanCoordSecondDeriv i i f y) = 0 by rw [this, neg_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hsub : tsupport (euclideanCoordDeriv i f) ⊆ tsupport f :=
    tsupport_euclideanCoordDeriv_subset_tsupport i f
  have hsub' := (tsupport_euclideanCoordDeriv_subset_tsupport i (euclideanCoordDeriv i f)).trans hsub
  exact image_eq_zero_of_notMem_tsupport (fun h => hy (hsub' h))

/-- The weak fundamental solution identity, translated to a pole at `x`.
The reflection in the kernel agrees with the Newtonian convolution convention. -/
theorem integral_fundamental_neg_laplacian (hd : 3 ≤ d) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (x : Vec d) :
    (∫ y, fundamental (x - y) * (-euclideanCoordLaplacian f y)) = f x := by
  have hd0 : 0 < d := by omega
  have hcont := continuous_neg_laplacian hf
  have hcs := hasCompactSupport_neg_laplacian hfc
  have h₁ := tendsto_integral_regPotential_mul hd hcont hcs x
  have h₂ := tendsto_integral_regKernel_dot hd0
    (fun i => (contDiff_euclideanCoordDeriv hf i).continuous)
    (fun i => hasCompactSupport_euclideanCoordDeriv hfc i) x
  change Tendsto (fun ε : ℝ => ∫ y, vecDot (regKernel ε (x - y)) (classicalGradient f y))
    (𝓝[>] 0) (𝓝 (∫ y, vecDot (newtonKernel (x - y)) (classicalGradient f y))) at h₂
  rw [← green_representation hd0 hf hfc x] at h₂
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (regPotential_laplacian_pair (ne_of_gt hε) hf hfc x).symm

/-- Convolution of the Newtonian fundamental solution with a scalar density. -/
def fundamentalPotential (φ : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ y, fundamental (x - y) * φ y

private theorem fundamentalPotential_eq_convolution (φ : Vec d → ℝ) :
    fundamentalPotential φ = fundamental ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ := by
  funext x
  change (∫ y, fundamental (x - y) * φ y) = ∫ y, fundamental y * φ (x - y)
  rw [← integral_sub_left_eq_self (fun y => fundamental y * φ (x - y)) volume x]
  simp only [sub_sub_cancel]

/-- Convolution of the locally integrable fundamental solution with a smooth compactly
supported density is smooth. -/
theorem contDiff_fundamentalPotential (hd : 3 ≤ d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fundamentalPotential φ) := by
  rw [fundamentalPotential_eq_convolution]
  exact hφc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_fundamental hd) hφ

private theorem coordDeriv_fundamentalPotential (hd : 3 ≤ d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (i : Fin d) :
    euclideanCoordDeriv i (fundamentalPotential φ) =
      fundamentalPotential (euclideanCoordDeriv i φ) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hloc := locallyIntegrable_fundamental hd
  have hcont := hφ.continuous_fderiv (by simp)
  funext x
  have hh := hφc.hasFDerivAt_convolution_right L hloc (hφ.of_le (by exact_mod_cast le_top)) x
  simp only [fundamentalPotential_eq_convolution, euclideanCoordDeriv]
  change fderiv ℝ (fundamental ⋆[L, volume] φ) x (basisVec i) = _
  rw [hh.fderiv, convolution_precompR_apply L hloc (hφc.fderiv ℝ) hcont]
  rfl

/-- The Newtonian pairing with continuous compactly supported data is absolutely integrable. -/
theorem integrable_fundamentalPotential_integrand (hd : 3 ≤ d) {φ : Vec d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (x : Vec d) :
    Integrable (fun y => fundamental (x - y) * φ y) := by
  have h := hφc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_fundamental hd) hφ x
  change Integrable (fun y => fundamental y * φ (x - y)) at h
  rw [← integrable_comp_sub_left _ x] at h
  simpa only [sub_sub_cancel] using h

/-- The Newtonian potential of a smooth compactly supported density solves the
negative Laplace equation pointwise. -/
theorem neg_euclideanCoordLaplacian_fundamentalPotential (hd : 3 ≤ d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (x : Vec d) :
    -euclideanCoordLaplacian (fundamentalPotential φ) x = φ x := by
  have hint (i : Fin d) :
      Integrable (fun y => fundamental (x - y) * euclideanCoordSecondDeriv i i φ y) :=
    integrable_fundamentalPotential_integrand hd (contDiff_euclideanCoordSecondDeriv hφ i i).continuous
      (hasCompactSupport_euclideanCoordSecondDeriv hφc i i) x
  calc
    -euclideanCoordLaplacian (fundamentalPotential φ) x =
        -(∑ i : Fin d, ∫ y, fundamental (x - y) * euclideanCoordSecondDeriv i i φ y) := by
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change euclideanCoordDeriv i (euclideanCoordDeriv i (fundamentalPotential φ)) x = _
      rw [coordDeriv_fundamentalPotential hd hφ hφc,
        coordDeriv_fundamentalPotential hd (contDiff_euclideanCoordDeriv hφ i)
          (hasCompactSupport_euclideanCoordDeriv hφc i)]
      rfl
    _ = ∫ y, fundamental (x - y) * (-euclideanCoordLaplacian φ y) := by
      rw [← integral_finsetSum _ (fun i _ => hint i), ← integral_neg]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change -(∑ i : Fin d, fundamental (x - y) * euclideanCoordSecondDeriv i i φ y) =
          fundamental (x - y) * (-(∑ i : Fin d, euclideanCoordSecondDeriv i i φ y))
        rw [mul_neg, Finset.mul_sum]
    _ = φ x := integral_fundamental_neg_laplacian hd hφ hφc x

/-- The truncated fundamental solution `Γ - Γ * Φ`. For a normalized smooth radial
density, the shell theorem gives its compact support. -/
def truncatedFundamental (φ : Vec d → ℝ) (x : Vec d) : ℝ :=
  fundamental x - fundamentalPotential φ x

/-- The coordinate Laplacian is self-adjoint when one smooth factor has compact support. -/
theorem integral_laplacian_pair {u f : Vec d → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) :
    (∫ y, u y * euclideanCoordLaplacian f y) = ∫ y, euclideanCoordLaplacian u y * f y := by
  have hterm (i : Fin d) :
      (∫ y, u y * euclideanCoordSecondDeriv i i f y) =
        ∫ y, euclideanCoordSecondDeriv i i u y * f y := by
    have h₁ := integral_mul_fderiv_eq (hu.of_le (by exact_mod_cast le_top))
      ((contDiff_euclideanCoordDeriv hf i).of_le (by exact_mod_cast le_top))
      (hasCompactSupport_euclideanCoordDeriv hfc i) (basisVec i)
    have h₂ := integral_mul_fderiv_eq
      ((contDiff_euclideanCoordDeriv hu i).of_le (by exact_mod_cast le_top))
      (hf.of_le (by exact_mod_cast le_top)) hfc (basisVec i)
    change (∫ y, u y * fderiv ℝ (euclideanCoordDeriv i f) y (basisVec i)) = _
    rw [h₁]
    change -(∫ y, euclideanCoordDeriv i u y * euclideanCoordDeriv i f y) = _
    change -(∫ y, euclideanCoordDeriv i u y * fderiv ℝ f y (basisVec i)) = _
    rw [h₂, neg_neg]
    rfl
  simp only [euclideanCoordLaplacian, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => hterm i
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport
      ((contDiff_euclideanCoordSecondDeriv hu i i).continuous.mul hf.continuous) hfc.mul_left
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport
      (hu.continuous.mul (contDiff_euclideanCoordSecondDeriv hf i i).continuous)
      (hasCompactSupport_euclideanCoordSecondDeriv hfc i i).mul_left

/-- The weak identity `-ΔΓ_S = δ₀ - Φ_S`, stated for any smooth compactly supported
density and smooth compactly supported test. -/
theorem integral_truncatedFundamental_neg_laplacian (hd : 3 ≤ d) {φ f : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    (∫ y, truncatedFundamental φ y * (-euclideanCoordLaplacian f y)) =
      f 0 - ∫ y, φ y * f y := by
  have hcont := continuous_neg_laplacian hf
  have hcs := hasCompactSupport_neg_laplacian hfc
  have heven (y : Vec d) : fundamental (-y) = fundamental y := by
    simp [fundamental, vecNormSq_neg]
  have hint := integrable_fundamentalPotential_integrand hd hcont hcs (0 : Vec d)
  simp only [zero_sub, heven] at hint
  have hu := contDiff_fundamentalPotential hd hφ hφc
  simp only [truncatedFundamental, sub_mul]
  have hint' : Integrable (fun y => fundamentalPotential φ y * (-euclideanCoordLaplacian f y)) :=
    (hu.continuous.mul hcont).integrable_of_hasCompactSupport hcs.mul_left
  rw [integral_sub hint hint']
  congr 1
  · simpa only [zero_sub, heven] using integral_fundamental_neg_laplacian hd hf hfc 0
  · simp_rw [mul_neg, integral_neg]
    rw [integral_laplacian_pair hu hf hfc, ← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      change -(euclideanCoordLaplacian (fundamentalPotential φ) y * f y) = φ y * f y
      rw [← neg_mul, neg_euclideanCoordLaplacian_fundamentalPotential hd hφ hφc]

/-- For a normalized radial density supported at scale `S`, the truncated solution
has topological support in the closed ball of radius `S`. -/
theorem tsupport_truncatedFundamental_subset (hd : 3 ≤ d) {P : ℝ → ℝ} (hP : Continuous P)
    {S : ℝ} (hS : 0 < S) (hzero : ∀ t, S ^ 2 ≤ t → P t = 0)
    (hnorm : ∫ y : Vec d, P (vecNormSq y) = 1) :
    tsupport (truncatedFundamental (fun y : Vec d => P (vecNormSq y))) ⊆
      euclideanClosedBall 0 S := by
  apply closure_minimal _ (isClosed_euclideanClosedBall _ _)
  intro x hx
  by_contra hx'
  have hdist : S < vecEuclideanNorm x := by
    simpa only [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero, not_le] using hx'
  exact hx (by
    unfold truncatedFundamental fundamentalPotential
    rw [integral_fundamental_radial_eq hd hP hS hzero hnorm hdist, sub_self])

/-- Differentiating the mollified fundamental solution gives convolution with
the negative of EllipticRegularityLean's Newton kernel. -/
theorem euclideanCoordDeriv_fundamentalPotential_eq (hd : 3 ≤ d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (i : Fin d) (x : Vec d) :
    euclideanCoordDeriv i (fundamentalPotential φ) x =
      -(∫ y, newtonKernel (x - y) i * φ y) := by
  rw [coordDeriv_fundamentalPotential hd hφ hφc]
  have h₁ := tendsto_integral_regPotential_mul hd (contDiff_euclideanCoordDeriv hφ i).continuous
    (hasCompactSupport_euclideanCoordDeriv hφc i) x
  have h₂ := (tendsto_integral_regKernel_apply_mul (by omega : 0 < d)
    hφ.continuous hφc i x).neg
  change (∫ y, fundamental (x - y) * euclideanCoordDeriv i φ y) = _
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := ne_of_gt hε
  have hpot : ContDiff ℝ 1 (fun y => -regPotential d ε (x - y)) :=
    (contDiff_comp_sub_left (contDiff_one_regPotential hε') x).neg
  have h := integral_mul_fderiv_eq hpot (hφ.of_le (by exact_mod_cast le_top))
    hφc (basisVec i)
  change -(∫ y, regKernel ε (x - y) i * φ y) =
    ∫ y, -regPotential d ε (x - y) * euclideanCoordDeriv i φ y
  change -(∫ y, regKernel ε (x - y) i * φ y) =
    ∫ y, -regPotential d ε (x - y) * fderiv ℝ φ y (basisVec i)
  rw [h]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    beta_reduce
    rw [fderiv_fun_neg, neg_apply,
      fderiv_comp_sub_left_apply ((contDiff_one_regPotential hε').differentiable (by simp)),
      fderiv_regPotential_apply hε', vecDot_basisVec_right, neg_neg]

/-- The classical gradient of the truncated fundamental solution away from the pole. -/
theorem euclideanCoordDeriv_truncatedFundamental (hd : 3 ≤ d) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (i : Fin d)
    {x : Vec d} (hx : x ≠ 0) :
    euclideanCoordDeriv i (truncatedFundamental φ) x =
      -newtonKernel x i + ∫ y, newtonKernel (x - y) i * φ y := by
  unfold euclideanCoordDeriv truncatedFundamental
  change fderiv ℝ (fundamental - fundamentalPotential φ) x (basisVec i) = _
  rw [fderiv_sub (hasFDerivAt_fundamental hd hx).differentiableAt
    ((contDiff_fundamentalPotential hd hφ hφc).differentiable (by simp) x),
    sub_apply]
  change classicalGradient fundamental x i - euclideanCoordDeriv i (fundamentalPotential φ) x = _
  rw [classicalGradient_fundamental hd hx, euclideanCoordDeriv_fundamentalPotential_eq hd hφ hφc,
    Pi.neg_apply, sub_neg_eq_add]

/-- The fundamental solution has the exact (R^2) integral on each round ball
centered at its pole. This supplies the near-field integral in Section 16. -/
theorem integral_fundamental_ball (hd : 3 ≤ d) (c : Vec d) {R : ℝ} (hR : 0 < R) :
    (∫ y in euclideanBall c R, fundamental (y - c)) = R ^ 2 / (2 * ((d : ℝ) - 2)) := by
  let _ : NeZero d := ⟨by omega⟩
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hvol := volume_euclideanBall_toReal_pos (0 : Vec d) (R := 1) one_pos
  have hpre : (fun y : Vec d => y - c) ⁻¹' euclideanBall 0 R = euclideanBall c R := by
    ext y
    simp only [mem_preimage, mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_zero]
  rw [← hpre, (measurePreserving_sub_right volume c).setIntegral_preimage_emb
    (measurableEmbedding_subRight c)]
  simp_rw [fundamental_eq_radial]
  rw [integral_const_mul, integral_radialPower_ball (by linarith : -(d : ℝ) < 2 - d) hR,
    show 2 - (d : ℝ) + d = 2 by ring, Real.rpow_two]
  unfold newtonConst
  field_simp [ne_of_gt (show (0 : ℝ) < d by linarith), hvol.ne', sub_ne_zero.mpr hd'.ne']

end

end IsotropicDrift.Foundations.NewtonGreen
