/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Analysis.Newtonian.Representation.Identities
public import CZStatements.WeakType.NewtonKernelDeriv
public import IsotropicDrift.Foundations.NewtonGreen.RadialIntegral

/-! # The Newtonian fundamental solution

The normalization and sign are those of the Green function estimates (Section 2 of an earlier version and
Section 8 of an earlier version). The imported EllipticRegularityLean kernel is the gradient for
`Δ`, so the fundamental solution for `-Δ` has its negative gradient.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE PDE.NewtonRepresentation

noncomputable section

variable {d : ℕ}

/-- Fundamental solution of the negative coordinate Laplacian in dimension at least three. -/
def fundamental (z : Vec d) : ℝ :=
  (newtonConst d / ((d : ℝ) - 2)) * vecNormSq z ^ (1 - (d : ℝ) / 2)

/-- The fundamental solution in the form `c_d |z|^(2-d)`. -/
theorem fundamental_eq_radial (z : Vec d) :
    fundamental z = (newtonConst d / ((d : ℝ) - 2)) *
      vecEuclideanNorm z ^ (2 - (d : ℝ)) := by
  unfold fundamental
  rw [← vecEuclideanNorm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (vecEuclideanNorm_nonneg z)]
  congr 2
  push_cast
  ring

/-- Reflection preserves the Newtonian fundamental solution. -/
theorem fundamental_neg (z : Vec d) : fundamental (-z) = fundamental z := by
  rw [fundamental_eq_radial, fundamental_eq_radial, vecEuclideanNorm_neg]

/-- The totalized fundamental solution is measurable, including at the pole. -/
theorem measurable_fundamental : Measurable (fundamental : Vec d → ℝ) := by
  rw [show (fundamental : Vec d → ℝ) = _ from funext fundamental_eq_radial]
  exact measurable_const.mul (measurable_vecEuclideanNorm.pow_const _)

/-- The standard smooth regularization converges to the negative fundamental solution off its pole. -/
theorem neg_regPotential_zero (hd : 3 ≤ d) (z : Vec d) :
    -regPotential d 0 z = fundamental z := by
  have hd2 : d ≠ 2 := by omega
  have hr : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  unfold regPotential regG fundamental
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, ite_eq_right hd2]
  rw [show 1 - (d : ℝ) / 2 = -((d : ℝ) - 2) / 2 by ring]
  field_simp [show (d : ℝ) - 2 ≠ 0 by linarith]

/-- The classical derivative of the fundamental solution away from the pole. -/
theorem hasFDerivAt_fundamental (hd : 3 ≤ d) {z : Vec d} (hz : z ≠ 0) :
    HasFDerivAt fundamental
      (-∑ i : Fin d, newtonKernel z i • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) z := by
  have hs : 0 < vecNormSq z := lt_of_le_of_ne (vecNormSq_nonneg z)
    (fun h => hz (vecNormSq_eq_zero h.symm))
  have h := (hasDerivAt_regG (d := d) hs).comp_hasFDerivAt z (hasFDerivAt_vecNormSq z)
  have heq : (regG d ∘ (vecNormSq : Vec d → ℝ)) = fun x => regPotential d 0 x := by
    funext x
    simp [regPotential]
  rw [heq] at h
  have hfun : (fun x : Vec d => -regPotential d 0 x) = fundamental :=
    funext (neg_regPotential_zero hd)
  have h' := h.neg
  change HasFDerivAt (fun x : Vec d => -regPotential d 0 x) _ z at h'
  rw [hfun] at h'
  refine h'.congr_fderiv (congrArg Neg.neg ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← regKernel_zero_eps]
  simp only [regKernel, regCoef, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Pi.smul_apply,
    smul_eq_mul]
  ring_nf

/-- The classical gradient is minus EllipticRegularityLean's Newton kernel away from the pole. -/
theorem classicalGradient_fundamental (hd : 3 ≤ d) {z : Vec d} (hz : z ≠ 0) :
    classicalGradient fundamental z = -newtonKernel z := by
  ext i
  rw [classicalGradient_apply, (hasFDerivAt_fundamental hd hz).fderiv]
  simp

/-- The fundamental solution is smooth on the punctured space. -/
theorem contDiffOn_fundamental :
    ContDiffOn ℝ (⊤ : ℕ∞) (fundamental : Vec d → ℝ) {(0 : Vec d)}ᶜ := by
  intro z hz
  have hsq : vecNormSq z ≠ 0 := fun h => hz (by simpa using vecNormSq_eq_zero h)
  unfold fundamental
  exact (contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hsq).comp z
    contDiff_vecNormSq.contDiffAt)).contDiffWithinAt

private theorem coordDeriv_newtonKernel (hd : 0 < d) {z : Vec d} (hz : z ≠ 0) (i : Fin d) :
    euclideanCoordDeriv i (fun x => newtonKernel x i) z = newtonKernelJacobian z i i := by
  have h := (PDE.newtonKernel_hasFDerivAt d hd).2 z hz
  have hh := (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt.comp z h
  unfold euclideanCoordDeriv
  change fderiv ℝ ((ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ) ∘ newtonKernel) z
    (basisVec i) = newtonKernelJacobian z i i
  rw [hh.fderiv]
  simp [Matrix.toLin'_apply, basisVec]

/-- The Newton kernel is divergence-free away from its pole. -/
theorem classicalDivergence_newtonKernel (hd : 0 < d) {z : Vec d} (hz : z ≠ 0) :
    classicalDivergence newtonKernel z = 0 := by
  have hsq : vecNormSq z ≠ 0 := fun h => hz (vecNormSq_eq_zero h)
  simp only [classicalDivergence, coordDeriv_newtonKernel hd hz, newtonKernelJacobian, ite_true,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hs : ∑ i : Fin d, z i * z i = vecNormSq z := rfl
  rw [hs, mul_div_cancel_right₀ _ hsq, sub_self, zero_div]

/-- The fundamental solution is harmonic on the punctured space. -/
theorem euclideanCoordLaplacian_fundamental (hd : 3 ≤ d) {z : Vec d} (hz : z ≠ 0) :
    euclideanCoordLaplacian fundamental z = 0 := by
  have he (i : Fin d) :
      (fun x => euclideanCoordDeriv i fundamental x) =ᶠ[𝓝 z] fun x => -newtonKernel x i := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ {(0 : Vec d)}ᶜ from hz)] with x hx
    exact congrFun (classicalGradient_fundamental hd hx) i
  have hd0 : 0 < d := by omega
  calc
    euclideanCoordLaplacian fundamental z = ∑ i : Fin d, -euclideanCoordDeriv i
        (fun x => newtonKernel x i) z := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold euclideanCoordSecondDeriv
      rw [(he i).fderiv_eq]
      change fderiv ℝ (-(fun x => newtonKernel x i)) z (basisVec i) = _
      rw [fderiv_neg]
      rfl
    _ = -classicalDivergence newtonKernel z := Finset.sum_neg_distrib _
    _ = 0 := by rw [classicalDivergence_newtonKernel hd0 hz, neg_zero]

end

end IsotropicDrift.Foundations.NewtonGreen
