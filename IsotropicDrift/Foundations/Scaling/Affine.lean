/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.Geometry
public import PDEFoundation.PDE.AffineChange
public import PDEFoundation.Measure.AffineNormalizedVolume
public import PDEFoundation.Sobolev.Mean

/-! # Similarities of Sobolev functions and weak equations

The EllipticRegularityLean amplitude convention sends `u` to `r * u(r⁻¹ • (· - c))`.
This leaves the gradient as an exact pullback. The transport applies to
the unit ball and unit-side cube through the domain identities in Geometry.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE MeasureTheory
open scoped Pointwise ENNReal

variable {d : ℕ}

/-- The image of a set by positive dilation and translation. -/
def affineDomain (c : Vec d) (r : ℝ) (U : Set (Vec d)) : Set (Vec d) :=
  translateSet c (r • U)

/-- Membership in the affine image is equivalent to membership of the inverse image point. -/
theorem mem_affineDomain_iff {U : Set (Vec d)} {c x : Vec d} {r : ℝ}
    (hr : r ≠ 0) :
    x ∈ affineDomain c r U ↔ r⁻¹ • (x - c) ∈ U := by
  rw [affineDomain, mem_translateSet_iff_sub_mem, Set.mem_smul_set_iff_inv_smul_mem₀ hr]

/-- Forward and inverse similarities recover the original domain. -/
theorem affineDomain_inverse (U : Set (Vec d)) (c : Vec d) {r : ℝ}
    (hr : 0 < r) :
    affineDomain (-(r⁻¹ • c)) r⁻¹ (affineDomain c r U) = U := by
  ext x
  rw [mem_affineDomain_iff (inv_ne_zero hr.ne'), mem_affineDomain_iff hr.ne', inv_inv]
  simp only [sub_neg_eq_add, smul_add, smul_inv_smul₀ hr.ne', add_sub_cancel_right,
    inv_smul_smul₀ hr.ne']

/-- Similarities transport every round ball, including displaced subballs. -/
theorem affineDomain_ball (c y : Vec d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    affineDomain c r (euclideanBall y s) = euclideanBall (r • y + c) (r * s) := by
  ext x
  rw [mem_affineDomain_iff hr.ne', mem_euclideanBall_iff_vecEuclideanNorm_lt hs,
    mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hr hs)]
  have hvec : r⁻¹ • (x - c) - y = r⁻¹ • (x - (r • y + c)) := by
    rw [smul_sub _ x, smul_sub _ x, smul_add, inv_smul_smul₀ hr.ne']
    abel
  rw [hvec, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul,
    div_lt_iff₀ hr, mul_comm s r]

/-- Composition with the forward affine map gives the exact integral Jacobian. -/
theorem setIntegral_comp_affine {U : Set (Vec d)} (c : Vec d) {r : ℝ} (hr : 0 < r)
    (f : Vec d → ℝ) :
    (∫ x in U, f (r • x + c)) = (r ^ d)⁻¹ * ∫ x in affineDomain c r U, f x := by
  rw [setIntegral_comp_smul_of_pos hr U (fun x => f (x + c)), smul_eq_mul,
    affineDomain, setIntegral_comp_addRight_translateSet]

/-- The Lebesgue volume of an affine image has the exact Jacobian factor. -/
theorem volume_affineDomain (c : Vec d) {r : ℝ} (hr : 0 < r) (U : Set (Vec d)) :
    volume (affineDomain c r U) = ENNReal.ofReal (r ^ d) * volume U := by
  rw [affineDomain, volume_translateSet_eq, volume_smul_set_of_nonneg hr.le]

/-- Arithmetic averages are preserved by inverse affine pullback. -/
theorem integralAverage_comp_affineInv (c : Vec d) {r : ℝ} (hr : 0 < r)
    (U : Set (Vec d)) (f : Vec d → ℝ) :
    integralAverage (affineDomain c r U) (fun x => f (r⁻¹ • (x - c))) =
      integralAverage U f := by
  exact (integralAverage_comp_subRight_translateSet c (r • U)
    (fun x => f (r⁻¹ • x))).trans (integralAverage_comp_inv_smul_smul_set_of_pos hr U f)

/-- Transport of a Sobolev representative with the EllipticRegularityLean amplitude convention. -/
noncomputable def affineW1p {U : Set (Vec d)} {p : ℝ≥0∞} (u : W1pFunction U p)
    (c : Vec d) {r : ℝ} (hr : 0 < r) : W1pFunction (affineDomain c r U) p :=
  (u.dilate hr).translate c

/-- Transport of an H¹ representative with the EllipticRegularityLean amplitude convention. -/
noncomputable def affineH1 {U : Set (Vec d)} (u : H1Function U)
    (c : Vec d) {r : ℝ} (hr : 0 < r) : H1Function (affineDomain c r U) :=
  (u.dilate hr).translate c

/-- The transported scalar representative. -/
@[simp] theorem affineW1p_toFun {U : Set (Vec d)} {p : ℝ≥0∞} (u : W1pFunction U p)
    (c : Vec d) {r : ℝ} (hr : 0 < r) (x : Vec d) :
    (affineW1p u c hr).toFun x = r * u.toFun (r⁻¹ • (x - c)) := rfl

/-- The transported weak gradient. -/
@[simp] theorem affineW1p_grad {U : Set (Vec d)} {p : ℝ≥0∞} (u : W1pFunction U p)
    (c : Vec d) {r : ℝ} (hr : 0 < r) (x : Vec d) :
    (affineW1p u c hr).grad x = u.grad (r⁻¹ • (x - c)) := rfl

/-- The transported H¹ representative. -/
@[simp] theorem affineH1_toFun {U : Set (Vec d)} (u : H1Function U)
    (c : Vec d) {r : ℝ} (hr : 0 < r) (x : Vec d) :
    (affineH1 u c hr).toFun x = r * u.toFun (r⁻¹ • (x - c)) := rfl

/-- The transported H¹ gradient. -/
@[simp] theorem affineH1_grad {U : Set (Vec d)} (u : H1Function U)
    (c : Vec d) {r : ℝ} (hr : 0 < r) (x : Vec d) :
    (affineH1 u c hr).grad x = u.grad (r⁻¹ • (x - c)) := rfl

/-- Change the domain index of a representative along an equality of sets. -/
def castH1 {U V : Set (Vec d)} (h : U = V) (u : H1Function U) : H1Function V :=
  h ▸ u

/-- Changing the domain index preserves the value representative. -/
@[simp] theorem castH1_toFun {U V : Set (Vec d)} (h : U = V) (u : H1Function U) :
    (castH1 h u).toFun = u.toFun := by
  subst V
  rfl

/-- Changing the domain index preserves the weak gradient representative. -/
@[simp] theorem castH1_grad {U V : Set (Vec d)} (h : U = V) (u : H1Function U) :
    (castH1 h u).grad = u.grad := by
  subst V
  rfl

/-- The inverse affine map transports restricted volume with the exact Jacobian. -/
theorem measurePreserving_affineInv (c : Vec d) {r : ℝ} (hr : 0 < r)
    (U : Set (Vec d)) :
    MeasurePreserving (fun x : Vec d => r⁻¹ • (x - c))
      (volumeOn (affineDomain c r U)) (ENNReal.ofReal (r ^ d) • volumeOn U) :=
  (measurePreserving_inv_smul_restrict_smul_set hr U).comp
    (measurePreserving_subRight_restrict_translateSet c (r • U))

/-- Exact unnormalized norm scaling for a pullback, including the endpoint exponent. -/
theorem eLpNormOn_comp_affineInv {U : Set (Vec d)} (c : Vec d) {r : ℝ}
    (hr : 0 < r) (p : ℝ≥0∞) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volumeOn U)) :
    eLpNormOn (affineDomain c r U) p (fun x => f (r⁻¹ • (x - c))) =
      ENNReal.ofReal (r ^ d) ^ (1 / p).toReal * eLpNormOn U p f := by
  have h := eLpNorm_comp_measurePreserving (p := p)
    (hf.smul_measure (ENNReal.ofReal (r ^ d))) (measurePreserving_affineInv c hr U)
  rw [eLpNorm_smul_measure_of_ne_zero (by positivity : ENNReal.ofReal (r ^ d) ≠ 0)] at h
  exact h

/-- Exact scaling of the value norm under the amplitude convention. -/
theorem eLpNormOn_affineW1p_toFun {U : Set (Vec d)} {p : ℝ≥0∞}
    (u : W1pFunction U p) (c : Vec d) {r : ℝ} (hr : 0 < r) :
    eLpNormOn (affineDomain c r U) p (affineW1p u c hr).toFun =
      ‖r‖ₑ * (ENNReal.ofReal (r ^ d) ^ (1 / p).toReal * eLpNormOn U p u.toFun) := by
  change eLpNorm (r • (fun x => u.toFun (r⁻¹ • (x - c)))) p
    (volumeOn (affineDomain c r U)) = _
  rw [eLpNorm_const_smul]
  congr 1
  exact eLpNormOn_comp_affineInv c hr p u.memLp.aestronglyMeasurable

/-- Exact scaling of the Lᵖ norm of the Euclidean gradient. -/
theorem eLpNormOn_affineW1p_grad {U : Set (Vec d)} {p : ℝ≥0∞}
    (u : W1pFunction U p) (c : Vec d) {r : ℝ} (hr : 0 < r) :
    eLpNormOn (affineDomain c r U) p (fun x => vecEuclideanNorm ((affineW1p u c hr).grad x)) =
      ENNReal.ofReal (r ^ d) ^ (1 / p).toReal *
        eLpNormOn U p (fun x => vecEuclideanNorm (u.grad x)) := by
  refine eLpNormOn_comp_affineInv c hr p (f := fun x => vecEuclideanNorm (u.grad x)) ?_
  exact (PDE.measurable_vecEuclideanNorm.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i => (u.gradMemLp i).aestronglyMeasurable.aemeasurable)
      ).aestronglyMeasurable

/-- Exact value norm scaling for the H¹ transport. -/
theorem eLpNormOn_affineH1_toFun {U : Set (Vec d)} (u : H1Function U)
    (c : Vec d) {r : ℝ} (hr : 0 < r) :
    eLpNormOn (affineDomain c r U) 2 (affineH1 u c hr).toFun =
      ‖r‖ₑ * (ENNReal.ofReal (r ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal *
        eLpNormOn U 2 u.toFun) :=
  eLpNormOn_affineW1p_toFun u.toW1pFunction c hr

/-- Exact Euclidean gradient norm scaling for the H¹ transport. -/
theorem eLpNormOn_affineH1_grad {U : Set (Vec d)} (u : H1Function U)
    (c : Vec d) {r : ℝ} (hr : 0 < r) :
    eLpNormOn (affineDomain c r U) 2 (fun x => vecEuclideanNorm ((affineH1 u c hr).grad x)) =
      ENNReal.ofReal (r ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal *
        eLpNormOn U 2 (fun x => vecEuclideanNorm (u.grad x)) :=
  eLpNormOn_affineW1p_grad u.toW1pFunction c hr

/-- Normalized restricted volume is preserved by the inverse affine map. -/
theorem measurePreserving_affineInv_normalizedVolumeOn
    (c : Vec d) {r : ℝ} (hr : 0 < r) (U : Set (Vec d)) :
    MeasurePreserving (fun x : Vec d => r⁻¹ • (x - c))
      (normalizedVolumeOn (affineDomain c r U)) (normalizedVolumeOn U) := by
  have h₁ : MeasurePreserving (fun x : Vec d => x - c)
      (normalizedVolumeOn (affineDomain c r U)) (normalizedVolumeOn (r • U)) := by
    have h := measurePreserving_subRight_restrict_translateSet c (r • U)
    refine ⟨h.measurable, ?_⟩
    rw [normalizedVolumeOn, normalizedVolumeOn, Measure.map_smul _ h.measurable.aemeasurable]
    change (volume (translateSet c (r • U)))⁻¹ •
      Measure.map (fun x : Vec d => x - c) (volumeOn (translateSet c (r • U))) = _
    rw [h.map_eq, volume_translateSet_eq]
  exact (measurePreserving_inv_smul_normalizedVolumeOn_smul_set hr U).comp h₁

/-- Exact normalized norm scaling for a scalar pullback. -/
theorem eLpMeanNormOn_comp_affineInv {U : Set (Vec d)} (c : Vec d) {r : ℝ}
    (hr : 0 < r) (p : ℝ≥0∞) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volumeOn U)) :
    eLpMeanNormOn (affineDomain c r U) p (fun x => f (r⁻¹ • (x - c))) =
      eLpMeanNormOn U p f :=
  eLpNorm_comp_measurePreserving (hf.smul_measure (volume U)⁻¹)
    (measurePreserving_affineInv_normalizedVolumeOn c hr U)

/-- The normalized value norm scales only by the chosen amplitude. -/
theorem eLpMeanNormOn_affineW1p_toFun {U : Set (Vec d)} {p : ℝ≥0∞}
    (u : W1pFunction U p) (c : Vec d) {r : ℝ} (hr : 0 < r) :
    eLpMeanNormOn (affineDomain c r U) p (affineW1p u c hr).toFun =
      ‖r‖ₑ * eLpMeanNormOn U p u.toFun := by
  change eLpNorm (r • (fun x => u.toFun (r⁻¹ • (x - c)))) p
    (normalizedVolumeOn (affineDomain c r U)) = _
  rw [eLpNorm_const_smul]
  congr 1
  exact eLpMeanNormOn_comp_affineInv c hr p u.memLp.aestronglyMeasurable

/-- The normalized Euclidean gradient norm is invariant under transport. -/
theorem eLpMeanNormOn_affineW1p_grad {U : Set (Vec d)} {p : ℝ≥0∞}
    (u : W1pFunction U p) (c : Vec d) {r : ℝ} (hr : 0 < r) :
    eLpMeanNormOn (affineDomain c r U) p (fun x => vecEuclideanNorm ((affineW1p u c hr).grad x)) =
      eLpMeanNormOn U p (fun x => vecEuclideanNorm (u.grad x)) := by
  refine eLpMeanNormOn_comp_affineInv c hr p (f := fun x => vecEuclideanNorm (u.grad x)) ?_
  exact (PDE.measurable_vecEuclideanNorm.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i => (u.gradMemLp i).aestronglyMeasurable.aemeasurable)
      ).aestronglyMeasurable

/-- The weak equation transports with the exact scalar-source factor. The
matrix field is pulled back without imposing a symmetry condition. -/
theorem affine_weakSolution {U : Set (Vec d)} {a : CoeffField d} {u : H1Function U}
    {f : Vec d → ℝ} {F : Vec d → Vec d}
    (hu : IsWeakDivergenceFormSolutionOn a U u f F)
    (c : Vec d) {r : ℝ} (hr : 0 < r) :
    IsWeakDivergenceFormSolutionOn
      (fun x => a (r⁻¹ • (x - c))) (affineDomain c r U) (affineH1 u c hr)
      (fun x => r⁻¹ * f (r⁻¹ • (x - c))) (fun x => F (r⁻¹ • (x - c))) :=
  (hu.dilate_of_pos hr).translate c

end IsotropicDrift.Foundations.Scaling
