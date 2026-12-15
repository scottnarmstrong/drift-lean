/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Topology
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Ambient.MatrixPerturbation
public import Mathlib.Topology.Instances.Matrix
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Foundations.RoughGradient.Bootstrap
import IsotropicDrift.Foundations.RoughGradient.Rescaling
import IsotropicDrift.Foundations.Scaling.Affine
import PDEFoundation.Measure.BallVolume

/-! # Higher integrability of the gradient for equations with rough coefficients

Lemma `l.rough`(ii) (Section 6). For `d ≥ 3` there is `c₂(d) ∈ (0, 1/2]` such that on
a Euclidean ball `B = B_r(x)`, for a measurable field `c` within `c₂ κ` of
`κ (1 + k₀)`, with `k₀` constant and skew-symmetric, drift `e` and forcing `F` in
`L^{2d}(B)` and source `f ∈ L^d(B)`, the gradient of `u ∈ H¹(B)` belongs to
`L^{2d}(B_{r/2}(x))` in both of the following cases:

* `-∇ · c∇u + e · ∇u = ∇ · F + f`;
* `u` is essentially bounded and `-∇ · (cᵗ∇u + u e) = ∇ · F + f`.

The equations are understood against smooth compactly supported test functions. Here
`volume` is the Lebesgue measure of `Fin d → ℝ`, and `|c - κ (1 + k₀)| ≤ c₂ κ` is the
Euclidean operator bound.
-/

public section

namespace IsotropicDrift.Foundations.RoughGradient

open MeasureTheory PDE
open IsotropicDrift.Foundations.Scaling
open scoped ENNReal

variable {d : ℕ}

/-- The first case of Lemma `l.rough`(ii), the equation with drift `e · ∇u`. -/
private theorem exists_memLp_grad_drift (hd : 3 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (x : Vec d) (r κ : ℝ), 0 < r → 0 < κ →
      ∀ k₀ : Mat d, k₀.transpose = -k₀ →
      ∀ c : Vec d → Mat d, AEStronglyMeasurable c (volumeOn (euclideanBall x r)) →
        (∀ᵐ y ∂volumeOn (euclideanBall x r), ∀ ξ : Vec d,
          vecEuclideanNorm (matVecMul (c y - κ • (1 + k₀)) ξ) ≤
            δ * κ * vecEuclideanNorm ξ) →
      ∀ e F : Vec d → Vec d,
        (∀ i, MemLp (fun y => e y i) (ENNReal.ofReal (2 * d))
          (volumeOn (euclideanBall x r))) →
        (∀ i, MemLp (fun y => F y i) (ENNReal.ofReal (2 * d))
          (volumeOn (euclideanBall x r))) →
      ∀ f : Vec d → ℝ, MemLp f (ENNReal.ofReal d) (volumeOn (euclideanBall x r)) →
      ∀ u : H1Function (euclideanBall x r),
        (∀ φ : WeakTestFunction (euclideanBall x r),
          (∫ y in euclideanBall x r, vecDot (matVecMul (c y) (u.grad y)) (φ.grad y)) +
              (∫ y in euclideanBall x r, vecDot (e y) (u.grad y) * φ y) =
            -(∫ y in euclideanBall x r, vecDot (F y) (φ.grad y)) +
              ∫ y in euclideanBall x r, f y * φ y) →
        ∀ i, MemLp (fun y => u.grad y i) (ENNReal.ofReal (2 * d))
          (volumeOn (euclideanBall x (r / 2))) := by
  obtain ⟨δ, hδ0, hδhalf, hnorm⟩ := exists_memLp_grad_normalized hd
  refine ⟨δ, hδ0, hδhalf, ?_⟩
  intro x r κ hr hκ k₀ hk c hc hclose e F he hF f hf u heq i
  obtain ⟨a, e', F', f', v, ham, haclose, he', hF', hf', heq', hvgrad⟩ :=
    exists_rescaled_equation hd hr hκ hδ0.le hk hc hclose he hF hf u heq
  have hfinal := hnorm a ham haclose e' F' he' hF' f' hf' v heq' i
  -- return to the original ball
  have hdom' : affineDomain x (2 * r) (euclideanBall (0 : Vec d) (1 / 4)) =
      euclideanBall x (r / 2) := by
    rw [affineDomain_ball x 0 (by positivity) (by norm_num), smul_zero, zero_add]
    congr 1
    ring
  have hback := measurePreserving_affineInv x (show 0 < 2 * r by positivity)
    (euclideanBall (0 : Vec d) (1 / 4))
  rw [hdom'] at hback
  have h := (hfinal.smul_measure
    (ENNReal.ofReal_ne_top (r := (2 * r) ^ d))).comp_measurePreserving hback
  refine h.ae_eq (Filter.Eventually.of_forall fun y => ?_)
  have hTinv : (2 * r) • ((2 * r)⁻¹ • (y - x)) + x = y := by
    rw [smul_inv_smul₀ (show (2 * r) ≠ 0 by positivity), sub_add_cancel]
  simp only [Function.comp_apply, hvgrad, hTinv]

/-- **Lemma `l.rough`(ii)**: higher integrability of the gradient for equations whose
coefficients are close to `κ (1 + k₀)`, both for the equation with drift `e · ∇u` and, for
bounded solutions, for the adjoint equation with flux `cᵗ∇u + u e`. -/
theorem exists_rough_gradient (d : ℕ) (hd : 3 ≤ d) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 / 2 ∧
      ∀ (x : Vec d) (r κ : ℝ), 0 < r → 0 < κ →
      ∀ k₀ : Mat d, k₀.transpose = -k₀ →
      ∀ c : Vec d → Mat d,
        AEStronglyMeasurable c (volume.restrict (euclideanBall x r)) →
        (∀ᵐ y ∂volume.restrict (euclideanBall x r), ∀ ξ : Vec d,
          vecEuclideanNorm (matVecMul (c y - κ • (1 + k₀)) ξ) ≤
            c₂ * κ * vecEuclideanNorm ξ) →
      ∀ e F : Vec d → Vec d,
        (∀ i, MemLp (fun y => e y i) ((2 * d : ℕ) : ℝ≥0∞)
          (volume.restrict (euclideanBall x r))) →
        (∀ i, MemLp (fun y => F y i) ((2 * d : ℕ) : ℝ≥0∞)
          (volume.restrict (euclideanBall x r))) →
      ∀ f : Vec d → ℝ, MemLp f (d : ℝ≥0∞) (volume.restrict (euclideanBall x r)) →
      ∀ u : H1Function (euclideanBall x r),
        ((∀ φ : WeakTestFunction (euclideanBall x r),
            (∫ y in euclideanBall x r, vecDot (matVecMul (c y) (u.grad y)) (φ.grad y)) +
                (∫ y in euclideanBall x r, vecDot (e y) (u.grad y) * φ y) =
              -(∫ y in euclideanBall x r, vecDot (F y) (φ.grad y)) +
                ∫ y in euclideanBall x r, f y * φ y) →
          ∀ i, MemLp (fun y => u.grad y i) ((2 * d : ℕ) : ℝ≥0∞)
            (volume.restrict (euclideanBall x (r / 2)))) ∧
        (MemLp u.toFun ⊤ (volume.restrict (euclideanBall x r)) →
          (∀ φ : WeakTestFunction (euclideanBall x r),
            ∫ y in euclideanBall x r,
                vecDot (matVecMul (c y).transpose (u.grad y) + u.toFun y • e y) (φ.grad y) =
              -(∫ y in euclideanBall x r, vecDot (F y) (φ.grad y)) +
                ∫ y in euclideanBall x r, f y * φ y) →
          ∀ i, MemLp (fun y => u.grad y i) ((2 * d : ℕ) : ℝ≥0∞)
            (volume.restrict (euclideanBall x (r / 2)))) := by
  obtain ⟨δ, hδ0, hδhalf, hdrift⟩ := exists_memLp_grad_drift hd
  refine ⟨δ, hδ0, hδhalf, ?_⟩
  intro x r κ hr hκ k₀ hk c hc hclose e F he hF f hf
  have h2d : ((2 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * d) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hdd : (d : ℝ≥0∞) = ENNReal.ofReal d := (ENNReal.ofReal_natCast d).symm
  rw [h2d] at he hF ⊢
  rw [hdd] at hf
  intro u
  refine ⟨fun heq i => hdrift x r κ hr hκ k₀ hk c hc hclose e F he hF f hf u heq i,
    fun hu heq i => ?_⟩
  revert u
  set B := euclideanBall x r with hB
  intro u hu heq
  have : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_volumeOn_euclideanBall _ hr.le
  have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith only [h3])
  -- the transposed coefficient field is close to `κ (1 - k₀)`
  have hk' : (-k₀).transpose = -(-k₀) := by rw [Matrix.transpose_neg, hk]
  have hct : AEStronglyMeasurable (fun y => (c y).transpose) (volume.restrict B) :=
    continuous_id.matrix_transpose.comp_aestronglyMeasurable hc
  have hclose' : ∀ᵐ y ∂volume.restrict B, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul ((c y).transpose - κ • (1 + -k₀)) ξ) ≤
        δ * κ * vecEuclideanNorm ξ := by
    filter_upwards [hclose] with y hy ξ
    have hid : (c y).transpose - κ • (1 + -k₀) = (c y - κ • (1 + k₀)).transpose := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
        Matrix.transpose_one, hk]
    rw [hid]
    exact vecEuclideanNorm_matVecMul_transpose_le (mul_nonneg hδ0.le hκ.le) hy ξ
  -- the term `u e` is part of the forcing
  have hue (i : Fin d) : MemLp (fun y => u.toFun y * e y i) (ENNReal.ofReal (2 * d))
      (volumeOn B) := hu.fun_mul (he i)
  have hF' (i : Fin d) : MemLp (fun y => (F y + u.toFun y • e y) i) (ENNReal.ofReal (2 * d))
      (volumeOn B) := (hF i).add (hue i)
  refine hdrift x r κ hr hκ (-k₀) hk' (fun y => (c y).transpose) hct hclose' (fun _ => 0)
    (fun y => F y + u.toFun y • e y) (fun _ => MemLp.zero) hF' f hf u (fun φ => ?_) i
  -- integrability of the three fluxes
  have hflux : IntegrableOn
      (fun y => vecDot (matVecMul (c y).transpose (u.grad y)) (φ.grad y)) B :=
    integrableOn_vecDot_of_memVectorL2On
      (memLp_matVecMul_of_close hκ hct hclose' u.gradMemL2)
      (fun j => φ.memLp_partialDeriv j 2)
  have hFi : IntegrableOn (fun y => vecDot (F y) (φ.grad y)) B :=
    integrableOn_vecDot_of_memVectorL2On (fun j => (hF j).mono_exponent h2)
      (fun j => φ.memLp_partialDeriv j 2)
  have huei : IntegrableOn (fun y => vecDot (u.toFun y • e y) (φ.grad y)) B :=
    integrableOn_vecDot_of_memVectorL2On (fun j => (hue j).mono_exponent h2)
      (fun j => φ.memLp_partialDeriv j 2)
  have hsum1 : ∫ y in B,
        vecDot (matVecMul (c y).transpose (u.grad y) + u.toFun y • e y) (φ.grad y) =
      (∫ y in B, vecDot (matVecMul (c y).transpose (u.grad y)) (φ.grad y)) +
        ∫ y in B, vecDot (u.toFun y • e y) (φ.grad y) := by
    rw [← integral_add hflux huei]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => add_dotProduct _ _ _)
  have hsum2 : ∫ y in B, vecDot (F y + u.toFun y • e y) (φ.grad y) =
      (∫ y in B, vecDot (F y) (φ.grad y)) +
        ∫ y in B, vecDot (u.toFun y • e y) (φ.grad y) := by
    rw [← integral_add hFi huei]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => add_dotProduct _ _ _)
  have hzero : ∫ y in B, vecDot (0 : Vec d) (u.grad y) * φ y = 0 := by
    simp [vecDot]
  have h := heq φ
  rw [hsum1] at h
  rw [hzero, add_zero, hsum2]
  linarith only [h]

end IsotropicDrift.Foundations.RoughGradient
