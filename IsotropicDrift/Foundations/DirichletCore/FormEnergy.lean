/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.WeightedNorm
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.LABlocks.SupDot
import PDEFoundation.Ambient.EllipticNormalization
import PDEFoundation.Measure.LpPower
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Energy magnitudes for the lift and drift estimates

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE Matrix
open scoped ENNReal
open IsotropicDrift.Foundations.Truncation

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U : Set (Vec d)}

private theorem formMagnitude_nonneg (s : Mat d) (v : Vec d) : 0 ≤ formMagnitude s v :=
  Real.sqrt_nonneg _

/-- Scalar multiplication in the energy norm, used for the cutoff gradient. -/
theorem formMagnitude_smul (s : Mat d) (r : ℝ) (v : Vec d) :
    formMagnitude s (r • v) = |r| * formMagnitude s v := by
  unfold formMagnitude
  change Real.sqrt ((r • v) ⬝ᵥ s.mulVec (r • v)) = _
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
  rfl

/-- The energy norm satisfies the triangle inequality for a positive form. -/
theorem formMagnitude_add {s : Mat d} (hs : s.PosDef) (u v : Vec d) :
    formMagnitude s (u + v) ≤ formMagnitude s u + formMagnitude s v := by
  have hu : 0 ≤ u ⬝ᵥ s.mulVec u := by simpa using hs.posSemidef.dotProduct_mulVec_nonneg u
  have hv : 0 ≤ v ⬝ᵥ s.mulVec v := by simpa using hs.posSemidef.dotProduct_mulVec_nonneg v
  have h := Real.sqrt_le_sqrt (sq_dot_mulVec_le hs u v)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hu] at h
  have hp := (le_abs_self _).trans h
  unfold formMagnitude
  change Real.sqrt ((u + v) ⬝ᵥ s.mulVec (u + v)) ≤
    Real.sqrt (u ⬝ᵥ s.mulVec u) + Real.sqrt (v ⬝ᵥ s.mulVec v)
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  have hSym : s.transpose = s := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hs.isHermitian.eq
  have he : v ⬝ᵥ s.mulVec u = u ⬝ᵥ s.mulVec v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSym, dotProduct_comm]
  rw [he]
  nlinarith only [hp, Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- A measurable bounded coercive field makes the form magnitude square
integrable and its squared norm is the energy of the original gradient. -/
theorem memLp_formMagnitude_energy {c : Vec d → Mat d} {F : Vec d → Vec d} {κ B : ℝ}
    (hC : RoughDrift.IsBoundedCoercive c U κ B) (hκ : 0 ≤ κ) (hF : MemVectorL2On U F) :
    let a := fun x => formMagnitude (symmPart (c x)) (F x)
    MemLp a 2 (volume.restrict U) ∧
      (eLpNorm a 2 (volume.restrict U)).toReal =
        Real.sqrt (∫ x in U, vecDot (F x) (matVecMul (symmPart (c x)) (F x))) := by
  intro a
  have hc : AEMeasurable c (volume.restrict U) :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => (hC.meas i j).aemeasurable
  have ha := memLp_formMagnitude hC.bound_nonneg hc
    (aemeasurable_pi_iff.mpr fun i => (hF i).aemeasurable).aestronglyMeasurable
    hF.memLp_vecEuclideanNorm (hC.bound.mono fun _ hx => hx _)
  refine ⟨ha, ?_⟩
  have he : (fun x => a x ^ 2) =ᵐ[volume.restrict U]
      fun x => vecDot (F x) (matVecMul (symmPart (c x)) (F x)) := by
    filter_upwards [hC.coercive] with x hx
    apply Real.sq_sqrt
    rw [vecDot_symmPart_matVecMul]
    exact (mul_nonneg hκ (vecNormSq_nonneg _)).trans (hx _)
  rw [← integral_congr_ae he, ← toReal_eLpNorm_two_sq_eq_integral_sq ha,
    Real.sqrt_sq ENNReal.toReal_nonneg]

/-- The raw L² energy norm inherits the pointwise triangle inequality. -/
theorem formMagnitude_eLpNorm_add_le {c : Vec d → Mat d} {F G : Vec d → Vec d} {κ B : ℝ}
    (hC : RoughDrift.IsBoundedCoercive c U κ B) (hκ : 0 < κ)
    (hF : MemVectorL2On U F) (hG : MemVectorL2On U G) :
    eLpNorm (fun x => formMagnitude (symmPart (c x)) (F x + G x)) 2 (volume.restrict U) ≤
      eLpNorm (fun x => formMagnitude (symmPart (c x)) (F x)) 2 (volume.restrict U) +
        eLpNorm (fun x => formMagnitude (symmPart (c x)) (G x)) 2 (volume.restrict U) := by
  let f := fun x => formMagnitude (symmPart (c x)) (F x)
  let g := fun x => formMagnitude (symmPart (c x)) (G x)
  have hsum : MemVectorL2On U (fun x => F x + G x) := fun i => (hF i).add (hG i)
  have hL := (memLp_formMagnitude_energy hC hκ.le hsum).1
  refine (eLpNorm_mono_ae_real hL.aestronglyMeasurable ?_).trans
    (eLpNorm_add_le (f := f) (g := g) (by norm_num))
  filter_upwards [hC.coercive] with x hx
  have hp := symmPart_posDef hκ (fun v => (hx v).trans_eq (vecDot_symmPart_matVecMul _ _).symm)
  rw [Real.norm_of_nonneg (formMagnitude_nonneg _ _)]
  exact formMagnitude_add hp (F x) (G x)

end IsotropicDrift.Foundations.DirichletCore
