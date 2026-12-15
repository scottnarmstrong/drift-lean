/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CellStripBound
import PDEFoundation.Ambient.EllipticNormalization
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Energy measure of the comparison

The finite measure used to select the grid origin has mass at most
(D_0^2) (Section 11).
-/

public section

open Filter MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {U : Set (Vec d)}

private theorem toReal_eLpNorm_sqrt_sq {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    Real.sqrt (∫ x in U, f x ^ 2) = (eLpNorm f 2 (volume.restrict U)).toReal := by
  rw [← toReal_eLpNorm_two_sq_eq_integral_sq hf, Real.sqrt_sq ENNReal.toReal_nonneg]

private theorem sqrt_add_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith only [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The nonnegative integrable density in Section 11 defines a finite measure
on the entire space, with the printed bound by (D_0). -/
theorem exists_constitutive_energy_measure {u : ℝ} (hu : 0 ≤ u)
    {c : Vec d → Mat d} {DV DG : Vec d → Vec d} {F : Vec d → ℝ}
    (hv : VecMemLp 2 U DV) (hg : VecMemLp 2 U DG)
    (hq : VecMemLp 2 U (fun x => matVecMul (c x) (DV x)))
    (hf : MemLp F 2 (volume.restrict U))
    (hpos : ∀ᵐ x ∂volume.restrict U, 0 ≤ vecDot (DV x) (matVecMul (symmPart (c x)) (DV x))) :
    ∃ μ : Measure (Vec d), IsFiniteMeasure μ ∧
      (∀ A : Set (Vec d), MeasurableSet A → μ.real A =
        ∫ x in A ∩ U, constitutiveDensity u c DV DG F x) ∧
      Real.sqrt (μ.real univ) ≤
        Real.sqrt (∫ x in U, vecDot (DV x) (matVecMul (symmPart (c x)) (DV x))) +
          (vecLpNorm 2 U DG).toReal + u * (eLpNorm F 2 (volume.restrict U)).toReal := by
  let e := fun x => vecDot (DV x) (matVecMul (symmPart (c x)) (DV x))
  let G := fun x => vecNormSq (DG x)
  let f := fun x => u ^ 2 * F x ^ 2
  let D := constitutiveDensity u c DV DG F
  let μ := (volume.restrict U).withDensity (fun x => ENNReal.ofReal (D x))
  have he : IntegrableOn e U := by
    have heq : e = fun x => vecDot (matVecMul (c x) (DV x)) (DV x) := by
      funext x
      dsimp only [e]
      rw [vecDot_symmPart_matVecMul, vecDot_comm]
    rw [heq]
    exact integrableOn_vecDot_of_memVectorL2On hq hv
  have hG : IntegrableOn G U := integrableOn_vecNormSq_of_memVectorL2On hg
  have hF : IntegrableOn f U := hf.integrable_sq.const_mul _
  have hD : IntegrableOn D U := (he.add hG).add hF
  have hD₀ : ∀ᵐ x ∂volume.restrict U, 0 ≤ D x := hpos.mono fun _ hx =>
    add_nonneg (add_nonneg hx (vecNormSq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hμ : ∀ A : Set (Vec d), MeasurableSet A →
      μ A = ENNReal.ofReal (∫ x in A ∩ U, D x) := by
    intro A hA
    dsimp only [μ]
    rw [withDensity_apply _ hA, Measure.restrict_restrict hA,
      ← ofReal_integral_eq_lintegral_ofReal (hD.mono_set inter_subset_right)
        (ae_mono (Measure.restrict_mono_set volume inter_subset_right) hD₀)]
  have hμR (A : Set (Vec d)) (hA : MeasurableSet A) :
      μ.real A = ∫ x in A ∩ U, D x := by
    exact (congrArg ENNReal.toReal (hμ A hA)).trans (ENNReal.toReal_ofReal
      (integral_nonneg_of_ae (ae_mono (Measure.restrict_mono_set volume inter_subset_right) hD₀)))
  refine ⟨μ, ⟨?_,⟩, hμR, ?_⟩
  · rw [hμ univ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  rw [hμR univ MeasurableSet.univ, univ_inter]
  change Real.sqrt (∫ x in U, (e + G) x + f x) ≤ _
  rw [integral_add (he.add hG) hF]
  simp only [Pi.add_apply, integral_add he hG]
  have he₀ : 0 ≤ ∫ x in U, e x := integral_nonneg_of_ae hpos
  have hG₀ : 0 ≤ ∫ x in U, G x := integral_nonneg fun _ => vecNormSq_nonneg _
  have hf₀ : 0 ≤ ∫ x in U, f x := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have f_eq : Real.sqrt (∫ x in U, f x) = u * (eLpNorm F 2 (volume.restrict U)).toReal := by
    change Real.sqrt (∫ x in U, u ^ 2 * F x ^ 2) = _
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu,
      toReal_eLpNorm_sqrt_sq hf]
  have g_eq : Real.sqrt (∫ x in U, G x) = (vecLpNorm 2 U DG).toReal := by
    have hG' : MemVectorL2On U DG := hg
    unfold G vecLpNorm
    rw [show (fun x => vecNormSq (DG x)) = (fun x => vecEuclideanNorm (DG x) ^ 2) from
      funext fun _ => (vecEuclideanNorm_sq _).symm, toReal_eLpNorm_sqrt_sq hG'.memLp_vecEuclideanNorm]
  exact ((sqrt_add_bound (add_nonneg he₀ hG₀) hf₀).trans (add_le_add_left
    (sqrt_add_bound he₀ hG₀) _)).trans_eq (by rw [g_eq, f_eq])

end IsotropicDrift.Foundations.ConstitutiveCore
