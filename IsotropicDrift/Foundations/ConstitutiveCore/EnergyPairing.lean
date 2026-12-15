/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.AdmissibleIdentity
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import PDEFoundation.Euler.L2Limit
import PDEFoundation.Measure.LpPower

/-!
# Energy Cauchy–Schwarz for the constitutive pairing

The residual of the dual minimizer is paired against the comparison
gradient in the coefficient's energy metric
(Section 11).
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {U : Set (Vec d)}

private theorem posDef_symmPart {m : Mat d} {lam : ℝ}
    (hlam : 0 < lam) (h : ∀ v : Vec d, lam * vecNormSq v ≤ cgSymmNormSq m v) :
    (symmPart m).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · exact isHermitian_iff_isSymm.mpr (isSymm_symmPart m)
  · intro v hv
    simp only [star_trivial]
    have hnorm : 0 < vecNormSq v := lt_of_le_of_ne (vecNormSq_nonneg _) (fun he => hv (vecNormSq_eq_zero he.symm))
    exact (mul_pos hlam hnorm).trans_le (h v)

private theorem abs_vecDot_symmPart_le {m : Mat d} (h : (symmPart m).PosDef) (a b : Vec d) :
    |vecDot a (matVecMul (symmPart m) b)| ≤
      Real.sqrt (cgSymmNormSq m a) * Real.sqrt (cgSymmNormSq m b) := by
  have ha : 0 ≤ cgSymmNormSq m a := by
    simpa only [star_trivial, cgSymmNormSq] using h.posSemidef.dotProduct_mulVec_nonneg a
  have hb : 0 ≤ cgSymmNormSq m b := by
    simpa only [star_trivial, cgSymmNormSq] using h.posSemidef.dotProduct_mulVec_nonneg b
  have hsq := h.star_dotProduct_mulVec_mul_le a b
  simp only [star_trivial] at hsq
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, sq_abs]
  change (a ⬝ᵥ (symmPart m *ᵥ b)) ^ 2 ≤ cgSymmNormSq m a * cgSymmNormSq m b
  simpa only [pow_two, cgSymmNormSq] using hsq

private theorem memLp_sqrt_of_integrable_of_ae_nonneg {f : Vec d → ℝ}
    (hf : IntegrableOn f U) (hpos : 0 ≤ᵐ[volume.restrict U] f) :
    MemLp (fun x => Real.sqrt (f x)) 2 (volume.restrict U) := by
  apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
    hf.aestronglyMeasurable)).2
  refine hf.congr ?_
  filter_upwards [hpos] with x hx
  exact (Real.sq_sqrt hx).symm

private theorem sqrt_norm_eq_of_integrable_of_ae_nonneg {f : Vec d → ℝ}
    (hf : IntegrableOn f U) (hpos : 0 ≤ᵐ[volume.restrict U] f) :
    (eLpNorm (fun x => Real.sqrt (f x)) 2 (volume.restrict U)).toReal =
      Real.sqrt (∫ x in U, f x) := by
  have h := toReal_eLpNorm_two_sq_eq_integral_sq (memLp_sqrt_of_integrable_of_ae_nonneg hf hpos)
  rw [integral_congr_ae (show (fun x => (Real.sqrt (f x)) ^ 2) =ᵐ[volume.restrict U] f from
    hpos.mono fun _ hx => Real.sq_sqrt hx)] at h
  rw [← h, Real.sqrt_sq ENNReal.toReal_nonneg]

/-- The weighted (L^2) Cauchy–Schwarz inequality on the portion of a retained
cube where the two coefficients agree (Section 11). -/
theorem abs_setIntegral_vecDot_symmPart_le {m : Vec d → Mat d} {a b : Vec d → Vec d}
    {lam : ℝ} (hlam : 0 < lam) (hfloor : ∀ᵐ x ∂volume.restrict U,
      ∀ v : Vec d, lam * vecNormSq v ≤ cgSymmNormSq (m x) v)
    (ha : IntegrableOn (fun x => cgSymmNormSq (m x) (a x)) U)
    (hb : IntegrableOn (fun x => cgSymmNormSq (m x) (b x)) U) :
    |∫ x in U, vecDot (a x) (matVecMul (symmPart (m x)) (b x))| ≤
      Real.sqrt (∫ x in U, cgSymmNormSq (m x) (a x)) *
        Real.sqrt (∫ x in U, cgSymmNormSq (m x) (b x)) := by
  have hpos := hfloor.mono fun _ hx => posDef_symmPart hlam hx
  let A := fun x => cgSymmNormSq (m x) (a x)
  let B := fun x => cgSymmNormSq (m x) (b x)
  have hnonneg (v : Vec d → Vec d) : 0 ≤ᵐ[volume.restrict U] (fun x => cgSymmNormSq (m x) (v x)) := by
    filter_upwards [hpos] with x hx
    change 0 ≤ cgSymmNormSq (m x) (v x)
    simpa only [star_trivial, cgSymmNormSq] using hx.posSemidef.dotProduct_mulVec_nonneg (v x)
  have hma := memLp_sqrt_of_integrable_of_ae_nonneg ha (hnonneg a)
  have hmb := memLp_sqrt_of_integrable_of_ae_nonneg hb (hnonneg b)
  have hp : (fun x => |vecDot (a x) (matVecMul (symmPart (m x)) (b x))|) ≤ᵐ[volume.restrict U]
      fun x => Real.sqrt (A x) * Real.sqrt (B x) := by
    filter_upwards [hpos] with x hx
    exact abs_vecDot_symmPart_le hx _ _
  have hcs := abs_integral_mul_le_eLpNorm_two hma hmb
  rw [sqrt_norm_eq_of_integrable_of_ae_nonneg ha (hnonneg a),
    sqrt_norm_eq_of_integrable_of_ae_nonneg hb (hnonneg b)] at hcs
  calc
    _ ≤ ∫ x in U, Real.sqrt (A x) * Real.sqrt (B x) :=
      (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun _ => abs_nonneg _) (hma.integrable_mul hmb) hp)
    _ ≤ _ := (le_abs_self _).trans hcs

/-- The minimizer residual is exactly the symmetric part applied to its
energy-coordinate residual (Section 11). -/
theorem matVecMul_symmPart_sub_cgTheta {m : Mat d} {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ v : Vec d, lam * vecNormSq v ≤ cgSymmNormSq m v) (a b : Vec d) :
    matVecMul (symmPart m) (a - cgTheta m a b) = matVecMul m a - b := by
  have he : ∀ v : Vec d, lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart m) v) := h
  have hs := isUnit_det_symmPart hlam he
  change (symmPart m) *ᵥ (a - cgTheta m a b) = m *ᵥ a - b
  rw [cgTheta, mulVec_sub, mulVec_mulVec, Matrix.mul_nonsing_inv _ hs, one_mulVec]
  have hsk : symmPart m + skewPart m = m := by
    ext i j
    simp only [symmPart, skewPart, Matrix.add_apply]
    ring
  have hm : m *ᵥ a = (symmPart m) *ᵥ a + (skewPart m) *ᵥ a :=
    (congrArg (fun M : Mat d => M *ᵥ a) hsk).symm.trans (add_mulVec _ _ _)
  rw [hm]
  abel

end IsotropicDrift.Foundations.ConstitutiveCore
