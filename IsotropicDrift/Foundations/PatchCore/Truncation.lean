/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolevSmooth
import IsotropicDrift.Foundations.SobolevAdapt.ChainRule
import IsotropicDrift.Foundations.Truncation.Additive
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Essential maximum estimate for the patch solve

Additive truncation applied to both signs of the zero-trace solution,
as in Section 11 of an earlier version. The bound retains the volume of the load set
until that volume is estimated using the enclosing ball. (the change of sign).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE PDE.Ch4Infra

variable {d : ℕ} {B : Set (Vec d)} {a : Vec d → Mat d} {F : Vec d → Vec d}

private theorem patch_neg_weakSolution (u : H1Function B)
    (hu : IsWeakDivergenceFormH10SolutionOn a B u 0 F) :
    IsWeakDivergenceFormH10SolutionOn a B (-u) 0 (-F) := by
  have hflux (v : Vec d → Vec d) (x : Vec d) :
      vecDot (matVecMul (a x) ((-u).grad x)) (v x) =
        -vecDot (matVecMul (a x) (u.grad x)) (v x) := by
    change dotProduct ((a x).mulVec (-u.grad x)) (v x) =
      -dotProduct ((a x).mulVec (u.grad x)) (v x)
    rw [Matrix.mulVec_neg, neg_dotProduct]
  have hforce (v : Vec d → Vec d) (x : Vec d) :
      vecDot ((-F) x) (v x) = -vecDot (F x) (v x) :=
    neg_dotProduct _ _
  intro v
  obtain ⟨hI, heq⟩ := hu v
  refine ⟨⟨?_, hI.source_integrable, ?_⟩, ?_⟩
  · exact hI.flux_integrable.neg.congr (ae_of_all _ fun x => (hflux _ x).symm)
  · exact hI.forcing_integrable.neg.congr (ae_of_all _ fun x => (hforce _ x).symm)
  · simp only [hflux, hforce, integral_neg, Pi.zero_apply, zero_mul, integral_zero,
      zero_sub, neg_neg] at heq ⊢
    rw [heq, neg_neg]

private theorem patch_fluxMagnitude_neg (M : Mat d) (V : Vec d) :
    Truncation.fluxMagnitude M (-V) = Truncation.fluxMagnitude M V := by
  unfold Truncation.fluxMagnitude Truncation.formMagnitude
  change Real.sqrt (dotProduct (-V) ((symmPart M)⁻¹.mulVec (-V))) =
    Real.sqrt (dotProduct V ((symmPart M)⁻¹.mulVec V))
  rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- The two-sided estimate in Section 11 of an earlier version from the exterior floor and
the Sobolev inequality of Section 11 of an earlier version, as an unnormalized norm estimate. -/
theorem patch_dirichlet_truncation (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B E D : Set (Vec d)), IsOpen B → Bornology.IsBounded B →
      MeasurableSet E → MeasurableSet D → D ⊆ E → E ⊆ B →
      ∀ (a : Vec d → Mat d) (μ lam Λ : ℝ), 0 < μ → 0 < lam → 0 ≤ Λ →
      AEMeasurable a (volume.restrict B) →
      (∃ M : ℝ, ∀ᵐ x ∂volume.restrict B, OpNormLe (a x) M) →
      (∀ᵐ x ∂volume.restrict B, ∀ v : Vec d,
        μ * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
      (∀ᵐ x ∂volume.restrict E, ∀ v : Vec d,
        lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
      (∀ z : H10Function B,
        (eLpNorm z.toFun (sobolevTwoStar d) (volume.restrict D)).toReal ≤
          Λ * (vecLpNorm 2 E z.grad).toReal) →
      ∀ F : Vec d → Vec d, AEStronglyMeasurable F (volume.restrict B) →
      MemLp (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict B) →
      (∀ᵐ x ∂volume.restrict (B \ D), F x = 0) →
      ∀ u : H10Function B, IsWeakDivergenceFormH10SolutionOn a B u.toH1Function 0 F →
        eLpNorm u.toFun ⊤ (volume.restrict B) ≤
          ENNReal.ofReal (C * Λ * lam⁻¹ * (volume D).toReal ^ (1 / (2 * (d : ℝ)))) *
            vecLpNorm (2 * d : ℕ) D F := by
  obtain ⟨C, hC, htrunc⟩ := Truncation.additive d hd
  refine ⟨C, hC, ?_⟩
  intro B E D hB hBb hEm hDm hDE hEB a μ lam Λ hμ hlam hΛ ha hbound hc hfloor hSob
    F hFm hF hFzero u hu
  let p := ENNReal.ofReal (2 * (d : ℝ))
  have hp : ((2 * d : ℕ) : ℝ≥0∞) = p := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hfin : volume B ≠ ⊤ := hBb.measure_lt_top.ne
  have hle : volume.restrict D ≤ volume.restrict B := Measure.restrict_mono_set _ (hDE.trans hEB)
  have hfloorD := ae_mono (Measure.restrict_mono_set volume hDE) hfloor
  have hFD : MemLp (fun x => vecEuclideanNorm (F x)) p (volume.restrict D) := hF.mono_measure hle
  let G := fun x => Truncation.fluxMagnitude (a x) (F x)
  let N := (eLpNorm G p (volume.restrict D)).toReal
  let V := (volume D).toReal ^ (1 / (2 * (d : ℝ)))
  let M := C * Λ * (Real.sqrt lam)⁻¹ * V * N
  have hpospart (z : H10Function B) : MemH10 B (fun x => max (z x - 0) 0) :=
    memH10_positivePart hB hfin z (by norm_num)
  have hupper := htrunc B E D hB hBb hEm hDm hDE hEB a μ lam Λ hμ hlam ha hbound hc hfloor hSob
    F hFm hF hFzero u.toH1Function hu 0 (hpospart u)
  have hnegLip : LipschitzWith 1 (fun t : ℝ => -t) := isometry_neg.lipschitzWith
  have hnmem : MemH10 B (fun x => -u.toH1Function.toFun x) :=
    SobolevAdapt.memH10_compLipschitz hB hfin u hnegLip neg_zero
  let un := ofMemH10 hB (-u.toH1Function) hnmem
  have hFn : MemLp (fun x => vecEuclideanNorm ((-F) x)) p (volume.restrict B) := by
    simpa only [Pi.neg_apply, vecEuclideanNorm_neg] using hF
  have hnegative := htrunc B E D hB hBb hEm hDm hDE hEB a μ lam Λ hμ hlam ha hbound hc hfloor hSob
    (-F) hFm.neg hFn (hFzero.mono fun x hx => by rw [Pi.neg_apply, hx, neg_zero])
    un.toH1Function (patch_neg_weakSolution u.toH1Function hu) 0 (hpospart un)
  have hM : ∀ᵐ x ∂volume.restrict B, ‖u.toFun x‖ ≤ M := by
    filter_upwards [hupper, hnegative] with x hx hnx
    simp only [zero_add, Pi.neg_apply, patch_fluxMagnitude_neg] at hx hnx
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨neg_le.mp hnx, hx⟩
  have hG : MemLp G p (volume.restrict D) :=
    Truncation.memLp_fluxMagnitude hlam (ha.mono_measure hle) (hFm.mono_measure hle) hFD hfloorD
  have hmul :
      eLpNorm G p (volume.restrict D) ≤ eLpNorm ((Real.sqrt lam)⁻¹ •
        (fun x => vecEuclideanNorm (F x))) p (volume.restrict D) := by
    apply eLpNorm_mono_ae_real hG.aestronglyMeasurable
    filter_upwards [hfloorD] with x hx
    change ‖Truncation.fluxMagnitude (a x) (F x)‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ Truncation.fluxMagnitude (a x) (F x)
      from Real.sqrt_nonneg _)]
    exact Truncation.fluxMagnitude_le hlam hx _
  have hs : 0 ≤ (Real.sqrt lam)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hcmp := ENNReal.toReal_mono (hFD.const_mul (Real.sqrt lam)⁻¹).eLpNorm_ne_top hmul
  change (eLpNorm G p (volume.restrict D)).toReal ≤
    (eLpNorm ((Real.sqrt lam)⁻¹ • (fun x => vecEuclideanNorm (F x))) p
      (volume.restrict D)).toReal at hcmp
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal hs,
    ENNReal.toReal_ofReal hs] at hcmp
  change N ≤ (Real.sqrt lam)⁻¹ * (eLpNorm (fun x => vecEuclideanNorm (F x)) p
    (volume.restrict D)).toReal at hcmp
  rw [← hp] at hcmp
  have hM' : M ≤ (C * Λ * lam⁻¹ * V) * (vecLpNorm (2 * d : ℕ) D F).toReal := by
    have hr : (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ = lam⁻¹ := by
      rw [← mul_inv, ← pow_two, Real.sq_sqrt hlam.le]
    change N ≤ (Real.sqrt lam)⁻¹ * (vecLpNorm (2 * d : ℕ) D F).toReal at hcmp
    calc
      M ≤ (C * Λ * (Real.sqrt lam)⁻¹ * V) *
          ((Real.sqrt lam)⁻¹ * (vecLpNorm (2 * d : ℕ) D F).toReal) :=
        mul_le_mul_of_nonneg_left hcmp
          (mul_nonneg (mul_nonneg (mul_nonneg hC.le hΛ) hs) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      _ = (C * Λ * ((Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹) * V) *
          (vecLpNorm (2 * d : ℕ) D F).toReal := by ring
      _ = _ := by rw [hr]
  rw [eLpNorm_exponent_top u.toH1Function.memL2.aestronglyMeasurable]
  have hNfin : vecLpNorm (2 * d : ℕ) D F ≠ ⊤ := by
    rw [vecLpNorm, hp]
    exact hFD.eLpNorm_ne_top
  refine (eLpNormEssSup_le_of_ae_bound (hM.mono fun x hx => hx.trans hM')).trans_eq ?_
  rw [ENNReal.ofReal_mul (by
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le hΛ) (inv_nonneg.mpr hlam.le))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)), ENNReal.ofReal_toReal hNfin]

end IsotropicDrift.Foundations.PatchCore
