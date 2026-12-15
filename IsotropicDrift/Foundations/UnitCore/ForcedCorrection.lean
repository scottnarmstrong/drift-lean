/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughDrift.Principal
import IsotropicDrift.Foundations.Truncation.Additive
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.UnitCore.Comparison
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.Ch4.H10Algebra

/-!
# The zero-trace forced correction

For Section 13, solve the coercive flux equation and use
l.truncation(i) on both signs. The norm on the forcing here is ordinary
Lebesgue L²ᵈ, as in (T2), and the gain is |Z| to the power 1/(2d).
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift Truncation
open scoped RoughDrift

variable {d : ℕ} {U : Set (Vec d)}

private theorem fluxMagnitude_neg (a : Mat d) (F : Vec d) :
    fluxMagnitude a (-F) = fluxMagnitude a F := by
  unfold fluxMagnitude
  apply congrArg Real.sqrt
  change vecDot (-F) (Matrix.mulVec (symmPart a)⁻¹ (-F)) =
    vecDot F (Matrix.mulVec (symmPart a)⁻¹ F)
  rw [Matrix.mulVec_neg]
  simp only [vecDot, Pi.neg_apply, neg_mul_neg]

private theorem exists_zero_trace_flux (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {a : CoeffField d} {κ M : ℝ} (hκ : 0 < κ) (ha : IsBoundedCoercive a U κ M)
    {F : Vec d → Vec d} (hF : MemVectorL2On U F) :
    ∃ v : H10Function U, IsWeakDivergenceFormH10SolutionOn a U v.toH1Function 0 F := by
  let P := principalForm hU ha
  have hP : IsCoercive P := isCoercive_principalForm hd hU hUb hκ ha
  let L := -(fluxIntoDual hU hF.toHilbertVectorLp)
  let A := hP.continuousLinearEquivOfBilin
  let z := A.symm ((toDual ℝ (Rellich.H10HilbertGraph hU)).symm L)
  obtain ⟨v, hv⟩ := exists_toH10HilbertGraph hU z
  refine ⟨v, fun φ => ?_⟩
  have h := hP.continuousLinearEquivOfBilin_apply z (toH10HilbertGraph hU φ)
  rw [show hP.continuousLinearEquivOfBilin z = _ from A.apply_symm_apply _, toDual_symm_apply] at h
  rw [← hv] at h
  simp only [P, principalForm, ContinuousLinearMap.comp_apply, h10Gradient_toH10HilbertGraph,
    principalIntoDual_apply, L, neg_apply, fluxIntoDual_apply] at h
  refine ⟨⟨integrableOn_vecDot_of_memVectorL2On
      (ha.memVectorL2On_matVecMul v.gradMemL2) φ.gradMemL2, ?_,
      integrableOn_vecDot_of_memVectorL2On hF φ.gradMemL2⟩, ?_⟩
  · simp only [Pi.zero_apply, zero_mul, integrableOn_zero]
  · simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] using h.symm

/-- Additive truncation gives the first estimate in Section 13,
when the forcing is the actual flux uF on the exterior of the cores. -/
theorem exists_forced_correction_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (U E Z : Set (Vec d)), IsOpen U → Bornology.IsBounded U →
      MeasurableSet E → MeasurableSet Z → Z ⊆ E → E ⊆ U →
    ∀ (a : CoeffField d) (κ M Λ : ℝ), 0 < κ → 0 ≤ Λ → IsBoundedCoercive a U κ M →
      (∀ᵐ x ∂volumeOn E, ∀ v : Vec d,
        (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
      (∀ w : H10Function U,
        (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Z)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn E)).toReal) →
    ∀ F : Vec d → Vec d, AEStronglyMeasurable F (volumeOn U) →
      MemLp (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal (2 * (d : ℝ))) (volumeOn U) →
      (∀ᵐ x ∂volumeOn (U \ Z), F x = 0) →
    ∃ v : H10Function U, IsWeakDivergenceFormH10SolutionOn a U v.toH1Function 0 F ∧
      ∀ᵐ x ∂volumeOn U, |v x| ≤
        C * Λ * (volume Z).toReal ^ (1 / (2 * (d : ℝ))) *
          (eLpNorm (fun y => vecEuclideanNorm (F y)) (ENNReal.ofReal (2 * (d : ℝ)))
            (volumeOn Z)).toReal := by
  obtain ⟨C, hC, hadd⟩ := additive d hd
  let K := (Real.sqrt (1 / 2 : ℝ))⁻¹
  have hK : 0 < K := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  refine ⟨C * K * K, mul_pos (mul_pos hC hK) hK, ?_⟩
  intro U E Z hU hUb hE hZ hZE hEU a κ M Λ hκ hΛ ha hSharp hSob F hFm hF hFzero
  let p := ENNReal.ofReal (2 * (d : ℝ))
  let μ := volumeOn U
  let ν := volumeOn Z
  have hfin : volume U ≠ ∞ := hUb.measure_lt_top.ne
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have hν : ν ≤ μ := Measure.restrict_mono_set volume (hZE.trans hEU)
  have hSharpZ := ae_mono (Measure.restrict_mono_set volume hZE) hSharp
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 2 ≤ p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hd'])
  have hF₂ : MemVectorL2On U F := fun i =>
    (hF.mono_exponent hp).mono ((continuous_apply i).comp_aestronglyMeasurable hFm)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
        exact (norm_le_pi_norm (F x) i).trans (norm_le_vecEuclideanNorm _))
  obtain ⟨v, hsol⟩ := exists_zero_trace_flux hd hU hUb hκ ha hF₂
  have ha' : AEMeasurable a μ :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j => (ha.meas i j).aemeasurable
  have hell : ∀ᵐ x ∂μ, ∀ w : Vec d, κ * vecNormSq w ≤ vecDot w (matVecMul (symmPart (a x)) w) :=
    ha.coercive.mono fun x hx w => (hx w).trans_eq (vecDot_matVecMul_symmPart _ _).symm
  have hpospart := memH10_positivePart hU hfin v (show 0 ≤ (0 : ℝ) from le_rfl)
  have hpospart' : MemH10 U (fun y => max (v y - 0) 0) := hpospart
  have hup := hadd U E Z hU hUb hE hZ hZE hEU a κ (1 / 2) Λ hκ (by norm_num)
    ha' ⟨M, ha.bound⟩ hell hSharp hSob F hFm hF hFzero v.toH1Function hsol 0 hpospart'
  let vn := h10Sub (h10Sub v v) v
  have hvn : vn.toH1Function = H1Function.const 0 - v.toH1Function := by
    apply H1Function.ext
    · funext x
      change v x - v x - v x = 0 - v x
      rw [sub_self]
    · funext x
      change v.grad x - v.grad x - v.grad x = 0 - v.grad x
      rw [sub_self]
  have hsoln : IsWeakDivergenceFormH10SolutionOn a U vn.toH1Function 0 (fun x => -F x) :=
    hvn.symm ▸ neg_divergence_form hsol
  have hnormn : (fun x => vecEuclideanNorm (-F x)) = fun x => vecEuclideanNorm (F x) :=
    funext fun x => vecEuclideanNorm_neg _
  have hFneg : MemLp (fun x => vecEuclideanNorm (-F x)) p μ := hnormn.symm ▸ hF
  have hzn : ∀ᵐ x ∂volumeOn (U \ Z), -F x = 0 := hFzero.mono fun _ h => by rw [h, neg_zero]
  have hpospartn := memH10_positivePart hU hfin vn (show 0 ≤ (0 : ℝ) from le_rfl)
  have hlo := hadd U E Z hU hUb hE hZ hZE hEU a κ (1 / 2) Λ hκ (by norm_num)
    ha' ⟨M, ha.bound⟩ hell hSharp hSob (fun x => -F x) hFm.neg hFneg hzn vn.toH1Function hsoln
    0 hpospartn
  have hflux : MemLp (fun x => fluxMagnitude (a x) (F x)) p ν :=
    memLp_fluxMagnitude hκ (ha'.mono_measure hν) (hFm.mono_measure hν)
      (hF.mono_measure hν) (ae_mono hν hell)
  have hmul : MemLp (fun x => K * vecEuclideanNorm (F x)) p ν := (hF.mono_measure hν).const_mul K
  have hq' : eLpNorm (fun x => fluxMagnitude (a x) (F x)) p ν ≤
      eLpNorm (fun x => K * vecEuclideanNorm (F x)) p ν := by
    apply eLpNorm_mono_ae hflux.aestronglyMeasurable
    filter_upwards [hSharpZ] with x hx
    have hnn : 0 ≤ fluxMagnitude (a x) (F x) := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg hnn,
      Real.norm_of_nonneg (mul_nonneg hK.le (vecEuclideanNorm_nonneg _))]
    exact fluxMagnitude_le (by norm_num) hx _
  have hq : (eLpNorm (fun x => fluxMagnitude (a x) (F x)) p ν).toReal ≤
      K * (eLpNorm (fun x => vecEuclideanNorm (F x)) p ν).toReal := by
    refine (ENNReal.toReal_mono hmul.eLpNorm_ne_top hq').trans_eq ?_
    rw [show (fun x => K * vecEuclideanNorm (F x)) = K • (fun x => vecEuclideanNorm (F x)) from rfl,
      eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg hK.le]
  refine ⟨v, hsol, ?_⟩
  simp only [fluxMagnitude_neg] at hlo
  filter_upwards [hup, hlo] with x hx hy
  have he : vn x = -v x := by
    rw [hvn]
    exact zero_sub _
  simp only [zero_add] at hx hy
  rw [he] at hy
  refine (abs_le.mpr ⟨neg_le.mp hy, hx⟩).trans ?_
  let s := (volume Z).toReal ^ (1 / (2 * (d : ℝ)))
  have hs : 0 ≤ s := Real.rpow_nonneg ENNReal.toReal_nonneg _
  calc
    _ ≤ (C * Λ * K * s) * (K * (eLpNorm (fun y => vecEuclideanNorm (F y)) p ν).toReal) :=
      mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg (mul_nonneg hC.le hΛ) hK.le) hs)
    _ = _ := by ring

end IsotropicDrift.Foundations.UnitCore
