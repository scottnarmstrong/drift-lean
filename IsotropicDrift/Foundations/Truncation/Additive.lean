/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.AdditiveEnergy
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import IsotropicDrift.Foundations.Truncation.Coercivity
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.Truncation.LevelSet
import IsotropicDrift.Foundations.Truncation.SobolevConstant

/-!
# Truncation for additive sources

Part (i) of Lemma l.truncation in Section 8. All seminorms use
restricted Lebesgue measure.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.Truncation

private theorem critical_inv {d : ℕ} (hd : 3 ≤ d) :
    1 / (sobolevTwoStar d : ℝ≥0∞).toReal = ((d : ℝ) - 2) / (2 * d) := by
  rw [ENNReal.coe_toReal, one_div, inv_sobolevTwoStar hd, NNReal.coe_inv, NNReal.coe_ofNat]
  have h : (d : ℝ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by omega)
  field_simp

private theorem critical_ne_zero {d : ℕ} (hd : 3 ≤ d) : (sobolevTwoStar d : ℝ≥0∞) ≠ 0 := by
  have h := critical_inv hd
  intro hz
  rw [hz, ENNReal.toReal_zero, div_zero] at h
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact (div_pos (by linarith only [hd']) (by positivity)).ne' h.symm

/-- An additive flux supported in Z bounds a weak solution above its trace cap
by the critical Sobolev constant times the weighted flux and the volume gain. -/
theorem additive (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (U E Z : Set (Vec d)), IsOpen U → Bornology.IsBounded U →
      MeasurableSet E → MeasurableSet Z → Z ⊆ E → E ⊆ U →
    ∀ (a : Vec d → Mat d) (c lam Λ : ℝ), 0 < c → 0 < lam →
      AEMeasurable a (volume.restrict U) →
      (∃ B : ℝ, ∀ᵐ x ∂volume.restrict U, ∀ v,
        vecEuclideanNorm (matVecMul (a x) v) ≤ B * vecEuclideanNorm v) →
      (∀ᵐ x ∂volume.restrict U, ∀ v,
        c * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
      (∀ᵐ x ∂volume.restrict E, ∀ v,
        lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v)) →
      (∀ w : H10Function U,
        (eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict Z)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict E)).toReal) →
    ∀ (F : Vec d → Vec d), AEStronglyMeasurable F (volume.restrict U) →
      MemLp (fun x => vecEuclideanNorm (F x)) (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict (U \ Z), F x = 0) →
    ∀ (u : H1Function U), IsWeakDivergenceFormH10SolutionOn a U u 0 F →
    ∀ M : ℝ, MemH10 U (fun x => max (u x - M) 0) →
      ∀ᵐ x ∂volume.restrict U, u x ≤ M +
        C * Λ * (Real.sqrt lam)⁻¹ * (volume Z).toReal ^ (1 / (2 * (d : ℝ))) *
          (eLpNorm (fun x => fluxMagnitude (a x) (F x)) (ENNReal.ofReal (2 * (d : ℝ)))
            (volume.restrict Z)).toReal := by
  refine ⟨(2 : ℝ) ^ ((d : ℝ) - 1), Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  intro U E Z hU hUB _ hZ hZE hEU a c lam Λ hc hlam ha hbound hell hellE hSob
    F hFm hF hFzero u hsol M hM
  obtain ⟨B, hB⟩ := hbound
  have hB' := hB.mono fun x hx v => (hx v).trans
    (mul_le_mul_of_nonneg_right (le_max_left B 0) (vecEuclideanNorm_nonneg v))
  let μ := volume.restrict U
  let ν := volume.restrict Z
  let hfin : volume U ≠ ∞ := hUB.measure_lt_top.ne
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have hZU := hZE.trans hEU
  have hν : ν ≤ μ := Measure.restrict_mono_set _ hZU
  let : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  let D := (eLpNorm (fun x => fluxMagnitude (a x) (F x)) (ENNReal.ofReal (2 * (d : ℝ))) ν).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  let V := (volume Z).toReal
  let L := max Λ 0
  let Γ := L * (Real.sqrt lam)⁻¹ * D
  have hΓ : 0 ≤ Γ := mul_nonneg (mul_nonneg (le_max_right _ _)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))) hD
  have hflux := memLp_fluxMagnitude hc (ha.mono_measure hν) (hFm.mono_measure hν)
    (hF.mono_measure hν) (ae_mono hν hell)
  let f := u.memL2.aestronglyMeasurable.mk u.toFun
  have hf : Measurable f := u.memL2.aestronglyMeasurable.measurable_mk
  have huf : u.toFun =ᵐ[μ] f := u.memL2.aestronglyMeasurable.ae_eq_mk
  let N : ℝ → ℝ := fun k => (ν {x | k < f x}).toReal
  have hN : ∀ k, 0 ≤ N k := fun _ => ENNReal.toReal_nonneg
  have hmono : Antitone N := fun _ _ h => ENNReal.toReal_mono (measure_lt_top ν _).ne
    (measure_mono fun _ hx => h.trans_lt hx)
  have hNV : N M ≤ V := by
    have he : ν univ = volume Z := Measure.restrict_apply_univ Z
    rw [show V = (ν univ).toReal from congrArg ENNReal.toReal he.symm]
    exact ENNReal.toReal_mono (measure_lt_top ν univ).ne (measure_mono (subset_univ _))
  let w (k : ℝ) (hk : M ≤ k) := ofMemH10 hU (positivePart hU hfin u k)
    (memH10_positivePart_of_le hU hfin u hM hk)
  let W (k : ℝ) := fun x => formMagnitude (symmPart (a x)) ((positivePart hU hfin u k).grad x)
  have hW (k : ℝ) : MemLp (W k) 2 μ := by
    let g := (positivePart hU hfin u k).gradMemL2
    exact memLp_formMagnitude (le_max_right B 0) ha
      (aemeasurable_pi_iff.2 fun i => (g i).aemeasurable).aestronglyMeasurable
      g.memLp_vecEuclideanNorm (hB'.mono fun _ hx => hx _)
  have henergy (k : ℝ) (hk : M ≤ k) :
      (eLpNorm (W k) 2 μ).toReal ≤ D * N k ^ (((d : ℝ) - 1) / (2 * d)) :=
    positivePart_energy_le hd hU hfin hZ hZU hc (le_max_right B 0) ha hell hB' hflux hFzero
      hsol huf k (memH10_positivePart_of_le hU hfin u hM hk)
  have hRec (v k : ℝ) (hv : M ≤ v) (hvk : v < k) :
      (k - v) * N k ^ (((d : ℝ) - 2) / (2 * d)) ≤
        Γ * N v ^ (((d : ℝ) - 1) / (2 * d)) := by
    let S : Set (Vec d) := {x | k < f x}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hf
    have hwLp : MemLp (w v hv).toFun (sobolevTwoStar d) ν := by
      exact ((eLpNorm_mono_measure _ hν).trans
        (eLpNormOn_sobolevTwoStar_le_euclideanFieldELpNormOn hd (w v hv))).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top
          (w v hv).toH1Function.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_lt_top)
    have hlo : ∀ᵐ x ∂ν.restrict S, k - v ≤ (w v hv).toFun x := by
      filter_upwards [ae_mono (Measure.restrict_le_self.trans hν) huf, ae_restrict_mem hS]
        with x hx hxs
      change k - v ≤ max (u x - v) 0
      exact (sub_le_sub_right (hx.symm ▸ (show k < f x from hxs)).le _).trans (le_max_left _ _)
    have hl := const_mul_measure_rpow_le_toReal_eLpNorm (critical_ne_zero hd) ENNReal.coe_ne_top
      hwLp (sub_nonneg.mpr hvk.le) hlo
    rw [critical_inv hd] at hl
    have hgrad := toReal_grad_norm_le_of_coercive (Measure.restrict_mono_set _ hEU) hlam
      ((w v hv).toH1Function.gradMemL2.memLp_vecEuclideanNorm.mono_measure
        (Measure.restrict_mono_set _ hEU)) (hW v) hellE
    refine hl.trans ((hSob (w v hv)).trans ?_)
    calc
      _ ≤ L * (eLpNorm (fun x => vecEuclideanNorm ((w v hv).grad x)) 2
          (volume.restrict E)).toReal :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg
      _ ≤ L * ((Real.sqrt lam)⁻¹ * (eLpNorm (W v) 2 μ).toReal) :=
        mul_le_mul_of_nonneg_left hgrad (le_max_right _ _)
      _ ≤ L * ((Real.sqrt lam)⁻¹ * (D * N v ^ (((d : ℝ) - 1) / (2 * d)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (henergy v hv)
          (inv_nonneg.mpr (Real.sqrt_nonneg _))) (le_max_right _ _)
      _ = _ := by dsimp only [Γ]; ring
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 0 < ((d : ℝ) - 1) / (2 * d) := div_pos (by linarith only [hd']) (by positivity)
  have hupper : ∀ᵐ x ∂μ, u x ≤ M +
      (2 : ℝ) ^ ((d : ℝ) - 1) * Γ * V ^ (1 / (2 * (d : ℝ))) := by
    apply ae_le_of_forall_gt
    intro k hk
    have hMk : M ≤ k := le_of_lt (lt_of_le_of_lt
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hΓ)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))) hk)
    have hzero := levelSet_eq_zero_above_cutoff hd hN hmono hNV hΓ hk
      (fun v w hv hvw _ => hRec v w hv hvw)
    have hWzero := henergy k hMk
    rw [hzero, Real.zero_rpow hr.ne', mul_zero] at hWzero
    filter_upwards [ae_eq_zero_of_weighted_norm_zero hd (w k hMk) hc hell (hW k)
      (le_antisymm hWzero ENNReal.toReal_nonneg)] with x hx
    have hx' : max (u x - k) 0 = 0 := hx
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx')
  have hC : (2 : ℝ) ^ ((d : ℝ) - 1) * Γ * V ^ (1 / (2 * (d : ℝ))) =
      (2 : ℝ) ^ ((d : ℝ) - 1) * Λ * (Real.sqrt lam)⁻¹ * V ^ (1 / (2 * (d : ℝ))) * D := by
    by_cases hZ0 : volume Z = 0
    · have hV : V = 0 := by simp only [V, hZ0, ENNReal.toReal_zero]
      rw [hV, Real.zero_rpow (by positivity : (1 / (2 * (d : ℝ))) ≠ 0)]
      simp only [mul_zero, zero_mul]
    · let H : Fin 0 → Set (Vec d) := Fin.elim0
      have hExt : exterior U H = U := by simp [exterior, H]
      obtain ⟨w₀, -, hw₀⟩ := exists_admissible_pos_norm hU hUB
        (H := H) (fun j => j.elim0) (fun j => j.elim0) hZ
        (hExt.symm ▸ hZU) (pos_iff_ne_zero.mpr hZ0) hd
      have hp := hw₀.trans_le (hSob w₀)
      have hΛ := (pos_of_mul_pos_left hp ENNReal.toReal_nonneg).le
      dsimp only [Γ, L]
      rw [max_eq_left hΛ]
      ring
  rw [hC] at hupper
  exact hupper

end IsotropicDrift.Foundations.Truncation
