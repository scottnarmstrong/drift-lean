/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Energy
public import PDEFoundation.Sobolev.H1.Affine
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Translation and dilation of the Neumann projection

Section 4 of an earlier version, uses the same gradient
projection on every translate and scale of a template. Both sides of
the flux estimate pick up the same unnormalized Lᵖ factor.
-/

@[expose] public section

open MeasureTheory PDE Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {U : Set (Vec d)}

private theorem cast_h1_grad {A B : Set (Vec d)} (h : A = B) (v : H1Function A) :
    (h ▸ v : H1Function B).grad = v.grad := by
  cases h
  rfl

/-- The Euclidean affine scaling sends template volume to physical
volume times the inverse dilation determinant. -/
theorem map_affine_volumeOn (z : Vec d) {R : ℝ} (hR : 0 < R) :
    Measure.map (fun x => R • x + z) (volumeOn U) =
      ENNReal.ofReal ((R ^ d)⁻¹) • volumeOn (translateSet z (R • U)) := by
  have h₁ : Measurable (fun x : Vec d => x + z) := continuous_id.add continuous_const |>.measurable
  have h₂ : Measurable (fun x : Vec d => R • x) := continuous_const_smul R |>.measurable
  rw [show (fun x : Vec d => R • x + z) =
    (fun x : Vec d => x + z) ∘ (fun x : Vec d => R • x) from rfl,
    ← Measure.map_map h₁ h₂, map_smul_volumeOn_of_pos hR, Measure.map_smul,
    (measurePreserving_addRight_restrict_translateSet z (R • U)).map_eq]
  exact h₁.aemeasurable

private theorem measurableEmbedding_affine (z : Vec d) {R : ℝ} (hR : 0 < R) :
    MeasurableEmbedding (fun x : Vec d => R • x + z) :=
  ((Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addRight z)).measurableEmbedding

/-- Pullback by translation and positive dilation preserves Lᵖ membership
in both directions. -/
theorem memLp_comp_affine_iff {E : Type*} [NormedAddCommGroup E] (z : Vec d)
    {R : ℝ} (hR : 0 < R) {p : ℝ≥0∞} (f : Vec d → E) :
    MemLp (fun x => f (R • x + z)) p (volumeOn U) ↔
      MemLp f p (volumeOn (translateSet z (R • U))) := by
  have h := (measurableEmbedding_affine z hR).memLp_map_measure_iff
    (g := f) (μ := volumeOn U) (p := p)
  rw [map_affine_volumeOn z hR] at h
  have hc : 0 < ENNReal.ofReal ((R ^ d)⁻¹) := ENNReal.ofReal_pos.mpr (by positivity)
  constructor
  · intro hf
    have hm := h.mpr hf
    have hm' := hm.smul_measure (ENNReal.inv_ne_top.mpr hc.ne')
    rwa [smul_smul, ENNReal.inv_mul_cancel hc.ne' ENNReal.ofReal_ne_top, one_smul] at hm'
  · intro hf
    exact h.mp (hf.smul_measure ENNReal.ofReal_ne_top)

/-- Pullback by translation and positive dilation multiplies every
unnormalized Lᵖ norm by the same inverse Jacobian to the power 1/p. -/
theorem eLpNorm_comp_affine_eq {E : Type*} [NormedAddCommGroup E] (z : Vec d)
    {R : ℝ} (hR : 0 < R) (p : ℝ≥0∞) (f : Vec d → E) :
    eLpNorm (fun x => f (R • x + z)) p (volumeOn U) =
      ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / p.toReal) *
        eLpNorm f p (volumeOn (translateSet z (R • U))) := by
  have he := (measurableEmbedding_affine z hR).eLpNorm_map_measure (g := f)
    (μ := volumeOn U) (p := p)
  rw [map_affine_volumeOn z hR] at he
  have hc : ENNReal.ofReal ((R ^ d)⁻¹) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [eLpNorm_smul_measure_of_ne_zero hc] at he
  change eLpNorm (f ∘ fun x : Vec d => R • x + z) p (volumeOn U) = _
  simpa only [one_div, ENNReal.toReal_inv, smul_eq_mul, Function.comp_apply] using he.symm

/-- Neumann solutions pull back to the template. Divide the potential
by the dilation factor to preserve the composed gradient. The pulled
scalar datum acquires a factor of the radius. -/
theorem IsWeakSolution.pullback_affine_with_value
    (z : Vec d) {R : ℝ} (hR : 0 < R) {u : H1Function (translateSet z (R • U))}
    {f : Vec d → ℝ} {F : Vec d → Vec d} (hu : IsWeakSolution u f F) :
    ∃ v : H1Function U,
      v.toFun = (fun x => R⁻¹ * u.toFun (R • x + z)) ∧
      v.grad = (fun x => u.grad (R • x + z)) ∧
      IsWeakSolution v (fun x => R * f (R • x + z)) (fun x => F (R • x + z)) := by
  let A := translateSet z (R • U)
  have hT : translateSet (-z) A = R • U := by
    simp only [A, translateSet_translateSet, add_neg_cancel, translateSet_zero]
  let u' : H1Function (R • U) := hT ▸ u.translate (-z)
  have hD : R⁻¹ • (R • U) = U := by
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  let v : H1Function U := hD ▸ u'.dilate (inv_pos.mpr hR)
  have cast_h1_toFun {S W : Set (Vec d)} (h : S = W) (v : H1Function S) :
      (h ▸ v : H1Function W).toFun = v.toFun := by cases h; rfl
  have hVal : v.toFun = (fun x => R⁻¹ * u.toFun (R • x + z)) := by
    change (hD ▸ u'.dilate (inv_pos.mpr hR) : H1Function U).toFun = _
    rw [cast_h1_toFun]
    funext x
    rw [H1Function.dilate_toFun, inv_inv]
    have he := cast_h1_toFun hT (u.translate (-z))
    change u'.toFun = (u.translate (-z)).toFun at he
    rw [he, H1Function.translate_toFun, sub_neg_eq_add]
  have hG : v.grad = (fun x => u.grad (R • x + z)) := by
    change (hD ▸ u'.dilate (inv_pos.mpr hR) : H1Function U).grad = _
    rw [cast_h1_grad]
    funext x
    rw [H1Function.dilate_grad, inv_inv]
    have he := cast_h1_grad hT (u.translate (-z))
    change u'.grad = (u.translate (-z)).grad at he
    rw [he, H1Function.translate_grad, sub_neg_eq_add]
  have hF : GradMemLpOn U 2 (fun x => F (R • x + z)) :=
    fun i => (memLp_comp_affine_iff z hR (fun y => F y i)).mpr (hu.2.1 i)
  have hf : MemLp (fun x => R * f (R • x + z)) 2 (volumeOn U) :=
    ((memLp_comp_affine_iff z hR f).mpr hu.1).const_mul R
  refine ⟨v, hVal, hG, ⟨hf, hF, ?_⟩⟩
  intro w
  let test : H1Function A := (w.dilate hR).translate z
  have hTest (x : Vec d) : test.grad (R • x + z) = w.grad x := by
    change ((w.dilate hR).translate z).grad (R • x + z) = _
    rw [H1Function.translate_grad, add_sub_cancel_right, H1Function.dilate_grad,
      smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hPair (G : Vec d → Vec d) :
      (∫ x in U, vecDot (G (R • x + z)) (w.grad x)) =
        (R ^ d)⁻¹ * ∫ x in A, vecDot (G x) (test.grad x) := by
    calc
      _ = ∫ x in U, vecDot (G (R • x + z)) (test.grad (R • x + z)) := by
        simp only [hTest]
      _ = _ := by
        rw [setIntegral_comp_smul_of_pos hR U (fun y => vecDot (G (y + z)) (test.grad (y + z))),
          setIntegral_comp_addRight_translateSet z (R • U) (fun x => vecDot (G x) (test.grad x))]
        rfl
  have hTestVal (x : Vec d) : test.toFun (R • x + z) = R * w.toFun x := by
    change ((w.dilate hR).translate z).toFun (R • x + z) = _
    rw [H1Function.translate_toFun, add_sub_cancel_right, H1Function.dilate_toFun,
      smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hSource : (∫ x in U, (R * f (R • x + z)) * w.toFun x) =
      (R ^ d)⁻¹ * ∫ x in A, f x * test.toFun x := by
    calc
      _ = ∫ x in U, f (R • x + z) * test.toFun (R • x + z) := by
        simp only [hTestVal]
        congr 1
        funext x
        ring
      _ = _ := by
        rw [setIntegral_comp_smul_of_pos hR U (fun y => f (y + z) * test.toFun (y + z)),
          setIntegral_comp_addRight_translateSet z (R • U) (fun x => f x * test.toFun x)]
        rfl
  rw [hG, hPair u.grad, hPair F, hu.2.2 test, hSource, mul_add]

/-- Pullback of a Neumann solution as a gradient and scalar equation on
the template. -/
theorem IsWeakSolution.pullback_affine
    (z : Vec d) {R : ℝ} (hR : 0 < R) {u : H1Function (translateSet z (R • U))}
    {f : Vec d → ℝ} {F : Vec d → Vec d} (hu : IsWeakSolution u f F) :
    ∃ v : H1Function U, v.grad = (fun x => u.grad (R • x + z)) ∧
      IsWeakSolution v (fun x => R * f (R • x + z)) (fun x => F (R • x + z)) := by
  obtain ⟨v, _, hv, h⟩ := hu.pullback_affine_with_value z hR
  exact ⟨v, hv, h⟩

/-- Transport of the flux-only equation preserves the composed flux. -/
theorem IsWeakSolution.pullback_affine_flux
    (z : Vec d) {R : ℝ} (hR : 0 < R) {u : H1Function (translateSet z (R • U))}
    {F : Vec d → Vec d} (hu : IsWeakSolution u 0 F) :
    ∃ v : H1Function U, v.grad = (fun x => u.grad (R • x + z)) ∧
      IsWeakSolution v 0 (fun x => F (R • x + z)) := by
  have h := hu.pullback_affine z hR
  have hz : (fun x : Vec d => R * (0 : Vec d → ℝ) (R • x + z)) = 0 := by
    funext x
    simp only [Pi.zero_apply, mul_zero]
  rwa [hz] at h

end IsotropicDrift.Foundations.Neumann
