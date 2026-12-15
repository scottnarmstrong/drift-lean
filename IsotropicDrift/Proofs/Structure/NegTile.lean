/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Foundations.PoincareForms.Wirtinger
public import IsotropicDrift.Foundations.PoincareForms.Domains
public import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# One tile in the negative-norm estimate (Section 15)

On a cube `Q` of side `L`, for a function `g` bounded by `B` with `|∫_Q g| ≤ ε |Q|`:
`|∫_Q g φ| ≤ ε ∫_Q |φ| + B 2^d √d L ∫_Q |∇φ|`, for `φ ∈ W^{1,1}(Q)`. The proof subtracts the
average of `φ` and uses the Poincaré–Wirtinger inequality on the cube.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction.StructureInternal

variable {d : ℕ}

private theorem toReal_eLpNorm_one {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) : (eLpNorm f 1 μ).toReal = ∫ x, ‖f x‖ ∂μ := by
  rw [eLpNorm_one_eq_lintegral_enorm hf]
  exact (integral_norm_eq_lintegral_enorm hf).symm

/-- The `L¹` Poincaré–Wirtinger inequality on a cube, for integrals. -/
theorem integral_abs_sub_average_le (c : PDE.Vec d) {L : ℝ} (hL : 0 < L)
    (φ : PDE.W1pFunction (cube c L) 1) :
    ∫ x in cube c L, |φ.toFun x - PDE.integralAverage (cube c L) φ.toFun| ≤
      (2 ^ d * (Real.sqrt d * L)) * ∫ x in cube c L, PDE.vecEuclideanNorm (φ.grad x) := by
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  let φ' : PDE.W1pFunction (cube c L) (ENNReal.ofReal 1) :=
    ⟨φ.toFun, φ.grad, by rw [ENNReal.ofReal_one]; exact φ.memLp,
      by rw [ENNReal.ofReal_one]; exact φ.gradMemLp, φ.hasWeakGradient⟩
  have hPW := Foundations.PoincareForms.poincareWirtinger_cube (p := 1) le_rfl c hL φ'
  have : IsFiniteMeasure (volume.restrict (cube c L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Foundations.PoincareForms.volume_cube_lt_top c hL⟩
  have hint : Integrable φ.toFun (volume.restrict (cube c L)) := by
    have := φ.memLp
    exact (memLp_one_iff_integrable.mp this)
  have hgrad : Integrable (fun x => PDE.vecEuclideanNorm (φ.grad x))
      (volume.restrict (cube c L)) :=
    memLp_one_iff_integrable.mp φ.gradMemLp.memLp_vecEuclideanNorm
  have hfin : eLpNorm (fun x => PDE.vecEuclideanNorm (φ.grad x)) 1
      (volume.restrict (cube c L)) < ⊤ := (memLp_one_iff_integrable.mpr hgrad).eLpNorm_lt_top
  have hsub : AEStronglyMeasurable
      (fun x => φ.toFun x - PDE.integralAverage (cube c L) φ.toFun)
      (volume.restrict (cube c L)) := (hint.sub (integrable_const _)).aestronglyMeasurable
  change eLpNorm (fun y => φ.toFun y - PDE.integralAverage (cube c L) φ.toFun)
      (ENNReal.ofReal 1) (volume.restrict (cube c L)) ≤ _ * eLpNorm
      (fun y => PDE.vecEuclideanNorm (φ.grad y)) (ENNReal.ofReal 1) (volume.restrict (cube c L))
    at hPW
  rw [ENNReal.ofReal_one] at hPW
  have hmono := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hPW
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    toReal_eLpNorm_one hsub, toReal_eLpNorm_one hgrad.aestronglyMeasurable] at hmono
  simpa only [Real.norm_eq_abs, abs_of_nonneg (PDE.vecEuclideanNorm_nonneg _)] using hmono

/-- One tile: `|∫_Q g φ| ≤ ε ∫_Q |φ| + B (2^d √d L) ∫_Q |∇φ|`. -/
theorem tile_bound (c : PDE.Vec d) {L : ℝ} (hL : 0 < L) (φ : PDE.W1pFunction (cube c L) 1)
    {g : PDE.Vec d → ℝ} {B ε : ℝ} (hgm : AEStronglyMeasurable g (volume.restrict (cube c L)))
    (hB : ∀ x ∈ cube c L, |g x| ≤ B) (hε0 : 0 ≤ ε)
    (hε : |∫ x in cube c L, g x| ≤ ε * volume.real (cube c L)) :
    |∫ x in cube c L, g x * φ.toFun x| ≤ ε * (∫ x in cube c L, |φ.toFun x|) +
      B * (2 ^ d * (Real.sqrt d * L)) * ∫ x in cube c L, PDE.vecEuclideanNorm (φ.grad x) := by
  have hQm : MeasurableSet (cube c L) := (Foundations.PoincareForms.isOpen_cube c L).measurableSet
  have : IsFiniteMeasure (volume.restrict (cube c L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Foundations.PoincareForms.volume_cube_lt_top c hL⟩
  have hint : Integrable φ.toFun (volume.restrict (cube c L)) :=
    memLp_one_iff_integrable.mp φ.memLp
  have hV : 0 < volume.real (cube c L) :=
    ENNReal.toReal_pos (Foundations.PoincareForms.volume_cube_pos c hL).ne'
      (Foundations.PoincareForms.volume_cube_lt_top c hL).ne
  set a : ℝ := PDE.integralAverage (cube c L) φ.toFun with ha
  have hB0 : 0 ≤ B := by
    have h0 := hB c (Foundations.PoincareForms.center_mem_cube c hL)
    exact (abs_nonneg _).trans h0
  have hbd : ∀ᵐ x ∂volume.restrict (cube c L), ‖g x‖ ≤ B :=
    (ae_restrict_iff' hQm).2 (Filter.Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs]; exact hB x hx)
  have hgint : Integrable g (volume.restrict (cube c L)) :=
    Integrable.mono' (integrable_const B) hgm hbd
  have hgφ : Integrable (fun x => g x * φ.toFun x) (volume.restrict (cube c L)) :=
    (hint.norm.const_mul B).mono' (hgm.mul hint.aestronglyMeasurable)
      (hbd.mono fun x hx => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hsub : Integrable (fun x => φ.toFun x - a) (volume.restrict (cube c L)) :=
    hint.sub (integrable_const a)
  have hgs : Integrable (fun x => g x * (φ.toFun x - a)) (volume.restrict (cube c L)) :=
    (hsub.norm.const_mul B).mono' (hgm.mul hsub.aestronglyMeasurable)
      (hbd.mono fun x hx => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hsplit : ∫ x in cube c L, g x * φ.toFun x =
      (∫ x in cube c L, g x * (φ.toFun x - a)) + a * ∫ x in cube c L, g x := by
    rw [← integral_const_mul, ← integral_add hgs (hgint.const_mul a)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hPW := integral_abs_sub_average_le c hL φ
  have hgradint : Integrable (fun x => PDE.vecEuclideanNorm (φ.grad x)) (volume.restrict (cube c L)) :=
    memLp_one_iff_integrable.mp φ.gradMemLp.memLp_vecEuclideanNorm
  have h1 : |∫ x in cube c L, g x * (φ.toFun x - a)| ≤
      B * ((2 ^ d * (Real.sqrt d * L)) * ∫ x in cube c L, PDE.vecEuclideanNorm (φ.grad x)) := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
      (hsub.norm.const_mul B) (hbd.mono fun x hx => ?_)) ?_
    · dsimp only
      rw [abs_mul, ← Real.norm_eq_abs (φ.toFun x - a)]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hx) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hPW) hB0
  have h2 : |a * ∫ x in cube c L, g x| ≤ ε * (∫ x in cube c L, |φ.toFun x|) := by
    have hav : |a| * volume.real (cube c L) = |∫ x in cube c L, φ.toFun x| := by
      have hae : a = (volume.real (cube c L))⁻¹ * ∫ x in cube c L, φ.toFun x := rfl
      rw [hae, abs_mul, abs_of_pos (inv_pos.mpr hV)]
      field_simp
    calc |a * ∫ x in cube c L, g x| = |a| * |∫ x in cube c L, g x| := abs_mul _ _
      _ ≤ |a| * (ε * volume.real (cube c L)) := mul_le_mul_of_nonneg_left hε (abs_nonneg _)
      _ = ε * |∫ x in cube c L, φ.toFun x| := by rw [← hav]; ring
      _ ≤ ε * (∫ x in cube c L, |φ.toFun x|) :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hε0
  rw [hsplit]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2 |>.trans_eq (by ring)

end IsotropicDrift.Construction.StructureInternal

end
