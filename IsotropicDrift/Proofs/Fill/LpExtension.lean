/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.EuclideanGradient
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Extension from the square-integrable domain

On a finite-volume set, the (L^2) classes have dense range in the
lower-exponent space. An estimate measured in the lower norm therefore
gives a continuous extension of the square-integrable operator.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)} {p q : ℝ≥0∞}
variable [IsFiniteMeasure (volumeOn U)]

/-- The representative-preserving inclusion of Hilbert-valued classes on
a finite-volume set. -/
noncomputable def fillLpInclusion (hqp : q ≤ p) :
    HilbertVectorLp U p →ₗ[ℝ] HilbertVectorLp U q where
  toFun u := ((Lp.memLp u).mono_exponent hqp).toLp u
  map_add' u v := by
    apply Lp.ext
    have hu := ((Lp.memLp u).mono_exponent hqp).coeFn_toLp
    have hv := ((Lp.memLp v).mono_exponent hqp).coeFn_toLp
    have huv := ((Lp.memLp (u + v)).mono_exponent hqp).coeFn_toLp
    filter_upwards [hu, hv, huv, Lp.coeFn_add u v,
      Lp.coeFn_add (((Lp.memLp u).mono_exponent hqp).toLp u)
        (((Lp.memLp v).mono_exponent hqp).toLp v)] with x hu hv huv h₁ h₂
    change (((Lp.memLp (u + v)).mono_exponent hqp).toLp (u + v)) x =
      ((((Lp.memLp u).mono_exponent hqp).toLp u) + (((Lp.memLp v).mono_exponent hqp).toLp v)) x
    rw [huv, h₁, h₂, Pi.add_apply, Pi.add_apply, hu, hv]
  map_smul' c u := by
    apply Lp.ext
    have hu := ((Lp.memLp u).mono_exponent hqp).coeFn_toLp
    have hcu := ((Lp.memLp (c • u)).mono_exponent hqp).coeFn_toLp
    filter_upwards [hu, hcu, Lp.coeFn_smul c u,
      Lp.coeFn_smul c (((Lp.memLp u).mono_exponent hqp).toLp u)] with x hu hcu h₁ h₂
    change (((Lp.memLp (c • u)).mono_exponent hqp).toLp (c • u)) x =
      (c • (((Lp.memLp u).mono_exponent hqp).toLp u)) x
    rw [hcu, h₁, h₂, Pi.smul_apply, Pi.smul_apply, hu]

/-- The inclusion keeps almost-everywhere representative values. -/
theorem fillLpInclusion_coeFn (hqp : q ≤ p) (u : HilbertVectorLp U p) :
    ⇑(fillLpInclusion hqp u) =ᵐ[volumeOn U] ⇑u :=
  ((Lp.memLp u).mono_exponent hqp).coeFn_toLp

/-- Bounded simple fields belong to the range of the inclusion, so the
range is dense in each finite exponent at least one. -/
theorem fillLpInclusion_denseRange [Fact (1 ≤ q)] (hq : q ≠ ⊤) (hqp : q ≤ p) :
    DenseRange (fillLpInclusion (U := U) hqp) := by
  refine (Lp.simpleFunc.denseRange (E := HilbertVec d) (μ := volumeOn U) hq).mono ?_
  rintro _ ⟨s, rfl⟩
  let f := Lp.simpleFunc.toSimpleFunc s
  have hf := f.memLp_of_isFiniteMeasure p (volumeOn U)
  refine ⟨hf.toLp f, ?_⟩
  apply Lp.ext
  exact ((fillLpInclusion_coeFn hqp (hf.toLp f)).trans hf.coeFn_toLp).trans
    (Lp.simpleFunc.toSimpleFunc_eq_toFun s)

/-- Extend a square-integrable operator with a bound measured solely in
the lower (L^q) norm. -/
theorem exists_fillLpExtension [Fact (1 ≤ q)] (hq : q ≠ ⊤) (hq2 : q ≤ 2)
    (T : HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2)
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ Y,
      ‖fillLpInclusion hq2 (T Y)‖ ≤ C * ‖fillLpInclusion hq2 Y‖) :
    ∃ B : HilbertVectorLp U q →L[ℝ] HilbertVectorLp U q, ‖B‖ ≤ C ∧
      ∀ Y, B (fillLpInclusion hq2 Y) = fillLpInclusion hq2 (T Y) := by
  let e := fillLpInclusion (U := U) hq2
  let L := e.comp T.toLinearMap
  have hDense := fillLpInclusion_denseRange (U := U) hq hq2
  refine ⟨L.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hDense hC hBound, ?_⟩
  intro Y
  exact LinearMap.extendOfNorm_eq hDense ⟨C, hBound⟩ Y

end IsotropicDrift.Construction

end
