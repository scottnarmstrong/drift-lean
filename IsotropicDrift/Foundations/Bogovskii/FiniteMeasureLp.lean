/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SmoothLpGraph

/-!
# Lower-exponent embeddings for the patch construction

The inclusion retains the same almost-everywhere function and is
continuous in both the scalar and Sobolev-graph settings.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem lpSubmodule_mono {d : ℕ} {U : Set (Vec d)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasure (volumeOn U)] {p q : ℝ≥0∞} (hpq : p ≤ q) :
    Lp.LpSubmodule ℝ E q (volumeOn U) ≤ Lp.LpSubmodule ℝ E p (volumeOn U) :=
  Lp.antitone hpq

/-- On a finite-measure set, the inclusion into a lower exponent
is a continuous linear map. -/
noncomputable def lpInclusion {d : ℕ} {U : Set (Vec d)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasure (volumeOn U)] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hq : q ≠ ⊤) : Lp E q (volumeOn U) →L[ℝ] Lp E p (volumeOn U) := by
  let L : Lp E q (volumeOn U) →ₗ[ℝ] Lp E p (volumeOn U) := Submodule.inclusion (lpSubmodule_mono hpq)
  let a : ℝ := 1 / p.toReal - 1 / q.toReal
  let C := volumeOn U univ ^ a
  have hpR : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top hq hpq) (Fact.out : 1 ≤ p)
  have hpqR := ENNReal.toReal_mono hq hpq
  have ha : 0 ≤ a := sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hpqR)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha (measure_ne_top _ _)
  refine L.mkContinuous C.toReal fun f => ?_
  have heq : (⇑(L f) : Vec d → E) = f := rfl
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable f)
  rw [Lp.norm_def, Lp.norm_def, heq, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hC) h

/-- Inclusion keeps the same underlying representative. -/
theorem coeFn_lpInclusion {d : ℕ} {U : Set (Vec d)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasure (volumeOn U)] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hq : q ≠ ⊤) (f : Lp E q (volumeOn U)) :
    (⇑(lpInclusion hpq hq f) : Vec d → E) = f := by rw [lpInclusion]; rfl

/-- Scalar specialization of the finite-measure inclusion. -/
noncomputable abbrev scalarLpInclusion {d : ℕ} {U : Set (Vec d)}
    [IsFiniteMeasure (volumeOn U)] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hq : q ≠ ⊤) : ScalarLp U q →L[ℝ] ScalarLp U p :=
  lpInclusion hpq hq

/-- The scalar inclusion keeps the same underlying representative. -/
theorem coeFn_scalarLpInclusion {d : ℕ} {U : Set (Vec d)}
    [IsFiniteMeasure (volumeOn U)] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (hq : q ≠ ⊤) (f : ScalarLp U q) :
    (⇑(scalarLpInclusion hpq hq f) : Vec d → ℝ) = f := coeFn_lpInclusion hpq hq f

/-- The value coordinate of a zero-boundary graph element. -/
noncomputable def w10pValueCLM {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : W10pGraph (p := p) hU →L[ℝ] ScalarLp U p :=
  (ContinuousLinearMap.fst ℝ (ScalarLp U p) (HilbertVectorLp U p)).comp
    ((weakGradientGraph U p).subtypeL.comp (w10pGraphClosedSubmodule (p := p) hU).subtypeL)

/-- The value readout is the first coordinate of the gradient graph. -/
theorem w10pValueCLM_apply {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (u : W10pGraph (p := p) hU) :
    w10pValueCLM hU p u = u.1.1.1 := by rw [w10pValueCLM]; rfl

end IsotropicDrift.Foundations.Bogovskii
