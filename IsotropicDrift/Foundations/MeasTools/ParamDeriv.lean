/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Jointly measurable derivatives with a measurable parameter

For `ξ : α → E → F` jointly measurable, with `α` an arbitrary measurable space, the limit of the
difference quotients is a jointly measurable function which agrees with the derivative wherever the
latter exists (Section 8, "`ξ_β` and its a.e. gradient (a limit of difference
quotients) are Borel in the point and the labels"). No continuity in the parameter is assumed.
-/

public section

open MeasureTheory Filter Topology

namespace IsotropicDrift.Foundations

variable {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

/-- There is a jointly measurable function which equals the directional derivative
`fderiv ℝ (ξ a) x v` at every point `(a, x)` where `ξ a` is differentiable. -/
theorem exists_measurable_eq_fderiv_apply (ξ : α → E → F)
    (hξ : Measurable fun p : α × E => ξ p.1 p.2) (v : E) :
    ∃ g : α × E → F, Measurable g ∧
      ∀ a x, DifferentiableAt ℝ (ξ a) x → g (a, x) = fderiv ℝ (ξ a) x v := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let q : ℕ → α × E → F := fun n p => (t n)⁻¹ • (ξ p.1 (p.2 + t n • v) - ξ p.1 p.2)
  have hq : ∀ n, StronglyMeasurable (q n) := fun n => by
    have h1 : Measurable fun p : α × E => ξ p.1 (p.2 + t n • v) :=
      hξ.comp (measurable_fst.prodMk (measurable_snd.add_const _))
    exact ((h1.sub hξ).const_smul (t n)⁻¹).stronglyMeasurable
  refine ⟨fun p => limUnder atTop fun n => q n p, (StronglyMeasurable.limUnder hq).measurable,
    fun a x hd => ?_⟩
  have ht : Tendsto t atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by
      have : (0 : ℝ) < t n := by positivity
      exact this.ne'
  have hline := (hd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  exact (hline.comp ht).limUnder_eq

end IsotropicDrift.Foundations
