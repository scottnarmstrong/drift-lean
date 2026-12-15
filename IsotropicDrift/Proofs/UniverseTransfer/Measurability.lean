/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import IsotropicDrift.Frozen.Defs.RestrictField
public import IsotropicDrift.Frozen.Defs.BoundedBorel
public import IsotropicDrift.Frozen.Defs.AvgLpNorm

/-!
# Measurability of the realization maps of a random environment

For jointly measurable fields the local integrals `ω ↦ ∫_E A ω` are measurable, hence so is the
map `ω ↦ restrictField U (A ω) (B · ω)` into the product σ-algebra on
`BoundedBorel U → ℝ^{d×d} × (ℕ → ℝ^d)`. This is what lets laws be pushed forward along a
measurable `π : Ω → Ω₁`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.UniverseTransfer

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A parametrized Bochner integral of a jointly measurable function is measurable. -/
theorem measurable_integral_param {F : Ω × PDE.Vec d → ℝ} (hF : Measurable F) (S : Set (PDE.Vec d)) :
    Measurable fun ω => ∫ x in S, F (ω, x) :=
  (hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict S)).measurable

/-- The realization map `ω ↦ restrictField U (A ω) (B · ω)` of jointly measurable fields is
measurable. -/
theorem measurable_restrictField {A : Ω → PDE.Vec d → PDE.Mat d}
    {B : ℕ → Ω → PDE.Vec d → PDE.Vec d} (hA : Measurable (Function.uncurry A))
    (hB : ∀ m, Measurable (Function.uncurry (B m))) (U : Set (PDE.Vec d)) :
    Measurable fun ω => restrictField U (A ω) (fun m => B m ω) := by
  refine measurable_pi_iff.2 fun E => Measurable.prodMk ?_ ?_
  · refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
    exact measurable_integral_param
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)) E.1
  · refine measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun i => ?_
    exact measurable_integral_param ((measurable_pi_apply i).comp (hB m)) E.1


/-- A parametrized lower integral of a jointly measurable function is measurable. -/
theorem measurable_lintegral_param {F : Ω × PDE.Vec d → ℝ≥0∞} (hF : Measurable F)
    (S : Set (PDE.Vec d)) : Measurable fun ω => ∫⁻ x in S, F (ω, x) :=
  hF.lintegral_prod_right' (ν := volume.restrict S)

/-- The volume-normalized `L^p` norm of a jointly measurable real field is measurable in the
parameter, for `0 < p < ∞`. -/
theorem measurable_avgLpNorm_param {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) (U : Set (PDE.Vec d))
    {F : Ω × PDE.Vec d → ℝ} (hF : Measurable F) :
    Measurable fun ω => avgLpNorm p U (fun x => F (ω, x)) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have h1 : Measurable fun ω => ∫⁻ x in U, ‖F (ω, x)‖ₑ ^ p.toReal :=
    measurable_lintegral_param (F := fun q => ‖F q‖ₑ ^ p.toReal)
      ((hF.enorm).pow_const _) U
  have h2 : ∀ ω, avgLpNorm p U (fun x => F (ω, x)) =
      ((volume U)⁻¹ * ∫⁻ x in U, ‖F (ω, x)‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
    intro ω
    unfold avgLpNorm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt, lintegral_smul_measure, smul_eq_mul]
    exact (hF.comp measurable_prodMk_left).aestronglyMeasurable
  simp_rw [h2]
  exact (h1.const_mul _).pow_const _

end IsotropicDrift.UniverseTransfer

end
