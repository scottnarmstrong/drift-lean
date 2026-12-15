/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Frozen.Defs.IsCovariantField
public import IsotropicDrift.Proofs.StructureIV.LimitField
import IsotropicDrift.Proofs.Structure.LocalMeasurable

/-!
# The invariant density: definition, covariance and joint measurability (Section 15)

`ivDensity run ρ̄ R = ρ̃(R)/ρ̄`, where `ρ̃(R)` is the locally uniform limit of the stage densities
`ρ_n(R)` on the convergence event and `1` off it. It is defined at every realization, commutes
with the integer translations (the event being invariant), and is jointly measurable in the sample
and the point.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction.StructureIV

variable {d : ℕ}

/-- The invariant density `ρ = ρ̃/ρ̄` of a run, at the realization `R`. -/
@[expose] noncomputable def ivDensity (run : Run d) (ρbar : ℝ) (R : Realization d) :
    PDE.Vec d → ℝ :=
  fun x => ivLim (fun n => (run.state n R).fields.rho) x / ρbar

/-- The invariant density commutes with the integer translations. -/
theorem ivDensity_shift {run : Run d} (hst : ∀ n, IsShiftCovariantState (run.state n))
    (ρbar : ℝ) (z : Fin d → ℤ) (R : Realization d) :
    ivDensity run ρbar (R.shift z) = shiftField z (ivDensity run ρbar R) := by
  have h : (fun n => (run.state n (R.shift z)).fields.rho) =
      fun n y => (run.state n R).fields.rho (y + latticePoint z) := by
    funext n
    exact (hst n z R).1
  funext x
  change ivLim (fun n => (run.state n (R.shift z)).fields.rho) x / ρbar =
    ivLim (fun n => (run.state n R).fields.rho) (x + latticePoint z) / ρbar
  rw [h, ivLim_translate (fun n => (run.state n R).fields.rho)]

/-- The invariant density is a covariant field. -/
theorem isCovariantField_ivDensity {Ω : Type*} {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {run : Run d}
    (hst : ∀ n, IsShiftCovariantState (run.state n)) (ρbar : ℝ) :
    IsCovariantField a bs (fun ω => ivDensity run ρbar (realize a bs ω)) :=
  ⟨fun a' bs' => ivDensity run ρbar ⟨a', bs'⟩, fun _ => rfl,
    fun z a' bs' => ivDensity_shift hst ρbar z ⟨a', bs'⟩⟩

/-- The invariant density is jointly measurable in the sample and the point. -/
theorem measurable_uncurry_ivDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {p : ConstructionParams d} {kit : Kit d} {run : Run d} (hd : 0 < d)
    (henv : IsRandomEnvironment a bs) (hrun : IsRun p kit P (realize a bs) run)
    (hI : ∀ n, InductionHypothesis p kit P (realize a bs) run n) (ρbar : ℝ) :
    Measurable (Function.uncurry fun ω => ivDensity run ρbar (realize a bs ω)) := by
  have h := measurable_uncurry_ivLim
    (f := fun n ω => (run.state n (realize a bs ω)).fields.rho)
    (fun n ω => (hrun.representative n _).1.1) fun n x =>
      (StructureInternal.measurable_uncurry_rho hd henv hrun (hI n)).comp
        (measurable_prodMk_right (y := x))
  exact h.div_const ρbar

end IsotropicDrift.Construction.StructureIV

end
