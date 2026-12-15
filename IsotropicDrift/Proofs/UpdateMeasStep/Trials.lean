/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Foundations.MeasFields.DirichletDomains
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Proofs.UpdateSolve.TrialSolve
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The trials `φ_z`, `∇φ_z` of a substep are measurable random fields (Section 11)

On the fixed ball `B_{6S}(z)` the trial `φ*_z` of substep `ν` solves a zero-data Dirichlet problem
with coefficient `(a_n^Z)ᵗ` and flux `f_ν`.  Whatever solutions are chosen at each realization (they
are unique a.e.), `Foundations.MeasFields.hasMeasVersion_dirichlet` gives measurable versions as
soon as `a_n^Z` and `f_ν` are measurable random fields and the coefficient is bounded and coercive
(constants depending on the realization).

* `exists_trialCoeff_isBoundedCoercive`: the coercivity input, from (H3) at each realization;
* `hasMeasVersion_trial_fields`: `φ*_z` and `∇φ*_z` have measurable versions on `B_{6S}(z)`.
-/

public section

open MeasureTheory Set Filter IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Foundations.RoughDrift
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : ConstructionParams d) (kit : Kit d)
  (n : ℕ) {rl : Ω → Realization d} {st : Ω → State d} {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ}
  {dt : Ω → UpdateData d}

/-- The ball `B_{6S}(z)` of the substep is open and bounded. -/
theorem isOpen_trialBall (ν : ℕ) (z : Fin d → ℤ) :
    IsOpen (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) := by
  have := substepScale_pos p n (ν + 1)
  exact IsotropicDrift.Foundations.HarnackCore.isOpen_eBall _ (by positivity)

/-- **The trial coefficient is bounded and coercive on the ball of the substep**, at each
realization, from the standing facts (H3) on the state. -/
theorem exists_trialCoeff_isBoundedCoercive (hω : ∀ ω, InRealizationSpace p.Lam (rl ω))
    (hΛ : 1 ≤ p.Lam) (hσ : ∀ ω, 0 < sg ω)
    (hPm : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Pm q.1})
    (hrep : ∀ ω, (st ω).fields.IsRepresentative) (hρ : ∀ ω x, 0 < (st ω).fields.rho x)
    (hskew : ∀ ω x, ((st ω).fields.h x).transpose = -(st ω).fields.h x)
    (ν : ℕ) (z : Fin d → ℤ) (ω : Ω) :
    ∃ κ M : ℝ, 0 < κ ∧ IsBoundedCoercive
      (fun x => (trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x).transpose)
      (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) κ M :=
  trialCoeff_isBoundedCoercive (hω ω) hΛ (hσ ω) (HasMeasVersion.measurableSet_section hPm ω)
    (hrep ω).1 (hrep ω).2.1 (hρ ω) (hskew ω) (isOpen_trialBall p n ν z) (isBounded_eBall _ _)

/-- **The trials of a substep have measurable versions.** -/
theorem hasMeasVersion_trial_fields (hd : 0 < d) {ν : ℕ} (hν : ν < nSub d) (z : Fin d → ℤ)
    (hdat : ∀ ω, IsUpdateData p kit (dt ω) n (sg ω) (Pm ω) (st ω) (rl ω))
    (hA : MeasMatField (fun ω x => trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x))
    (hf : MeasVecField (fun ω x => (dt ω).f ν x))
    (hcoer : ∀ ω, ∃ κ M : ℝ, 0 < κ ∧ IsBoundedCoercive
      (fun x => (trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x).transpose)
      (eBall (latticePoint z) (6 * substepScale p n (ν + 1))) κ M) :
    HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
        (fun ω => (dt ω).phi ν z) ∧
      HasMeasVersion (volume.restrict (eBall (latticePoint z) (6 * substepScale p n (ν + 1))))
        (fun ω => (dt ω).dphi ν z) := by
  set B := eBall (latticePoint z) (6 * substepScale p n (ν + 1)) with hB
  choose κ M hκ hAc using hcoer
  have hBb : Bornology.IsBounded B := isBounded_eBall _ _
  have hfin : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBb.measure_lt_top⟩
  have hfin' : IsFiniteMeasure (volume.restrict (closure B)) :=
    ⟨by simpa using hBb.isCompact_closure.measure_lt_top⟩
  have h2d : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    have : 2 ≤ 2 * d := by omega
    exact_mod_cast this
  have hf2 : ∀ ω, VecMemLp 2 B ((dt ω).f ν) := fun ω i => by
    have h := ((hdat ω).2.1 ν hν.le (closure B) hBb.isCompact_closure) i
    exact (h.mono_exponent h2d).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  refine hasMeasVersion_dirichlet hd (isOpen_trialBall p n ν z) hBb (A := fun ω x =>
    (trialCoeff (sg ω) (Pm ω) (st ω) (rl ω) x).transpose) (F := fun ω => (dt ω).f ν)
    (Dg := fun _ _ => 0) (Du := fun ω => (dt ω).dphi ν z) (s := fun _ _ => 0)
    (g := fun _ _ => 0) (u := fun ω => (dt ω).phi ν z) ?_ ?_ ?_ ?_ ?_ hκ hAc hf2 ?_ ?_
  · exact (hA.transpose.hasMeasVersion).restrict B
  · exact hf.hasMeasVersion.restrict B
  · exact HasMeasVersion.of_measurable measurable_const
  · exact HasMeasVersion.of_measurable measurable_const
  · exact HasMeasVersion.of_measurable measurable_const
  · intro ω
    exact MemLp.zero'
  · intro ω
    exact (((hdat ω).2.2.2.2.1 ν hν).1 z).1

end IsotropicDrift.Proofs.UpdateMeasStep

end
