/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.MeasFields.Dirichlet
public import IsotropicDrift.Foundations.MeasFields.Vector
import IsotropicDrift.Foundations.MeasFields.DirichletDomains
import IsotropicDrift.Foundations.MeasFields.OpenFamily

/-!
# The Dirichlet solution `d_F` of `l.patch` is a measurable random field

For data `(c, F)` which are measurable random fields and a hole `D ω` with measurable root centre,
radius and carrier graph, the zero-trace solutions `d_F(ω)` of
`-∇·(c(ω)ᵗ∇d + 1_{D ω} F(ω)) = 0` in `B_{1.8 r}(x)` have, together with their gradients, jointly
measurable versions, cut off to the equation ball (Section 11).  The proof
applies `hasMeasVersion_dirichlet_randomDomain` on the random domain `B_{1.8 r(ω)}(x(ω))`; the
constants of coercivity may depend on `ω` arbitrarily.
-/

public section

open MeasureTheory Set IsotropicDrift.Foundations.MeasFields
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasPatch

open IsotropicDrift.Construction PDE IsotropicDrift.Foundations.RoughDrift

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `1_D F` is the indicator of `D` applied to `F`. -/
theorem vecIndicator_eq_indicator (C : Set (Vec d)) (F : Vec d → Vec d) :
    vecIndicator C F = C.indicator F := rfl

/-- The equation ball of the hole `D ω`. -/
abbrev eqBall (D : Ω → Hole d) (ω : Ω) : Set (Vec d) :=
  eBall (D ω).rootCenter (1.8 * (D ω).rootRadius)

/-- The equation balls form a measurable family of open sets. -/
theorem measOpenSet_eqBall {D : Ω → Hole d} (hc : Measurable fun ω => (D ω).rootCenter)
    (hR : Measurable fun ω => (D ω).rootRadius) : MeasOpenSet (eqBall D) :=
  measOpenSet_eBall hc (measurable_const.mul hR)

/-- **The Dirichlet solution `d_F` and its gradient have measurable versions.** -/
theorem hasMeasVersion_patch_dF {D : Ω → Hole d} (hd : 0 < d)
    (hc0 : Measurable fun ω => (D ω).rootCenter) (hR : Measurable fun ω => (D ω).rootRadius)
    (hcar : MeasurableSet {q : Ω × Vec d | q.2 ∈ (D q.1).carrier})
    {c : Ω → Vec d → Mat d} (hc : MeasMatField c) {F : Ω → Vec d → Vec d} (hF : MeasVecField F)
    (hcoef : ∀ ω, ∃ μ M : ℝ, 0 < μ ∧
      IsBoundedCoercive (fun x => (c ω x).transpose) (eqBall D ω) μ M)
    (hFL : ∀ ω, VecMemLp (2 * d : ℕ) (D ω).carrier (F ω))
    {dF : Ω → Vec d → ℝ} {DdF : Ω → Vec d → Vec d}
    (hsol : ∀ ω, IsDirichletSolution (eqBall D ω) (fun x => (c ω x).transpose)
      (vecIndicator (D ω).carrier (F ω)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (dF ω) (DdF ω)) :
    HasMeasVersion volume (fun ω => (eqBall D ω).indicator (dF ω)) ∧
      HasMeasVersion volume (fun ω => (eqBall D ω).indicator (DdF ω)) := by
  have hU := measOpenSet_eqBall hc0 hR
  have hgraph := hU.measurableSet_graph
  choose μ M hμ hbc using hcoef
  have hFind : MeasVecField (fun ω => (D ω).carrier.indicator (F ω)) := hF.indicator hcar
  have hzero : ∀ {E : Type} [Zero E] [MeasurableSpace E],
      HasMeasVersion volume (fun (ω : Ω) => (eqBall D ω).indicator (fun _ : Vec d => (0 : E))) :=
    fun {E} _ _ => HasMeasVersion.of_measurable (by
      have : (Function.uncurry fun (ω : Ω) => (eqBall D ω).indicator (fun _ : Vec d => (0 : E))) =
          fun _ => 0 := by
        funext q
        simp [Function.uncurry, Set.indicator_zero]
      rw [this]
      exact measurable_const)
  refine hasMeasVersion_dirichlet_randomDomain hd (U := eqBall D) hU
    (fun ω => isBounded_eBall _ _) (A := fun ω x => (c ω x).transpose)
    (F := fun ω => vecIndicator (D ω).carrier (F ω)) (Dg := fun _ _ => 0) (s := fun _ _ => 0)
    (g := fun _ _ => 0) ?_ ?_ hzero hzero hzero hμ hbc ?_ ?_ hsol
  · exact (hc.transpose.hasMeasVersion).indicator hgraph
  · simp only [vecIndicator_eq_indicator]
    exact (hFind.indicator hgraph).hasMeasVersion
  · intro ω i
    have hCm : MeasurableSet (D ω).carrier := hcar.preimage (measurable_prodMk_left (x := ω))
    have hb := isBounded_eBall (D ω).rootCenter (1.8 * (D ω).rootRadius)
    have : IsFiniteMeasure (volume.restrict (eqBall D ω)) :=
      isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
    have hq : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 2 ≤ 2 * d by omega)
    have h1 : MemLp ((D ω).carrier.indicator (fun x => F ω x i)) (2 * d : ℕ) volume :=
      (memLp_indicator_iff_restrict hCm).mpr (hFL ω i)
    have he : (fun x => vecIndicator (D ω).carrier (F ω) x i) =
        (D ω).carrier.indicator (fun x => F ω x i) := by
      funext x
      by_cases hx : x ∈ (D ω).carrier
      · rw [indicator_of_mem hx, vecIndicator, ite_eq_left hx]
      · rw [indicator_of_notMem hx, vecIndicator, ite_eq_right hx, Pi.zero_apply]
    rw [he]
    exact (h1.mono_measure Measure.restrict_le_self).mono_exponent hq
  · intro ω
    exact MemLp.zero

end IsotropicDrift.Proofs.UpdateMeasPatch

end
