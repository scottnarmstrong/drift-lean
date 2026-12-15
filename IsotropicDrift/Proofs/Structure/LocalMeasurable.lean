/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Foundations.CoarseGrainedMeas.ExpectedSymmetry
import IsotropicDrift.Proofs.Structure.EnvMeasurable
import IsotropicDrift.Proofs.Structure.StateFacts

/-!
# Joint measurability of the stage fields (Section 3)

A continuous field whose integrals over all small balls are measurable in the sample is jointly
measurable (Carathéodory): the value at `x` is the limit of the averages over `B(x, 1/(k+1))`.
For the stage fields the ball integrals are the local integrals of (H1), measurable on the
(measurable) realization space and constant off it.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace IsotropicDrift.Construction.StructureInternal

variable {d : ℕ}

/-- The averages of a continuous function over small balls converge to its value. -/
theorem tendsto_ball_average {f : PDE.Vec d → ℝ} (hf : Continuous f) (x : PDE.Vec d) :
    Tendsto (fun k : ℕ => (∫ y in Metric.ball x (1 / ((k : ℝ) + 1)), f y) /
      volume.real (Metric.ball x (1 / ((k : ℝ) + 1)))) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  refine ⟨k, fun n hn => ?_⟩
  set r : ℝ := 1 / ((n : ℝ) + 1) with hr
  have hr0 : 0 < r := by positivity
  have hrδ : r < δ := by
    have h1 : 1 / δ < (n : ℝ) + 1 := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hn
      linarith only [hk, this]
    rw [hr, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at h1
    linarith only [h1]
  have hV : 0 < volume.real (Metric.ball x r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr0).ne' (measure_ball_lt_top).ne
  have hint : IntegrableOn f (Metric.ball x r) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      Metric.ball_subset_closedBall
  have hconst : ∫ y in Metric.ball x r, f x = f x * volume.real (Metric.ball x r) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hdiff : ‖∫ y in Metric.ball x r, (f y - f x)‖ ≤ (ε / 2) * volume.real (Metric.ball x r) := by
    refine norm_setIntegral_le_of_norm_le_const (measure_ball_lt_top) (fun y hy => ?_)
    have := hδf (lt_trans (Metric.mem_ball.mp hy) hrδ)
    rw [Real.dist_eq] at this
    exact (Real.norm_eq_abs _ ▸ this.le)
  have hsub : ∫ y in Metric.ball x r, (f y - f x) =
      (∫ y in Metric.ball x r, f y) - f x * volume.real (Metric.ball x r) := by
    rw [integral_sub hint (integrableOn_const (measure_ball_lt_top).ne), hconst]
  rw [Real.dist_eq]
  have heq : (∫ y in Metric.ball x r, f y) / volume.real (Metric.ball x r) - f x =
      ((∫ y in Metric.ball x r, f y) - f x * volume.real (Metric.ball x r)) /
        volume.real (Metric.ball x r) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hV, div_lt_iff₀ hV]
  rw [hsub, Real.norm_eq_abs] at hdiff
  nlinarith only [hdiff, hV, hε]

/-- Carathéodory: a continuous field with measurable ball integrals is jointly measurable. -/
theorem measurable_uncurry_of_ball_integrals {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → PDE.Vec d → ℝ} (hc : ∀ ω, Continuous (f ω))
    (hint : ∀ (x : PDE.Vec d) (r : ℝ), Measurable fun ω => ∫ y in Metric.ball x r, f ω y) :
    Measurable (Function.uncurry f) := by
  have hx : ∀ x : PDE.Vec d, Measurable fun ω => f ω x := fun x =>
    measurable_of_tendsto_metrizable
      (f := fun (k : ℕ) ω => (∫ y in Metric.ball x (1 / ((k : ℝ) + 1)), f ω y) /
        volume.real (Metric.ball x (1 / ((k : ℝ) + 1)))) (fun k => (hint x _).div_const _)
      (tendsto_pi_nhds.2 fun ω => tendsto_ball_average (hc ω) x)
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (x : PDE.Vec d) ω => f ω x)
    (fun ω => hc ω) hx
  exact h.comp measurable_swap

/-- The local integrals of the state are measurable in the sample on the realization space. -/
theorem measurable_state_integral {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    (henv : IsRandomEnvironment a bs) {Lam R : ℝ} {m : ℕ} {st : Realization d → State d}
    (hst : IsLocalState Lam m R st)
    (hS : MeasurableSet {ω : Ω | InRealizationSpace Lam (realize a bs ω)})
    {U : Set (PDE.Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (E : BoundedBorel U)
    (o : Option (Fin d × Fin d)) (c : ℝ)
    (hoff : ∀ ω : Realization d, ¬ InRealizationSpace Lam ω →
      ∫ x in E.1, (st ω).fields.values x o = c) :
    Measurable fun ω => ∫ x in E.1, (st (realize a bs ω)).fields.values x o := by
  classical
  let S : Set Ω := {ω : Ω | InRealizationSpace Lam (realize a bs ω)}
  let V := thicken R U
  have hm := ((measurable_pi_apply o).comp (measurable_pi_apply E)).comp (hst U hUo hUb).1
  let Y : S → RealSpace d Lam := fun ω => ⟨realize a bs ω, ω.property⟩
  have hY : Measurable[inferInstance, realSigmaOn Lam m V] Y := by
    apply measurable_comap_iff.mpr
    apply measurable_comap_iff.mpr
    have hR := (Foundations.measurable_restrictField henv V).comp
      (measurable_subtype_coe (p := (· ∈ S)))
    refine Measurable.of_eval fun E => ?_
    have hcut : Measurable (fun v : PDE.Mat d × (ℕ → PDE.Vec d) =>
        (v.1, fun k : Fin (m + 1) => v.2 k)) :=
      measurable_fst.prodMk (Measurable.of_eval fun k => (measurable_pi_apply (k : ℕ)).comp measurable_snd)
    exact hcut.comp ((measurable_pi_apply E).comp hR)
  have hfun : Measurable (fun ω : S => ∫ x in E.1, (st (realize a bs ω)).fields.values x o) :=
    hm.comp hY
  have hd' := hfun.dite (measurable_const (a := c)) hS
  have heq : (fun ω => ∫ x in E.1, (st (realize a bs ω)).fields.values x o) =
      fun ω => if hω : ω ∈ S then ∫ x in E.1, (st (realize a bs ω)).fields.values x o else c := by
    funext ω
    by_cases hω : ω ∈ S
    · simp only [hω, dite_true]
    · simp only [hω, dite_false]
      exact hoff _ hω
  rw [heq]
  exact hd'

/-- Local integrals over balls of one component of the state values are measurable. -/
private theorem measurable_ball_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {p : ConstructionParams d} {kit : Kit d} {run : Run d} {n : ℕ}
    (hd : 0 < d) (henv : IsRandomEnvironment a bs)
    (hrun : IsRun p kit P (realize a bs) run)
    (hI : InductionHypothesis p kit P (realize a bs) run n)
    (o : Option (Fin d × Fin d)) (c : ℝ) (hc : ∀ y : PDE.Vec d, (State.initial : State d).fields.values y o = c)
    (x : PDE.Vec d) (r : ℝ) :
    Measurable fun ω => ∫ y in Metric.ball x r, (run.state n (realize a bs ω)).fields.values y o := by
  by_cases hr : r ≤ 0
  · simp only [Metric.ball_eq_empty.2 hr, Measure.restrict_empty, integral_zero_measure]
    exact measurable_const
  have hr' : 0 < r := not_le.mp hr
  have hS := measurableSet_inRealizationSpace (a := a) (bs := bs) hd henv p.Lam
  refine measurable_state_integral henv hI.h1_state.1 hS Metric.isOpen_ball
    Metric.isBounded_ball ⟨Metric.ball x r, Metric.isOpen_ball.measurableSet, Metric.isBounded_ball,
      subset_rfl⟩ o (∫ y in Metric.ball x r, c) ?_
  intro ω hω
  rw [state_eq_initial_of_not_mem hrun hω n]
  simp only [hc]

/-- `ρ_n` is jointly measurable in the sample and the point. -/
theorem measurable_uncurry_rho {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {p : ConstructionParams d} {kit : Kit d} {run : Run d} {n : ℕ}
    (hd : 0 < d) (henv : IsRandomEnvironment a bs)
    (hrun : IsRun p kit P (realize a bs) run)
    (hI : InductionHypothesis p kit P (realize a bs) run n) :
    Measurable (Function.uncurry fun ω x => (run.state n (realize a bs ω)).fields.rho x) :=
  measurable_uncurry_of_ball_integrals (fun _ => (hrun.representative n _).1.1) fun x r =>
    measurable_ball_integral hd henv hrun hI none 1 (fun _ => rfl) x r

/-- `h_n` is jointly measurable in the sample and the point. -/
theorem measurable_uncurry_h {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {p : ConstructionParams d} {kit : Kit d} {run : Run d} {n : ℕ}
    (hd : 0 < d) (henv : IsRandomEnvironment a bs)
    (hrun : IsRun p kit P (realize a bs) run)
    (hI : InductionHypothesis p kit P (realize a bs) run n) :
    Measurable (Function.uncurry fun ω x => (run.state n (realize a bs ω)).fields.h x) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact measurable_uncurry_of_ball_integrals
    (f := fun ω x => (run.state n (realize a bs ω)).fields.h x i j)
    (fun ω => ((continuous_apply j).comp ((continuous_apply i).comp
      (hrun.representative n _).1.2.1)))
    fun x r => measurable_ball_integral hd henv hrun hI (some (i, j)) 0
      (fun _ => by simp [State.initial, FieldPair.one, FieldPair.values]) x r

end IsotropicDrift.Construction.StructureInternal

end
