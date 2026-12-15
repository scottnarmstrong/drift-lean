/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.ContractionStep.Stopping
import IsotropicDrift.Foundations.CoarseGrainedMeas.Reconstruction
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.MeasureTheory.Measure.Prod

/-! # Local measurability of a failure site (Section 14; Section 10) -/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open Foundations.PoincareForms

variable {d : ℕ}

/-- Increasing the spatial window preserves measurability at a fixed truncation level. -/
theorem realSigmaOn_mono_region {Lam : ℝ} {m : ℕ} {U V : Set (PDE.Vec d)} (hUV : U ⊆ V) :
    realSigmaOn Lam m U ≤ realSigmaOn Lam m V := by
  apply MeasurableSpace.comap_mono
  let i (E : BoundedBorel U) : BoundedBorel V :=
    ⟨E.val, E.property.1, E.property.2.1, E.property.2.2.trans hUV⟩
  apply MeasurableSpace.comap_le_comap_of_eq_comp (fun q E => q (i E))
  · exact measurable_pi_iff.mpr fun E => measurable_pi_apply (i E)
  · rfl

private theorem density_excursion_measurable {Ω : Type*} [MeasurableSpace Ω]
    {U : Set (PDE.Vec d)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (ρ : Ω → PDE.Vec d → ℝ) (hcont : ∀ ω, Continuous (ρ ω)) (ht : ∀ ω x, 0 < ρ ω x)
    {t : ℝ} (ht' : 0 < t)
    (hdata : Measurable fun ω (E : BoundedBorel U) => ∫ x in E.val, ρ ω x) :
    MeasurableSet {ω | ∃ x ∈ U, t < max (ρ ω x) (ρ ω x)⁻¹} := by
  let f (ω : Ω) (x : PDE.Vec d) :=
    Foundations.recoverScalar hU.measurableSet (fun E => ∫ y in E.val, ρ ω y) x
  have hf : Measurable fun s : Ω × PDE.Vec d => f s.1 s.2 :=
    (Foundations.measurable_recoverScalar hU.measurableSet).comp
      ((hdata.comp measurable_fst).prodMk measurable_snd)
  let A : Set (Ω × PDE.Vec d) :=
    {s | t < f s.1 s.2 ∨ f s.1 s.2 < t⁻¹}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const hf).union (measurableSet_lt hf measurable_const)
  let μ := (volume : Measure (PDE.Vec d)).restrict U
  have hF : Measurable fun ω => μ (Prod.mk ω ⁻¹' A) := measurable_measure_prodMk_left hA
  have hEq ω : (∃ x ∈ U, t < max (ρ ω x) (ρ ω x)⁻¹) ↔ 0 < μ (Prod.mk ω ⁻¹' A) := by
    let B : Set (PDE.Vec d) := {x | t < ρ ω x ∨ ρ ω x < t⁻¹}
    have hB : IsOpen B := (isOpen_lt continuous_const (hcont ω)).union
      (isOpen_lt (hcont ω) continuous_const)
    have hInt : IntegrableOn (ρ ω) U :=
      ((hcont ω).continuousOn.integrableOn_compact hUb.isCompact_closure).mono_set subset_closure
    have hrec : f ω =ᵐ[μ] ρ ω := Foundations.recoverScalar_integrals_ae hU hInt
    have hAe : Prod.mk ω ⁻¹' A =ᵐ[μ] B := by
      filter_upwards [hrec] with x hx
      change (t < f ω x ∨ f ω x < t⁻¹) = (t < ρ ω x ∨ ρ ω x < t⁻¹)
      rw [hx]
    rw [measure_congr hAe, Measure.restrict_apply hB.measurableSet]
    have hvol : 0 < volume (B ∩ U) ↔ (B ∩ U).Nonempty :=
      (hB.inter hU).measure_pos_iff _
    rw [hvol]
    constructor
    · rintro ⟨x, hx, hw⟩
      rcases lt_max_iff.mp hw with hh | hh
      · exact ⟨x, Or.inl hh, hx⟩
      · exact ⟨x, Or.inr ((lt_inv_comm₀ ht' (ht ω x)).mp hh), hx⟩
    · rintro ⟨x, hx, hxU⟩
      refine ⟨x, hxU, lt_max_iff.mpr ?_⟩
      rcases hx with hh | hh
      · exact Or.inl hh
      · exact Or.inr ((lt_inv_comm₀ ht' (ht ω x)).mpr hh)
  have heq : {ω | ∃ x ∈ U, t < max (ρ ω x) (ρ ω x)⁻¹} =
      {ω | 0 < μ (Prod.mk ω ⁻¹' A)} := Set.ext hEq
  rw [heq]
  exact measurableSet_lt measurable_const hF

/-- The measurability clause of l.separated(i), for a run satisfying the
induction hypothesis. The density excursion only needs access to the state
integrals on the cube of side 2 r_n. -/
theorem measurableSet_failure_of_induction {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    {run : Run d} {n : ℕ} (hRun : IsRunUpTo p kit P X run n)
    (hInd : InductionHypothesis p kit P X run n) (w : Fin d → ℤ) :
    MeasurableSet[realSigmaOn p.Lam (p.S.m n) (cube (latticePoint w) (60 * p.S.r n))]
      {ω : RealSpace d p.Lam | failure p run n (good p kit run n) w ω.val} := by
  let c := latticePoint w
  let r := p.S.r n
  let U := cube c (2 * r)
  let W := cube c (60 * r)
  let M := realSigmaOn p.Lam (p.S.m n) W
  let inst : MeasurableSpace (RealSpace d p.Lam) := M
  have hr : 0 < r := by dsimp [r, ScaleParameters.r]; positivity
  have hU := isOpen_cube c (2 * r)
  have hUb : Bornology.IsBounded U := by
    change Bornology.IsBounded (cube c (2 * r))
    rw [cube_eq_metric_ball _ (by positivity : 0 < 2 * r)]
    exact Metric.isBounded_ball
  have hUV : thicken (12 * r) U ⊆ W := by
    have hdist {x : PDE.Vec d} (hx : x ∈ U) : dist x c < r := by
      change x ∈ cube c (2 * r) at hx
      rw [cube_eq_metric_ball _ (by positivity : 0 < 2 * r), Metric.mem_ball] at hx
      linarith only [hx]
    intro x hx
    change x ∈ cube c (60 * r)
    rw [cube_eq_metric_ball _ (by positivity : 0 < 60 * r), Metric.mem_ball]
    rcases hx with hx | ⟨y, hy, hxy⟩
    · linarith only [hdist hx, hr]
    · linarith only [hdist hy, dist_triangle x y c, hxy, hr]
  let ρ (ω : RealSpace d p.Lam) := (run.state n ω.val).fields.rho
  have hdata : Measurable fun ω (E : BoundedBorel U) => ∫ x in E.val, ρ ω x := by
    have h := (hInd.h1_state.1 U hU hUb).1.mono (realSigmaOn_mono_region hUV) le_rfl
    apply measurable_pi_iff.mpr
    intro E
    exact (measurable_pi_apply none).comp ((measurable_pi_apply E).comp h)
  have hexc := density_excursion_measurable hU hUb ρ
    (fun ω => (hRun.state_representative n le_rfl ω.val).1)
    (fun ω => (hInd.h3 ω.val ω.property).2.2.1)
    (t := r ^ p.K.delta1 p.α) (Real.rpow_pos_of_pos hr _) hdata
  have hg : MeasurableSet {ω : RealSpace d p.Lam | good p kit run n w ω.val} := by
    have hw := hInd.h1_events.1 w
    rwa [show 2 * (30 * p.S.r n) = 60 * p.S.r n by ring] at hw
  exact hg.compl.union hexc

/-- Locality of the stop rule in the window of Section 10. -/
theorem measurableSet_isStopped_of_induction {p : ConstructionParams d} {kit : Kit d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d}
    {run : Run d} {n : ℕ} (hRun : IsRunUpTo p kit P X run n)
    (hInd : InductionHypothesis p kit P X run n) (x : PDE.Vec d) :
    MeasurableSet[realSigmaOn p.Lam (p.S.m n)
      (thicken (contrSide p n / 2 + 30 * p.S.r n) (cube x (contrSide p n)))]
      {ω : RealSpace d p.Lam | IsStopped p run n (good p kit run n) x ω.val} := by
  apply measurableSet_isStopped
  intro w hw
  exact realSigmaOn_mono_region (failure_window_subset_tile_window p n hw) _
    (measurableSet_failure_of_induction hRun hInd w)

end IsotropicDrift.Construction
