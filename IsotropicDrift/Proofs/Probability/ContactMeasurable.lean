/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Probability.GoodTails
import IsotropicDrift.Proofs.Probability.Realizations
import IsotropicDrift.Proofs.LocalComp.Composition
import IsotropicDrift.Foundations.ProbIndep.FieldSigma
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! # Contact observables on the sampling space (Section 14) -/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem thicken_open_bounded {R : ℝ} {U : Set (PDE.Vec d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) : IsOpen (thicken R U) ∧ Bornology.IsBounded (thicken R U) := by
  have he : thicken R U = U ∪ Metric.thickening R U := by
    ext x
    exact or_congr Iff.rfl Metric.mem_thickening_iff.symm
  rw [he]
  exact ⟨hU.union Metric.isOpen_thickening, hb.union hb.thickening⟩

private theorem realSigmaOn_region_le {Lam : ℝ} {m : ℕ} {V W : Set (PDE.Vec d)}
    (hVW : V ⊆ W) : realSigmaOn Lam m V ≤ realSigmaOn Lam m W :=
  MeasurableSpace.comap_mono (Foundations.fieldSigma_mono_set
    (fun ω : Realization d => ω.a) (fun k ω => ω.b k) m hVW)

private theorem local_states_comap_le {p : ConstructionParams d} {run : Run d} {n : ℕ}
    (hLocal : ∀ i ≤ n, IsLocalState p.Lam (p.S.m i) (12 * p.S.r i) (run.state i))
    {V : Set (PDE.Vec d)} (ho : IsOpen V) (hb : Bornology.IsBounded V) :
    (⨆ k : Fin (n + 1), (stateSigma V).comap (fun ω : RealSpace d p.Lam => run.state k ω.1)) ≤
      realSigmaOn p.Lam (p.S.m (n + 1)) (thicken (30 * p.S.r (n + 1)) V) := by
  apply iSup_le
  intro k
  have hi : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hm := scale_m_mono p (hi.trans (Nat.le_succ n))
  have hr := hierarchy_radius_mono p.S (hi.trans (Nat.le_succ n))
  have hrad : 12 * p.S.r k ≤ 30 * p.S.r (n + 1) := by
    linarith only [hr, hierarchy_radius_pos p.S (n + 1)]
  have hs := ((hLocal k hi).mono hm hrad) V ho hb
  have hTop : (⊤ : MeasurableSpace ENat) = (inferInstance : MeasurableSpace ENat) :=
    le_antisymm (fun _ _ => MeasurableSet.of_discrete) le_top
  generalize realSigmaOn p.Lam (p.S.m (n + 1)) (thicken (30 * p.S.r (n + 1)) V) = M at hs ⊢
  unfold stateSigma fieldPairSigma
  simp only [hTop, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    sup_le_iff, iSup_le_iff, Function.comp_def, and_assoc]
  exact ⟨hs.1.comap_le, fun E hE => (hs.2.1 E hE).comap_le, fun E hE => (hs.2.2 E hE).comap_le⟩

private theorem local_events_generateFrom_le {p : ConstructionParams d} {kit : Kit d}
    {run : Run d} {n : ℕ}
    (hLocal : ∀ i ≤ n, IsLocalEvents p.Lam (p.S.m i) (30 * p.S.r i) (good p kit run i))
    (V : Set (PDE.Vec d)) :
    MeasurableSpace.generateFrom
      {A | ∃ (k : Fin (n + 1)) (z : Fin d → ℤ), latticePoint z ∈ V ∧
        A = {ω : RealSpace d p.Lam | good p kit run k z ω.1}} ≤
      realSigmaOn p.Lam (p.S.m (n + 1)) (thicken (30 * p.S.r (n + 1)) V) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨k, z, hz, rfl⟩
  have hi : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hm := scale_m_mono p (hi.trans (Nat.le_succ n))
  have hrad := mul_le_mul_of_nonneg_left (hierarchy_radius_mono p.S (hi.trans (Nat.le_succ n)))
    (by norm_num : (0 : ℝ) ≤ 30)
  have he := ((hLocal k hi).mono hm hrad) z
  have hop : cube (latticePoint z) (2 * (30 * p.S.r (n + 1))) ⊆ thicken (30 * p.S.r (n + 1)) V := by
    rw [Foundations.PoincareForms.cube_eq_metric_ball _
      (by have := hierarchy_radius_pos p.S (n + 1); positivity)]
    intro x hx
    rw [Metric.mem_ball, mul_div_cancel_left₀ _ two_ne_zero] at hx
    exact Or.inr ⟨latticePoint z, hz, hx⟩
  exact realSigmaOn_region_le hop _ he

private theorem recordsInput_le {p : ConstructionParams d} {kit : Kit d} {run : Run d} {n : ℕ}
    (hState : ∀ i ≤ n, IsLocalState p.Lam (p.S.m i) (12 * p.S.r i) (run.state i))
    (hEvents : ∀ i ≤ n, IsLocalEvents p.Lam (p.S.m i) (30 * p.S.r i) (good p kit run i))
    (hUpd : IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n))
    {V : Set (PDE.Vec d)} (ho : IsOpen V) (hb : Bornology.IsBounded V) :
    recordsInputSigma p run (good p kit run) n V ≤
      realSigmaOn p.Lam (p.S.m (n + 1)) (thicken (30 * p.S.r (n + 1)) V) := by
  have hrad : 9 * p.S.r (n + 1) ≤ 30 * p.S.r (n + 1) := by
    linarith only [hierarchy_radius_pos p.S (n + 1)]
  have hup := (hUpd.mono le_rfl hrad) V ho hb
  exact sup_le (sup_le (sup_le (local_states_comap_le hState ho hb)
    (local_events_generateFrom_le hEvents V)) hup.comap_le)
    (realSigmaOn_region_le subset_union_left)

private theorem nullMeasurableSet_realize {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} {Lam : ℝ}
    (henv : IsRandomEnvironment a bs)
    (hX : ∀ᵐ ω ∂P, InRealizationSpace Lam (realize a bs ω))
    {m : ℕ} {U : Set (PDE.Vec d)} {E : Set (Realization d)}
    (hE : MeasurableSet[realSigmaOn Lam m U] (Subtype.val ⁻¹' E)) :
    NullMeasurableSet (realize a bs ⁻¹' E) P := by
  obtain ⟨B, hB, he⟩ := exists_fieldSigma_event m U hX hE
  exact ⟨B, Foundations.fieldSigma_le henv _ _ _ hB, he⟩

/-- Compose the Borel contact output of `p.records`(v) with the local input rules and the
environment. The updated pair uses the local rule of `p.update`(a). -/
theorem contact_observables_of_records {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {p : ConstructionParams d} {kit : Kit d} {run : Run d} {n : ℕ}
    (henv : IsRandomEnvironment a bs)
    (hX : ∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω))
    (hi : ∀ i ≤ n, InductionHypothesis p kit P (realize a bs) run i)
    (hUpd : IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n))
    (hRecords : ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      ∀ z : Fin d → ℤ, closure (cube (latticePoint z) 1) ⊆ U →
        let m := recordsInputSigma p run (good p kit run) n (thicken (3 * p.S.r (n + 1)) U)
        MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ contactEvent p kit run (n + 1) z} ∧
        Measurable[m] (fun ω : RealSpace d p.Lam => contactCores p kit run (n + 1) z ω.1) ∧
        MeasurableSet[m] {ω : RealSpace d p.Lam | ω.1 ∈ coreHitEvent p kit run (n + 1) z})
    (z : Fin d → ℤ) :
    AEMeasurable (fun ω => contactCores p kit run (n + 1) z (realize a bs ω)) P ∧
      NullMeasurableSet (realize a bs ⁻¹' contactEvent p kit run (n + 1) z) P ∧
      NullMeasurableSet (realize a bs ⁻¹' coreHitEvent p kit run (n + 1) z) P := by
  let c := latticePoint z
  let U := cube c 2
  let V := thicken (3 * p.S.r (n + 1)) U
  have ho : IsOpen U := Foundations.PoincareForms.isOpen_cube c 2
  have hb : Bornology.IsBounded U := by
    dsimp [U]
    rw [Foundations.PoincareForms.cube_eq_metric_ball _ (by norm_num : (0 : ℝ) < 2)]
    exact Metric.isBounded_ball
  have hcover : closure (cube c 1) ⊆ U := by
    rw [Foundations.ConstitutiveCore.closure_cube_eq_pi _ one_pos]
    intro x hx i hi'
    have h := hx i hi'
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  obtain ⟨hmeas, hcount, hhit⟩ := hRecords U ho hb z hcover
  have hV := thicken_open_bounded (R := 3 * p.S.r (n + 1)) ho hb
  have hle := recordsInput_le (V := V) (fun i hii => (hi i hii).h1_state.1)
    (fun i hii => (hi i hii).h1_events.1) hUpd hV.1 hV.2
  refine ⟨NullMeasurable.aemeasurable (fun E hE => ?_), ?_, ?_⟩
  · exact nullMeasurableSet_realize henv hX
      (E := (contactCores p kit run (n + 1) z) ⁻¹' E) (hle _ (hcount hE))
  · exact nullMeasurableSet_realize henv hX (hle _ hmeas)
  · exact nullMeasurableSet_realize henv hX (hle _ hhit)

end IsotropicDrift.Construction
