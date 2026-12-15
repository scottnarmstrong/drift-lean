/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.StageData
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Foundations.MeasFields.Field
import IsotropicDrift.Proofs.RecordsBorelGroups.HierarchyCover
import IsotropicDrift.Proofs.UpdateMeasurable.LabelsListing
import IsotropicDrift.Proofs.UpdateMeasurable.ResidualField
import IsotropicDrift.Proofs.ContrLocality.HoleLocality
import IsotropicDrift.Proofs.InductionStep.Context
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.UnitB.Prefix
import IsotropicDrift.Proofs.Probability.GoodTails
import IsotropicDrift.Construction.HierarchyFacts
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The measurable data of the repair along a run (Section 13)

Along a run satisfying the induction hypothesis through stage `n`, with the updated pairs local
at level `m_{k+1}`, every input read by the repair of the steps `k ≤ n` is measurable for the
`σ`-algebra `F_{m_{n+1}}(ℝ^d)` on the realization space.
-/

public section

open MeasureTheory Set Filter
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Proofs.UpdateMeasurable
open scoped Topology

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {d : ℕ}

/-- The value at a point of a measurable random field with continuous realizations is
measurable. -/
theorem rbg_measurable_eval_of_measField {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → PDE.Vec d → ℝ} (hF : MeasField F) (hc : ∀ ω, Continuous (F ω))
    (x : PDE.Vec d) : Measurable fun ω => F ω x := by
  let B : ℕ → Set (PDE.Vec d) := fun k => Metric.ball x (1 / ((k : ℝ) + 1))
  have hB : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hpos : ∀ k, 0 < volume.real (B k) := fun k =>
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x (hB k)).ne'
      measure_ball_lt_top.ne
  let G : ℕ → Ω → ℝ := fun k ω => (volume.real (B k))⁻¹ * ∫ y in B k, F ω y
  have hG : ∀ k, Measurable (G k) := fun k =>
    (hF.measurable_setIntegral _ Metric.isOpen_ball.measurableSet
      Metric.isBounded_ball).const_mul _
  refine measurable_of_tendsto_metrizable hG (tendsto_pi_nhds.2 fun ω => ?_)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hc ω).continuousAt (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun k hk => ?_⟩
  have hBδ : ∀ y ∈ B k, ‖F ω y - F ω x‖ ≤ ε / 2 := by
    intro y hy
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith only [this]
    have h2 : dist y x < δ := (Metric.mem_ball.1 hy).trans (h1.trans_lt hN)
    have h3 := hball h2
    rw [dist_eq_norm] at h3
    exact h3.le
  have hint : IntegrableOn (F ω) (B k) volume :=
    ((hc ω).continuousOn.integrableOn_compact (isCompact_closedBall x _)).mono_set
      Metric.ball_subset_closedBall
  have hsub : ∫ y in B k, (F ω y - F ω x) =
      (∫ y in B k, F ω y) - volume.real (B k) * F ω x := by
    rw [integral_sub hint (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
      smul_eq_mul]
  have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (measure_ball_lt_top (x := x)) hBδ
  have he : G k ω - F ω x = (volume.real (B k))⁻¹ * ∫ y in B k, (F ω y - F ω x) := by
    rw [hsub, mul_sub, inv_mul_cancel_left₀ (hpos k).ne']
  rw [dist_eq_norm, he, norm_mul, norm_inv, Real.norm_of_nonneg (hpos k).le]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [inv_mul_le_iff₀ (hpos k), mul_comm]
  exact hbound

/-- A statement on the hierarchy scales holds under the construction prefix. -/
theorem rbg_forConstructionsK_of_forHierarchyScales
    {Θ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ForHierarchyScales d Θ) :
    ForConstructionsK (d := d) fun p _ _ _ _ _ => Θ p.K p.α p.S := by
  intro κ
  unfold ForHierarchyScales EventuallyDim EventuallyScales at h
  unfold EventuallyDim EventuallyScales
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  specialize h K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro S hS Lam _ _ Ω _ P _ a bs _ _ _ _ _ kit _
  exact h S hS

/-- **The measurable data of the repair along a run.** -/
theorem rbg_data_of_run (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ k ≤ n, IsLocalFieldPair p.Lam (p.S.m (k + 1)) (9 * p.S.r (k + 1)) (run.upd k)) →
      @RbgData (RealSpace d p.Lam) (realSigmaOn p.Lam (p.S.m (n + 1)) univ) d p
        (fun ω => RepairCtx.ofRun p (good p kit run) run ω.1) n := by
  have hcov := rbg_forConstructionsK_of_forHierarchyScales (rbg_exists_obstacle_cover hd)
  have hlam := forConstructionsK_of_forParameters (d := d) forParameters_lam_le_c0
  refine (hcov.and hlam).mono ?_
  intro p kit Ω _ P X ⟨hC, hLam⟩ run n hrun hI hupd
  let _ : MeasurableSpace (RealSpace d p.Lam) :=
    realSigmaOn p.Lam (p.S.m (n + 1)) univ
  have hd0 : 0 < d := by omega
  have hm : ∀ k ≤ n + 1, p.S.m k ≤ p.S.m (n + 1) := fun k hk => scale_m_mono p hk
  have hadm : ∀ k ≤ n, ∀ ω : RealSpace d p.Lam,
      IsAdmissibleHierarchy p.S k (run.state k ω.1).labels := fun k hk ω =>
    ((hI k hk).h2 ω.1 ω.2).1
  have hstate : ∀ k ≤ n, IsLocalState p.Lam (p.S.m k) (12 * p.S.r k) (run.state k) :=
    fun k hk => (hI k hk).h1_state.1
  have hrep : ∀ k ≤ n, ∀ ω : RealSpace d p.Lam,
      (run.state k ω.1).fields.IsRepresentative := fun k hk ω =>
    hrun.state_representative k (by omega) ω.1
  have hid : Measurable[(inferInstance : MeasurableSpace (RealSpace d p.Lam)),
      realSigmaOn p.Lam (p.S.m (n + 1)) univ] (fun ω : RealSpace d p.Lam => ω) :=
    measurable_id
  have : Nonempty (Label d) := ⟨⟨0, 0, 0⟩⟩
  have hlabels : ∀ k ≤ n, RbgListed fun ω : RealSpace d p.Lam =>
      (run.state k ω.1).labels := by
    intro k hk
    obtain ⟨ℓ, S, hℓ, hS, hinj, himg⟩ := exists_labels_listing (hstate k hk)
      (hm k (by omega)) (n := k) (fun ω => (hadm k hk ω).1) hid
    exact rbg_listed_of_injOn (X := fun ω : RealSpace d p.Lam => (run.state k ω.1).labels)
      (ℓ := ℓ) (S := S) hℓ (fun i => measurableSet_setOfPred.1 (hS i)) hinj himg
  refine
    { par := fun _ => rfl
      good := ?_
      adm := hadm
      labels := hlabels
      pending := ?_
      rho := ?_
      rho_cont := fun k hk ω => (hrep k hk ω).1
      rho_pos := fun k hk ω x => ((hI k hk).h3 ω.1 ω.2).2.2.1 x
      residual := ?_
      holeCover := ?_
      oldCover := ?_ }
  · intro k hk w
    have h := (hI k hk).h1_events.1 w
    exact measurableSet_setOfPred.1
      (realSigmaOn_le_realSigmaOn (hm k (by omega)) (subset_univ _) _ h)
  · intro k hk x
    have h := ((hstate k hk) (Metric.ball 0 (‖x‖ + 1)) Metric.isOpen_ball
      Metric.isBounded_ball).2.2
    let E : Set (PendingEntry d) := {e | x ∈ eBall e.baseCenter e.baseRadius}
    have hE : MeasurableSet E := by
      have ht : Measurable (PendingEntry.toTuple (d := d)) :=
        measurable_iff_comap_le.mpr le_sup_left
      have hc : Measurable fun e : PendingEntry d => e.baseCenter :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp ht))
      have hr : Measurable fun e : PendingEntry d => e.baseRadius :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ht))
      exact measurableSet_lt (rbg_measurable_norm_sub measurable_const hc) hr
    have hcount : Measurable fun ω : RealSpace d p.Lam =>
        (pendingMeeting (Metric.ball 0 (‖x‖ + 1)) (run.state k ω.1).pending ∩ E).encard :=
      (h E hE).mono (realSigmaOn_le_realSigmaOn (hm k (by omega)) (subset_univ _)) le_rfl
    have he : (fun ω : RealSpace d p.Lam =>
        ∃ e ∈ (run.state k ω.1).pending, x ∈ eBall e.baseCenter e.baseRadius) =
        fun ω => (pendingMeeting (Metric.ball 0 (‖x‖ + 1))
          (run.state k ω.1).pending ∩ E).encard ≠ 0 := by
      funext ω
      refine propext ?_
      rw [Set.encard_ne_zero]
      constructor
      · rintro ⟨e, he, hx⟩
        refine ⟨e, ⟨he, x, hx, ?_⟩, hx⟩
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_add_one _
      · rintro ⟨e, ⟨he, -⟩, hx⟩
        exact ⟨e, he, hx⟩
    change Measurable fun ω : RealSpace d p.Lam =>
      ∃ e ∈ (run.state k ω.1).pending, x ∈ eBall e.baseCenter e.baseRadius
    rw [he]
    exact (measurable_from_top (f := fun t : ℕ∞ => t ≠ 0)).comp hcount
  · intro k hk x
    exact rbg_measurable_eval_of_measField
      (measField_state_rho (hstate k hk) (hm k (by omega)) (hrep k hk) hid)
      (fun ω => (hrep k hk ω).1) x
  · intro k hk
    let st' : Realization d → State d := fun ω => ⟨run.upd k ω, ∅, ∅⟩
    have hst' : IsLocalState p.Lam (p.S.m (k + 1)) (9 * p.S.r (k + 1)) st' := by
      intro U hU hUb
      refine ⟨hupd k hk U hU hUb, fun E _ => ?_, fun E _ => ?_⟩
      · have h0 : (fun ω : RealSpace d p.Lam =>
            (labelsMeeting U (st' ω.1).labels ∩ E).encard) = fun _ => 0 := by
          funext ω
          simp [st', labelsMeeting]
        rw [h0]
        exact measurable_const
      · have h0 : (fun ω : RealSpace d p.Lam =>
            (pendingMeeting U (st' ω.1).pending ∩ E).encard) = fun _ => 0 := by
          funext ω
          simp [st', pendingMeeting]
        rw [h0]
        exact measurable_const
    exact measVecField_state_residual hst' (hm (k + 1) (by omega)) hLam.1
      (fun ω => hrun.upd_representative k (by omega) ω.1) hid hd0 (hm (k + 1) (by omega))
  · intro k hk
    exact hC k (fun ω : RealSpace d p.Lam => (run.state k ω.1).labels) (hadm k hk)
      (hlabels k hk) (1.2 * cRad d) (holeList_scale_bounds hd).1
      (holeList_scale_bounds hd).2
      (fun β => ⟨β, β.center, 1.2 * (cRad d * β.radius)⟩)
      (by
        have ht : Measurable (Label.toTuple (d := d)) := comap_measurable _
        apply measurable_comap_iff.mpr
        exact measurable_id.prodMk ((measurable_fst.comp ht).prodMk
          (((measurable_fst.comp (measurable_snd.comp ht)).const_mul (cRad d)).const_mul 1.2)))
      (fun _ => rfl) (fun ω => holeList_isRescaledList (hadm k hk ω).1)
  · intro k hk
    have hA : (1 : ℝ) ≤ 2 * cAttach d :=
      (holeList_scale_bounds hd).1.trans (holeList_scale_bounds hd).2
    exact hC k (fun ω : RealSpace d p.Lam => (run.state k ω.1).labels) (hadm k hk)
      (hlabels k hk) 1 le_rfl hA (fun β => ⟨β, β.center, β.radius⟩)
      (by
        have ht : Measurable (Label.toTuple (d := d)) := comap_measurable _
        apply measurable_comap_iff.mpr
        exact measurable_id.prodMk ((measurable_fst.comp ht).prodMk
          (measurable_fst.comp (measurable_snd.comp ht))))
      (fun _ => rfl) (fun ω => nominalList_isRescaledList (hadm k hk ω).1)

end IsotropicDrift.Proofs.RecordsBorelGroups

end
