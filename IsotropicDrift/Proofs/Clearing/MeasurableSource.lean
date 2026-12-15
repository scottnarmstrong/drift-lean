/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import Mathlib.MeasureTheory.Function.L2Space
import IsotropicDrift.Proofs.Clearing.MeasurableL2
import IsotropicDrift.Proofs.Clearing.MeasurableRestriction
import IsotropicDrift.Proofs.Clearing.MovingSets
import IsotropicDrift.Proofs.Clearing.AnnularPadding
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

/-! # The measurable energy class of the zero-extended annular datum -/

public section

open PDE MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace IsotropicDrift.Construction

private theorem exists_clearing_compact_windows (d : ℕ) :
    ∃ Q : ℕ → Set (Vec d), (∀ i, IsCompact (Q i)) ∧
      ∀ U : Set (Vec d), IsOpen U → U = ⋃ i ∈ {i : ℕ | Q i ⊆ U}, Q i := by
  let c := denseSeq (Vec d)
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let Q (i : ℕ) := Metric.closedBall (c i.unpair.1) (r i.unpair.2)
  refine ⟨Q, fun i => isCompact_closedBall _ _, fun U hU => ?_⟩
  have hsub : (⋃ i ∈ {i : ℕ | Q i ⊆ U}, Q i) ⊆ U :=
    iUnion₂_subset fun _ hi => hi
  apply Subset.antisymm _ hsub
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  have hr : 0 < r j := by dsimp [r]; positivity
  obtain ⟨y, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (denseRange_denseSeq (Vec d) x) _ hr
  let k := Nat.pair i j
  have he : Q k = Metric.closedBall (c i) (r j) := by simp only [Q, k, Nat.unpair_pair]
  refine mem_iUnion₂.mpr ⟨k, ?_, ?_⟩
  · intro y hy
    rw [he, Metric.mem_closedBall] at hy
    have hh := dist_triangle y (c i) x
    rw [dist_comm (c i) x] at hh
    exact hball (Metric.mem_ball.mpr (by linarith only [hh, hy, hi, hj]))
  · rw [he, Metric.mem_closedBall]
    exact hi.le

/-- All the local integrals of the raw datum suffice to recover its restriction
to a moving open source region in the Borel structure on (L^2). -/
theorem measurable_clearing_source_of_open {X : Type*} [MeasurableSpace X] {d : ℕ}
    (U : X → Set (Vec d)) (hU : ∀ x, IsOpen (U x))
    (hWindow : ∀ Q : Set (Vec d), IsCompact Q → MeasurableSet {x | Q ⊆ U x})
    (g : X → Vec d → ℝ)
    (hRead : ∀ E : BoundedBorel (univ : Set (Vec d)), Measurable fun x => ∫ y in E.val, g x y)
    (hInt : ∀ x, IntegrableOn (g x) (U x))
    (hLp : ∀ x, MemLp ((U x).indicator (g x)) 2 volume) :
    Measurable[inferInstance, borel (Lp ℝ 2 (volume : Measure (Vec d)))]
      (fun x => (hLp x).toLp ((U x).indicator (g x))) := by
  obtain ⟨Q, hQ, hCov⟩ := exists_clearing_compact_windows d
  refine measurable_L2_of_setIntegrals volume fun E hEm _ => ?_
  have hE (x : X) :
      (∫ y in E, (hLp x).toLp ((U x).indicator (g x)) y) =
        ∫ y in E ∩ U x, g x y := by
    calc
      _ = ∫ y in E, (U x).indicator (g x) y :=
        integral_congr_ae (((hLp x).coeFn_toLp).filter_mono ae_restrict_le)
      _ = _ := by
        rw [integral_indicator (hU x).measurableSet, Measure.restrict_restrict (hU x).measurableSet, inter_comm]
  simp_rw [hE]
  apply measurable_setIntegral_inter_of_countable_cover volume hEm
    (fun i => (hQ i).measurableSet) (fun x => hCov _ (hU x))
    (fun i => hWindow (Q i) (hQ i)) hInt
  intro s
  let F := E ∩ ⋃ i ∈ s, Q i
  have hFin : IsCompact (⋃ i ∈ s, Q i) := s.finite_toSet.isCompact_biUnion (fun i _ => hQ i)
  let hF : BoundedBorel (univ : Set (Vec d)) := ⟨F, hEm.inter hFin.measurableSet,
    hFin.isBounded.subset inter_subset_right, subset_univ _⟩
  change Measurable fun x => ∫ y in F, g x y
  exact hRead hF

/-- The compact-window inclusion tests for the two moving annuli are
Borel in the centre and the radius. -/
theorem measurableSet_compact_subset_eAnnulus {X : Type*} [MeasurableSpace X] {d : ℕ}
    {x : X → Vec d} {a b : X → ℝ} (hx : Measurable x) (ha : Measurable a) (hb : Measurable b)
    {Q : Set (Vec d)} (hQ : IsCompact Q) :
    MeasurableSet {w | Q ⊆ eAnnulus (x w) (a w) (b w)} := by
  let f (w : X) (y : Vec d) := vecEuclideanNorm (y - x w)
  have hf (w : X) : Continuous (f w) :=
    continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  have hfm (y : Vec d) : Measurable fun w => f w y :=
    continuous_vecEuclideanNorm.measurable.comp (measurable_const.sub hx)
  have hlo := measurableSet_forall_pos_on_compact (f := fun w y => f w y - a w)
    hQ (fun w => (hf w).sub continuous_const) (fun y => (hfm y).sub ha)
  have hhi := measurableSet_forall_pos_on_compact (f := fun w y => b w - f w y)
    hQ (fun w => continuous_const.sub (hf w)) (fun y => hb.sub (hfm y))
  convert hlo.inter hhi using 1
  ext w
  simp only [mem_ofPred_eq, mem_inter_iff, sub_pos]
  exact ⟨fun h => ⟨fun y hy => (h hy).1, fun y hy => (h hy).2⟩,
    fun h y hy => ⟨h.1 y hy, h.2 y hy⟩⟩

end IsotropicDrift.Construction
