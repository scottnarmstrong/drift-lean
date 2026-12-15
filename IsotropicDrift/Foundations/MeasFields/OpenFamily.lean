/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Boxes
public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Frozen.Defs.Cube
public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.MeasTools.DenseFamily
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Measurable families of open sets

`MeasOpenSet U` says that the realizations `U ω ⊆ ℝ^d` are open and that, for every closed box `Q`
with rational corners, `{ω | Q ⊆ U ω}` is measurable.  This is what is needed to solve problems
with zero boundary values on `U ω` measurably (the countably many test functions supported in a
finite union of such boxes become available on a measurable event).  It implies that the graph
`{(ω, x) | x ∈ U ω}` is measurable.

Criteria are given for Euclidean balls and cubes with measurable centre and radius, and for
complements `U ω \ K ω` where `K ω` is a countable union of balls with measurable data, or a
closed set with measurable distance function, or a closed set with measurable graph each of whose
points has neighbourhoods of positive measure in the set.  Over a general measurable space,
measurability of the graph alone is not used to decide `Q ∩ K ω = ∅`.
-/

public section

open MeasureTheory Set Metric Filter TopologicalSpace
open scoped Topology ENNReal

namespace IsotropicDrift.Foundations.MeasFields

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- A measurable family of open sets. -/
structure MeasOpenSet (U : Ω → Set (PDE.Vec d)) : Prop where
  /-- Every realization is open. -/
  isOpen : ∀ ω, IsOpen (U ω)
  /-- Containment of a rational box is a measurable event. -/
  measurableSet_ratBox_subset : ∀ a b : Fin d → ℚ, MeasurableSet {ω | ratBox a b ⊆ U ω}

namespace MeasOpenSet

variable {U V : Ω → Set (PDE.Vec d)}

/-- The graph of a measurable family of open sets is measurable. -/
theorem measurableSet_graph (h : MeasOpenSet U) :
    MeasurableSet {p : Ω × PDE.Vec d | p.2 ∈ U p.1} := by
  have heq : {p : Ω × PDE.Vec d | p.2 ∈ U p.1} =
      ⋃ q : (Fin d → ℚ) × (Fin d → ℚ), {ω | ratBox q.1 q.2 ⊆ U ω} ×ˢ ratBox q.1 q.2 := by
    ext ⟨ω, x⟩
    constructor
    · intro hx
      obtain ⟨a, b, hmem, hsub⟩ := exists_ratBox_mem_subset (h.isOpen ω) hx
      exact mem_iUnion.2 ⟨(a, b), hsub, fun i => (hmem i).1.le, fun i => (hmem i).2.le⟩
    · intro hx
      obtain ⟨q, hq, hxq⟩ := mem_iUnion.1 hx
      exact hq hxq
  rw [heq]
  exact MeasurableSet.iUnion fun q =>
    (h.measurableSet_ratBox_subset q.1 q.2).prod (measurableSet_ratBox q.1 q.2)

/-- A fixed open set. -/
theorem const {s : Set (PDE.Vec d)} (hs : IsOpen s) : MeasOpenSet (fun _ : Ω => s) :=
  ⟨fun _ => hs, fun _ _ => MeasurableSet.const _⟩

/-- Intersections of two measurable families of open sets. -/
theorem inter (hU : MeasOpenSet U) (hV : MeasOpenSet V) :
    MeasOpenSet (fun ω => U ω ∩ V ω) := by
  refine ⟨fun ω => (hU.isOpen ω).inter (hV.isOpen ω), fun a b => ?_⟩
  have : {ω | ratBox a b ⊆ U ω ∩ V ω} =
      {ω | ratBox a b ⊆ U ω} ∩ {ω | ratBox a b ⊆ V ω} := by
    ext ω
    exact subset_inter_iff
  rw [this]
  exact (hU.measurableSet_ratBox_subset a b).inter (hV.measurableSet_ratBox_subset a b)

/-- Removing a random closed set, when disjointness from rational boxes is measurable. -/
theorem diff (hU : MeasOpenSet U) {K : Ω → Set (PDE.Vec d)} (hK : ∀ ω, IsClosed (K ω))
    (hdisj : ∀ a b : Fin d → ℚ, MeasurableSet {ω | Disjoint (ratBox a b) (K ω)}) :
    MeasOpenSet (fun ω => U ω \ K ω) := by
  refine ⟨fun ω => (hU.isOpen ω).sdiff (hK ω), fun a b => ?_⟩
  have : {ω | ratBox a b ⊆ U ω \ K ω} =
      {ω | ratBox a b ⊆ U ω} ∩ {ω | Disjoint (ratBox a b) (K ω)} := by
    ext ω
    exact subset_sdiff
  rw [this]
  exact (hU.measurableSet_ratBox_subset a b).inter (hdisj a b)

end MeasOpenSet

/-- A strict upper bound over a compact set, for a family continuous in the point and measurable
in the parameter. -/
theorem measurableSet_forall_lt_of_isCompact {Q : Set (PDE.Vec d)} (hQ : IsCompact Q)
    {f : Ω → PDE.Vec d → ℝ} (hf : ∀ x, Measurable fun ω => f ω x)
    (hc : ∀ ω, Continuous (f ω)) {r : Ω → ℝ} (hr : Measurable r) :
    MeasurableSet {ω | ∀ x ∈ Q, f ω x < r ω} := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  have : Nonempty Q := hne.to_subtype
  have hsup : Measurable fun ω => ⨆ x : Q, f ω x :=
    measurable_iSup_of_continuous (fun ω (x : Q) => f ω x) (fun x => hf x)
      (fun ω => (hc ω).comp continuous_subtype_val)
  have heq : {ω | ∀ x ∈ Q, f ω x < r ω} = {ω | (⨆ x : Q, f ω x) < r ω} := by
    ext ω
    have hbdd : BddAbove (range fun x : Q => f ω x) := by
      have := (hQ.image (hc ω)).bddAbove
      rwa [image_eq_range] at this
    constructor
    · intro h
      obtain ⟨x, hx, hmax⟩ := hQ.exists_isMaxOn hne (hc ω).continuousOn
      exact lt_of_le_of_lt (ciSup_le fun y => hmax y.2) (h x hx)
    · intro h x hx
      exact lt_of_le_of_lt (le_ciSup hbdd ⟨x, hx⟩) h
  rw [heq]
  exact measurableSet_lt hsup hr

/-- A non-strict lower bound over any set, for a family continuous in the point and measurable in
the parameter. -/
theorem measurableSet_forall_ge (Q : Set (PDE.Vec d)) {f : Ω → PDE.Vec d → ℝ}
    (hf : ∀ x, Measurable fun ω => f ω x) (hc : ∀ ω, Continuous (f ω)) {r : Ω → ℝ}
    (hr : Measurable r) : MeasurableSet {ω | ∀ x ∈ Q, r ω ≤ f ω x} := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense Q
  have heq : {ω | ∀ x ∈ Q, r ω ≤ f ω x} = ⋂ x ∈ D, {ω | r ω ≤ f ω x} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h x _ => h x x.2, fun h x hx => ?_⟩
    have hcl : IsClosed {y : Q | r ω ≤ f ω y} :=
      isClosed_le continuous_const ((hc ω).comp continuous_subtype_val)
    exact hcl.closure_subset_iff.2 (fun y hy => h y hy) (hD ⟨x, hx⟩)
  rw [heq]
  exact MeasurableSet.biInter hDc fun x _ => measurableSet_le hr (hf x)

/-- Continuity of the Euclidean distance to a point. -/
private theorem continuous_eDist (c : PDE.Vec d) :
    Continuous fun x : PDE.Vec d => PDE.vecEuclideanNorm (x - c) :=
  PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)

private theorem measurable_eDist (x : PDE.Vec d) {c : Ω → PDE.Vec d} (hc : Measurable c) :
    Measurable fun ω => PDE.vecEuclideanNorm (x - c ω) :=
  PDE.continuous_vecEuclideanNorm.measurable.comp (measurable_const.sub hc)

/-- Euclidean balls with measurable centre and radius. -/
theorem measOpenSet_eBall {c : Ω → PDE.Vec d} (hc : Measurable c) {r : Ω → ℝ}
    (hr : Measurable r) : MeasOpenSet (fun ω => eBall (c ω) (r ω)) := by
  refine ⟨fun ω => isOpen_lt (continuous_eDist (c ω)) continuous_const, fun a b => ?_⟩
  exact measurableSet_forall_lt_of_isCompact (isCompact_ratBox a b)
    (f := fun ω x => PDE.vecEuclideanNorm (x - c ω)) (fun x => measurable_eDist x hc)
    (fun ω => continuous_eDist (c ω)) hr

/-- Open cubes with measurable centre and side length. -/
theorem measOpenSet_cube {c : Ω → PDE.Vec d} (hc : Measurable c) {R : Ω → ℝ}
    (hR : Measurable R) : MeasOpenSet (fun ω => cube (c ω) (R ω)) := by
  refine ⟨fun ω => isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo, fun a b => ?_⟩
  have heq : {ω | ratBox a b ⊆ cube (c ω) (R ω)} =
      ⋂ i, {ω | ∀ x ∈ ratBox a b, |x i - c ω i| < R ω / 2} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    have key : ∀ x : PDE.Vec d, x ∈ cube (c ω) (R ω) ↔ ∀ i, |x i - c ω i| < R ω / 2 := by
      intro x
      simp only [cube, mem_univ_pi, mem_Ioo, abs_sub_lt_iff]
      refine forall_congr' fun i => ?_
      constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
    exact ⟨fun h i x hx => (key x).1 (h hx) i, fun h x hx => (key x).2 fun i => h i x hx⟩
  rw [heq]
  refine MeasurableSet.iInter fun i => ?_
  exact measurableSet_forall_lt_of_isCompact (isCompact_ratBox a b)
    (f := fun ω x => |x i - c ω i|)
    (fun x => continuous_abs.measurable.comp
      (measurable_const.sub ((measurable_pi_apply i).comp hc)))
    (fun ω => ((continuous_apply i).sub continuous_const).abs) (hR.div_const 2)

/-! ### Disjointness from random closed sets -/

/-- Disjointness from a countable union of closed Euclidean balls with measurable centres, radii
and presence is measurable. -/
theorem measurableSet_disjoint_iUnion_closedEBall {ι : Type*} [Countable ι]
    {S : Ω → Set ι} (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    {c : ι → Ω → PDE.Vec d} (hc : ∀ i, Measurable (c i)) {r : ι → Ω → ℝ}
    (hr : ∀ i, Measurable (r i)) {Q : Set (PDE.Vec d)} (hQ : IsCompact Q) :
    MeasurableSet {ω | Disjoint Q
      (⋃ i ∈ S ω, {x | PDE.vecEuclideanNorm (x - c i ω) ≤ r i ω})} := by
  have heq : {ω | Disjoint Q (⋃ i ∈ S ω, {x | PDE.vecEuclideanNorm (x - c i ω) ≤ r i ω})} =
      ⋂ i, ({ω | i ∈ S ω}ᶜ ∪
        {ω | ∀ x ∈ Q, -PDE.vecEuclideanNorm (x - c i ω) < -r i ω}) := by
    ext ω
    simp only [mem_ofPred_eq, disjoint_iUnion_right, mem_iInter, mem_union, mem_compl_iff,
      neg_lt_neg_iff]
    refine forall_congr' fun i => ?_
    rw [← imp_iff_not_or]
    refine forall_congr' fun _ => ?_
    rw [Set.disjoint_left]
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    simp only [mem_ofPred_eq, not_le]
  rw [heq]
  refine MeasurableSet.iInter fun i => (hS i).compl.union ?_
  exact measurableSet_forall_lt_of_isCompact hQ
    (f := fun ω x => -PDE.vecEuclideanNorm (x - c i ω))
    (fun x => (measurable_eDist x (hc i)).neg)
    (fun ω => (continuous_eDist (c i ω)).neg) (hr i).neg

/-- Disjointness from a countable union of open Euclidean balls with measurable data is
measurable. -/
theorem measurableSet_disjoint_iUnion_eBall {ι : Type*} [Countable ι]
    {S : Ω → Set ι} (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    {c : ι → Ω → PDE.Vec d} (hc : ∀ i, Measurable (c i)) {r : ι → Ω → ℝ}
    (hr : ∀ i, Measurable (r i)) (Q : Set (PDE.Vec d)) :
    MeasurableSet {ω | Disjoint Q (⋃ i ∈ S ω, eBall (c i ω) (r i ω))} := by
  have heq : {ω | Disjoint Q (⋃ i ∈ S ω, eBall (c i ω) (r i ω))} =
      ⋂ i, ({ω | i ∈ S ω}ᶜ ∪
        {ω | ∀ x ∈ Q, r i ω ≤ PDE.vecEuclideanNorm (x - c i ω)}) := by
    ext ω
    simp only [mem_ofPred_eq, disjoint_iUnion_right, mem_iInter, mem_union, mem_compl_iff]
    refine forall_congr' fun i => ?_
    rw [← imp_iff_not_or]
    refine forall_congr' fun _ => ?_
    rw [Set.disjoint_left]
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    simp only [eBall, mem_ofPred_eq, not_lt]
  rw [heq]
  refine MeasurableSet.iInter fun i => (hS i).compl.union ?_
  exact measurableSet_forall_ge Q (f := fun ω x => PDE.vecEuclideanNorm (x - c i ω))
    (fun x => measurable_eDist x (hc i)) (fun ω => continuous_eDist (c i ω)) (hr i)

/-- Disjointness from a random closed set whose distance function is measurable. -/
theorem measurableSet_disjoint_of_infEDist {K : Ω → Set (PDE.Vec d)}
    (hK : ∀ ω, IsClosed (K ω)) (hd : ∀ x, Measurable fun ω => infEDist x (K ω))
    {Q : Set (PDE.Vec d)} (hQ : IsCompact Q) : MeasurableSet {ω | Disjoint Q (K ω)} := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense Q
  have heq : {ω | Disjoint Q (K ω)} =
      ⋃ n : ℕ, ⋂ x ∈ D, {ω | ((n : ℝ≥0∞) + 1)⁻¹ ≤ infEDist (x : PDE.Vec d) (K ω)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    have hcont : Continuous fun x : PDE.Vec d => infEDist x (K ω) := continuous_infEDist
    constructor
    · intro hdisj
      obtain ⟨δ, hδ, hsep⟩ := exists_pos_forall_lt_edist hQ (hK ω) hdisj
      have hδ0 : (δ : ℝ≥0∞) ≠ 0 := by
        simpa using hδ.ne'
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hδ0
      refine ⟨n, fun x _ => ?_⟩
      have hx : (δ : ℝ≥0∞) ≤ infEDist (x : PDE.Vec d) (K ω) :=
        le_infEDist.2 fun y hy => (hsep x x.2 y hy).le
      refine le_trans ?_ (hn.le.trans hx)
      exact ENNReal.inv_le_inv.2 (le_add_right le_rfl)
    · rintro ⟨n, hn⟩
      have hcl : IsClosed {y : Q | ((n : ℝ≥0∞) + 1)⁻¹ ≤ infEDist (y : PDE.Vec d) (K ω)} :=
        isClosed_le continuous_const (hcont.comp continuous_subtype_val)
      have hall : ∀ y : Q, ((n : ℝ≥0∞) + 1)⁻¹ ≤ infEDist (y : PDE.Vec d) (K ω) :=
        fun y => hcl.closure_subset_iff.2 (fun z hz => hn z hz) (hD y)
      refine Set.disjoint_left.2 fun x hxQ hxK => ?_
      have h := hall ⟨x, hxQ⟩
      rw [infEDist_zero_of_mem hxK, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at h
      exact (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩) h
  rw [heq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.biInter hDc fun x _ =>
    measurableSet_le measurable_const (hd x)

/-- Disjointness from a random closed set with measurable graph, every point of which has
neighbourhoods of positive measure in the set (for instance a locally finite union of closed balls
of positive radius, or the closure of an open set). -/
theorem measurableSet_disjoint_of_graph {K : Ω → Set (PDE.Vec d)}
    (hK : ∀ ω, IsClosed (K ω)) (hg : MeasurableSet {p : Ω × PDE.Vec d | p.2 ∈ K p.1})
    (hpos : ∀ ω, ∀ x ∈ K ω, ∀ ε > 0, volume (K ω ∩ ball x ε) ≠ 0)
    {Q : Set (PDE.Vec d)} (hQ : IsCompact Q) : MeasurableSet {ω | Disjoint Q (K ω)} := by
  set r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hr
  have hrpos : ∀ n, 0 < r n := fun n => by positivity
  have hrlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have heq : {ω | Disjoint Q (K ω)} =
      ⋃ n, {ω | volume (K ω ∩ thickening (r n) Q) = 0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hdisj
      obtain ⟨δ, hδ, hsub⟩ := hQ.exists_thickening_subset_open (hK ω).isOpen_compl
        (subset_compl_iff_disjoint_right.2 hdisj)
      obtain ⟨n, hn⟩ := (hrlim.eventually_lt_const hδ).exists
      refine ⟨n, ?_⟩
      have : K ω ∩ thickening (r n) Q = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        exact hsub (thickening_mono hn.le Q hx.2) hx.1
      rw [this, measure_empty]
    · rintro ⟨n, hn⟩
      refine Set.disjoint_left.2 fun x hxQ hxK => ?_
      refine hpos ω x hxK (r n) (hrpos n) (measure_mono_null ?_ hn)
      refine inter_subset_inter_right _ fun y hy => ?_
      exact mem_thickening_iff.2 ⟨x, hxQ, mem_ball.1 hy⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n => ?_
  have hm : Measurable fun ω => volume (K ω ∩ thickening (r n) Q) := by
    have hs : MeasurableSet
        ({p : Ω × PDE.Vec d | p.2 ∈ K p.1} ∩ Prod.snd ⁻¹' thickening (r n) Q) :=
      hg.inter (measurable_snd isOpen_thickening.measurableSet)
    exact measurable_measure_prodMk_left hs
  exact hm (measurableSet_singleton 0)

end IsotropicDrift.Foundations.MeasFields
