/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.KitClearing
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import IsotropicDrift.Foundations.MeasTools.BallUnion
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Random Euclidean balls: measurable graphs and incidence events (Section 11)

For measurable centre and radius functions the open ball, the closed ball and the annulus have
measurable graphs; the events that two balls meet and that a closed or open ball lies in a given
family of open balls are measurable.  The containment test uses the compactness of the closed
ball: containment in a union is containment in a finite union, which is an open condition on the
centres and radii.
-/

public section

open Set Function MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The Euclidean distance of two measurable points is measurable. -/
theorem measurable_euclideanDist {x y : Ω → Vec d} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun ω => vecEuclideanNorm (x ω - y ω) :=
  continuous_vecEuclideanNorm.measurable.comp (hx.sub hy)

/-- Membership in a random open ball. -/
theorem measurableSet_mem_eBall {x c : Ω → Vec d} {r : Ω → ℝ} (hx : Measurable x)
    (hc : Measurable c) (hr : Measurable r) : MeasurableSet {ω | x ω ∈ eBall (c ω) (r ω)} :=
  measurableSet_lt (measurable_euclideanDist hx hc) hr

/-- Membership in a random closed ball. -/
theorem measurableSet_mem_closedEBall {x c : Ω → Vec d} {r : Ω → ℝ} (hx : Measurable x)
    (hc : Measurable c) (hr : Measurable r) : MeasurableSet {ω | x ω ∈ closedEBall (c ω) (r ω)} :=
  measurableSet_le (measurable_euclideanDist hx hc) hr

/-- The graph of a random open ball. -/
theorem measurableSet_graph_eBall {c : Ω → Vec d} {r : Ω → ℝ} (hc : Measurable c)
    (hr : Measurable r) : MeasurableSet {q : Ω × Vec d | q.2 ∈ eBall (c q.1) (r q.1)} :=
  measurableSet_mem_eBall measurable_snd (hc.comp measurable_fst) (hr.comp measurable_fst)

/-- The graph of a random closed ball. -/
theorem measurableSet_graph_closedEBall {c : Ω → Vec d} {r : Ω → ℝ} (hc : Measurable c)
    (hr : Measurable r) : MeasurableSet {q : Ω × Vec d | q.2 ∈ closedEBall (c q.1) (r q.1)} :=
  measurableSet_mem_closedEBall measurable_snd (hc.comp measurable_fst) (hr.comp measurable_fst)

/-- The graph of a random annulus. -/
theorem measurableSet_graph_eAnnulus {c : Ω → Vec d} {a b : Ω → ℝ} (hc : Measurable c)
    (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {q : Ω × Vec d | q.2 ∈ eAnnulus (c q.1) (a q.1) (b q.1)} := by
  have h := measurable_euclideanDist (Ω := Ω × Vec d) measurable_snd (hc.comp measurable_fst)
  exact (measurableSet_lt (ha.comp measurable_fst) h).inter
    (measurableSet_lt h (hb.comp measurable_fst))

/-- The graph of the random annulus `A = {1.10 R < |x - x_*| < 1.60 R}` of p.clearing(i). -/
theorem measurableSet_graph_clearA {c : Ω → Vec d} {R : Ω → ℝ} (hc : Measurable c)
    (hR : Measurable R) : MeasurableSet {q : Ω × Vec d | q.2 ∈ clearA (c q.1) (R q.1)} :=
  measurableSet_graph_eAnnulus hc (measurable_const.mul hR) (measurable_const.mul hR)

/-- Two open Euclidean balls meet iff both radii are positive and the centres are closer than the
sum of the radii. -/
theorem eBall_inter_nonempty_iff (c c' : Vec d) (r r' : ℝ) :
    (eBall c r ∩ eBall c' r').Nonempty ↔
      0 < r ∧ 0 < r' ∧ vecEuclideanNorm (c - c') < r + r' := by
  constructor
  · rintro ⟨x, hx, hx'⟩
    have h1 : vecEuclideanNorm (x - c) < r := hx
    have h2 : vecEuclideanNorm (x - c') < r' := hx'
    refine ⟨(vecEuclideanNorm_nonneg _).trans_lt h1, (vecEuclideanNorm_nonneg _).trans_lt h2, ?_⟩
    have h3 := vecEuclideanNorm_add_le (c - x) (x - c')
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm c x] at h3
    exact h3.trans_lt (add_lt_add h1 h2)
  · rintro ⟨hr, hr', h⟩
    have hs : 0 < r + r' := add_pos hr hr'
    refine ⟨c + (r / (r + r')) • (c' - c), ?_, ?_⟩
    · change vecEuclideanNorm (c + (r / (r + r')) • (c' - c) - c) < r
      rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_pos (div_pos hr hs),
        vecEuclideanNorm_sub_comm c' c, div_mul_eq_mul_div, div_lt_iff₀ hs]
      exact mul_lt_mul_of_pos_left h hr
    · change vecEuclideanNorm (c + (r / (r + r')) • (c' - c) - c') < r'
      have e : c + (r / (r + r')) • (c' - c) - c' = (r' / (r + r')) • (c - c') := by
        have h1 : r' / (r + r') = 1 - r / (r + r') := by
          rw [eq_sub_iff_add_eq, ← add_div, add_comm r' r, div_self hs.ne']
        rw [h1]
        module
      rw [e, vecEuclideanNorm_smul, abs_of_pos (div_pos hr' hs), div_mul_eq_mul_div,
        div_lt_iff₀ hs]
      exact mul_lt_mul_of_pos_left h hr'

/-- The event that two random open balls meet. -/
theorem measurableSet_eBall_inter_nonempty {c c' : Ω → Vec d} {r r' : Ω → ℝ} (hc : Measurable c)
    (hr : Measurable r) (hc' : Measurable c') (hr' : Measurable r') :
    MeasurableSet {ω | (eBall (c ω) (r ω) ∩ eBall (c' ω) (r' ω)).Nonempty} := by
  simp only [eBall_inter_nonempty_iff]
  exact (measurableSet_lt measurable_const hr).inter ((measurableSet_lt measurable_const hr').inter
    (measurableSet_lt (measurable_euclideanDist hc hc') (hr.add hr')))

/-- The closure of an open Euclidean ball of positive radius is the closed ball. -/
theorem closure_eBall_of_pos (c : Vec d) {r : ℝ} (hr : 0 < r) :
    closure (eBall c r) = closedEBall c r := by
  have hcl : IsClosed (closedEBall c r) :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  refine Subset.antisymm (closure_minimal (fun x (hx : _ < r) => le_of_lt hx) hcl) fun x hx => ?_
  have hx' : vecEuclideanNorm (x - c) ≤ r := hx
  -- the points `c + t (x - c)`, `t < 1`, lie in the open ball and tend to `x`
  have hlim : Filter.Tendsto (fun t : ℝ => c + t • (x - c)) (nhdsWithin 1 (Iio 1)) (nhds x) := by
    have h : Continuous fun t : ℝ => c + t • (x - c) := by fun_prop
    have h1 := h.tendsto 1
    rw [one_smul, add_sub_cancel] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  change vecEuclideanNorm (c + t • (x - c) - c) < r
  rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_pos ht.1]
  calc t * vecEuclideanNorm (x - c) ≤ t * r := mul_le_mul_of_nonneg_left hx' ht.1.le
    _ < 1 * r := mul_lt_mul_of_pos_right ht.2 hr
    _ = r := one_mul r

/-- An open ball of nonpositive radius is empty. -/
theorem eBall_eq_empty_of_nonpos (c : Vec d) {r : ℝ} (hr : r ≤ 0) : eBall c r = ∅ :=
  eq_empty_of_forall_notMem fun _ hx =>
    (vecEuclideanNorm_nonneg _).not_gt (lt_of_lt_of_le hx hr)

/-- The closed unit ball is compact. -/
private theorem isCompact_closedEBall_zero_one :
    IsCompact (closedEBall (0 : Vec d) 1) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := 1)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h : vecEuclideanNorm (x - 0) ≤ 1 := hx
  rw [sub_zero] at h
  exact (norm_le_vecEuclideanNorm x).trans h

/-- A closed ball of nonnegative radius is the image of the closed unit ball. -/
private theorem exists_unit_point (c : Vec d) {r : ℝ} (hr : 0 ≤ r) {x : Vec d}
    (hx : x ∈ closedEBall c r) : ∃ u ∈ closedEBall (0 : Vec d) 1, c + r • u = x := by
  have hx' : vecEuclideanNorm (x - c) ≤ r := hx
  rcases hr.eq_or_lt with h0 | hpos
  · have he : x = c := sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp
      (le_antisymm (hx'.trans h0.symm.le) (vecEuclideanNorm_nonneg _)))
    refine ⟨0, ?_, by rw [smul_zero, add_zero, he]⟩
    change vecEuclideanNorm ((0 : Vec d) - 0) ≤ 1
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact zero_le_one
  · refine ⟨r⁻¹ • (x - c), ?_, by rw [smul_inv_smul₀ hpos.ne', add_sub_cancel]⟩
    change vecEuclideanNorm (r⁻¹ • (x - c) - 0) ≤ 1
    rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos,
      mul_one]
    exact hx'

private theorem image_unit_point (c : Vec d) {r : ℝ} (hr : 0 ≤ r) {u : Vec d}
    (hu : u ∈ closedEBall (0 : Vec d) 1) : c + r • u ∈ closedEBall c r := by
  change vecEuclideanNorm (c + r • u - c) ≤ r
  rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_nonneg hr]
  have h : vecEuclideanNorm (u - 0) ≤ 1 := hu
  rw [sub_zero] at h
  exact mul_le_of_le_one_right hr h

/-- The parameters for which the image of the unit ball is covered by a finite family of open balls
form an open set. -/
private theorem isOpen_cover_params (ι : Type*) [Finite ι] :
    IsOpen {p : (Vec d × ℝ) × (ι → Vec d × ℝ) |
      ∀ u ∈ closedEBall (0 : Vec d) 1, ∃ i, p.1.1 + p.1.2 • u ∈ eBall (p.2 i).1 (p.2 i).2} := by
  have : CompactSpace (closedEBall (0 : Vec d) 1) :=
    isCompact_iff_compactSpace.1 isCompact_closedEBall_zero_one
  let V : Set (((Vec d × ℝ) × (ι → Vec d × ℝ)) × closedEBall (0 : Vec d) 1) :=
    ⋃ i, {q | vecEuclideanNorm (q.1.1.1 + q.1.1.2 • q.2.val - (q.1.2 i).1) < (q.1.2 i).2}
  have hV : IsOpen V := by
    refine isOpen_iUnion fun i => isOpen_lt ?_ ?_
    · exact continuous_vecEuclideanNorm.comp (by fun_prop)
    · fun_prop
  have h : IsClosed (Prod.fst '' Vᶜ) := isClosedMap_fst_of_compactSpace _ hV.isClosed_compl
  convert h.isOpen_compl using 1
  ext p
  constructor
  · rintro hp ⟨q, hq, rfl⟩
    obtain ⟨i, hi⟩ := hp q.2.val q.2.2
    exact hq (mem_iUnion.2 ⟨i, hi⟩)
  · intro hp u hu
    by_contra hne
    refine hp ⟨(p, ⟨u, hu⟩), fun hV' => hne ?_, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hV'
    exact ⟨i, hi⟩

/-- The event that a random closed ball lies in the union of a listed family of open balls. -/
theorem measurableSet_closedEBall_subset {c : Ω → Vec d} {r : Ω → ℝ} (hc : Measurable c)
    (hr : Measurable r) {c' : ℕ → Ω → Vec d} {r' : ℕ → Ω → ℝ} (hc' : ∀ i, Measurable (c' i))
    (hr' : ∀ i, Measurable (r' i)) {S : Ω → Set ℕ} (hS : ∀ i, MeasurableSet {ω | i ∈ S ω}) :
    MeasurableSet {ω | closedEBall (c ω) (r ω) ⊆ ⋃ i ∈ S ω, eBall (c' i ω) (r' i ω)} := by
  let P : Finset ℕ → Set Ω := fun T => {ω | ∀ u ∈ closedEBall (0 : Vec d) 1,
    ∃ i : T, c ω + r ω • u ∈ eBall (c' i ω) (r' i ω)}
  have hP : ∀ T, MeasurableSet (P T) := by
    intro T
    have hm : Measurable fun ω => ((c ω, r ω), fun i : T => (c' i ω, r' i ω)) :=
      (hc.prodMk hr).prodMk (measurable_pi_iff.2 fun i => (hc' i).prodMk (hr' i))
    exact hm (isOpen_cover_params (d := d) T).measurableSet
  have hset : {ω | closedEBall (c ω) (r ω) ⊆ ⋃ i ∈ S ω, eBall (c' i ω) (r' i ω)} =
      {ω | r ω < 0} ∪ ({ω | 0 ≤ r ω} ∩
        ⋃ T : Finset ℕ, (⋂ i ∈ T, {ω | i ∈ S ω}) ∩ P T) := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion, mem_iInter]
    constructor
    · intro h
      rcases lt_or_ge (r ω) 0 with hneg | hr0
      · exact Or.inl hneg
      refine Or.inr ⟨hr0, ?_⟩
      have hcpt : IsCompact ((fun u => c ω + r ω • u) '' closedEBall (0 : Vec d) 1) :=
        isCompact_closedEBall_zero_one.image (by fun_prop)
      have hsub : (fun u => c ω + r ω • u) '' closedEBall (0 : Vec d) 1 ⊆
          ⋃ i : S ω, eBall (c' i ω) (r' i ω) := by
        rintro x ⟨u, hu, rfl⟩
        obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (h (image_unit_point (c ω) hr0 hu))
        exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩
      obtain ⟨T, hT⟩ := hcpt.elim_finite_subcover _
        (fun i : S ω => Foundations.ConstitutiveCore.isOpen_eBall (c' i ω) (r' i ω)) hsub
      refine ⟨T.image Subtype.val, fun i hi => ?_, fun u hu => ?_⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
        exact j.2
      · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 (hT (mem_image_of_mem _ hu))
        exact ⟨⟨j.1, Finset.mem_image_of_mem _ hj⟩, hx⟩
    · rintro (hneg | ⟨hr0, T, hTS, hcov⟩)
      · intro x hx
        exact absurd ((vecEuclideanNorm_nonneg _).trans hx) (not_le.2 hneg)
      · intro x hx
        obtain ⟨u, hu, rfl⟩ := exists_unit_point (c ω) hr0 hx
        obtain ⟨i, hi⟩ := hcov u hu
        exact mem_iUnion₂.2 ⟨i.1, hTS i.1 i.2, hi⟩
  rw [hset]
  refine (measurableSet_lt hr measurable_const).union
    ((measurableSet_le measurable_const hr).inter (MeasurableSet.iUnion fun T => ?_))
  exact (MeasurableSet.biInter T.countable_toSet fun i _ => hS i).inter (hP T)

/-- The event that a random open ball lies in the union of a listed family of open balls. -/
theorem measurableSet_eBall_subset {c : Ω → Vec d} {r : Ω → ℝ} (hc : Measurable c)
    (hr : Measurable r) {c' : ℕ → Ω → Vec d} {r' : ℕ → Ω → ℝ} (hc' : ∀ i, Measurable (c' i))
    (hr' : ∀ i, Measurable (r' i)) {S : Ω → Set ℕ} (hS : ∀ i, MeasurableSet {ω | i ∈ S ω}) :
    MeasurableSet {ω | eBall (c ω) (r ω) ⊆ ⋃ i ∈ S ω, eBall (c' i ω) (r' i ω)} := by
  have hset : {ω | eBall (c ω) (r ω) ⊆ ⋃ i ∈ S ω, eBall (c' i ω) (r' i ω)} =
      {ω | r ω ≤ 0} ∪ ⋂ q : ℚ, ⋂ (_ : 0 < (q : ℝ)), ⋂ (_ : (q : ℝ) < 1),
        {ω | closedEBall (c ω) (q * r ω) ⊆ ⋃ i ∈ S ω, eBall (c' i ω) (r' i ω)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_iInter]
    constructor
    · intro h
      rcases le_or_gt (r ω) 0 with hr0 | hr0
      · exact Or.inl hr0
      refine Or.inr fun q _ hq x hx => h ?_
      change vecEuclideanNorm (x - c ω) < r ω
      have h0 : vecEuclideanNorm (x - c ω) ≤ q * r ω := hx
      exact h0.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hq hr0)
    · rintro (hr0 | h) x hx
      · rw [eBall_eq_empty_of_nonpos _ hr0] at hx
        exact absurd hx (notMem_empty x)
      have hx' : vecEuclideanNorm (x - c ω) < r ω := hx
      have hr0 : 0 < r ω := (vecEuclideanNorm_nonneg _).trans_lt hx'
      obtain ⟨q, hq, hq1⟩ := exists_rat_btwn ((div_lt_one hr0).2 hx')
      have hq0 : (0 : ℝ) < q :=
        lt_of_le_of_lt (div_nonneg (vecEuclideanNorm_nonneg _) hr0.le) hq
      exact h q hq0 hq1 (show vecEuclideanNorm (x - c ω) ≤ q * r ω from
        ((div_lt_iff₀ hr0).1 hq).le)
  rw [hset]
  exact (measurableSet_le hr measurable_const).union (MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_closedEBall_subset hc (measurable_const.mul hr) hc' hr' hS)

end IsotropicDrift.Proofs.UpdateMeasGeometry

end
