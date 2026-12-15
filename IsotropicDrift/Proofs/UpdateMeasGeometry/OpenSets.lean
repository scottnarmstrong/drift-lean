/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMeasGeometry.Balls
public import IsotropicDrift.Proofs.UpdateMeasGeometry.Listing
import IsotropicDrift.Proofs.UpdateMeasGeometry.Chains
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure

/-!
# Random open sets listed by balls: graphs, closures, containment, components

`HasBallListing U` says that the random open set `U ω` is the union of countably many open
Euclidean balls with measurable centres, radii and membership events.  Every random open set of
`d.update` (`𝒲_i`, the obstacles, the holes and the components of these sets) is of this form
(Section 11).  For such sets the graph of the set and of its closure are measurable, as
are the containment and incidence events, and the connected components are again of this form.
-/

public section

open Set Function MeasureTheory PDE
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.UpdateMeasGeometry

variable {Ω Ω' X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  [MeasurableSpace Z] {d : ℕ}

/-- A random open set listed as a union of countably many random open balls. -/
@[expose] def HasBallListing (U : Ω → Set (Vec d)) : Prop :=
  ∃ (c : ℕ → Ω → Vec d) (r : ℕ → Ω → ℝ) (S : Ω → Set ℕ), (∀ i, Measurable (c i)) ∧
    (∀ i, Measurable (r i)) ∧ (∀ i, MeasurableSet {ω | i ∈ S ω}) ∧
    ∀ ω, U ω = ⋃ i ∈ S ω, eBall (c i ω) (r i ω)

namespace HasBallListing

variable {U V : Ω → Set (Vec d)}

/-- A listing of the balls by any countable index type. -/
theorem of_countable {ι : Type*} [Countable ι] (c : ι → Ω → Vec d) (r : ι → Ω → ℝ)
    (S : Ω → Set ι) (hc : ∀ i, Measurable (c i)) (hr : ∀ i, Measurable (r i))
    (hS : ∀ i, MeasurableSet {ω | i ∈ S ω})
    (hU : ∀ ω, U ω = ⋃ i ∈ S ω, eBall (c i ω) (r i ω)) : HasBallListing U := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ℕ → Option ι, Surjective e := exists_surjective_nat _
  let c' : Option ι → Ω → Vec d := fun o => Option.elim o (fun _ => 0) c
  let r' : Option ι → Ω → ℝ := fun o => Option.elim o (fun _ => 0) r
  let S' : Ω → Set (Option ι) := fun ω => some '' S ω
  have hc' : ∀ o, Measurable (c' o) := by
    intro o
    cases o with
    | none => exact measurable_const
    | some i => exact hc i
  have hr' : ∀ o, Measurable (r' o) := by
    intro o
    cases o with
    | none => exact measurable_const
    | some i => exact hr i
  have hS' : ∀ o, MeasurableSet {ω | o ∈ S' ω} := by
    intro o
    cases o with
    | none =>
      have : {ω | (none : Option ι) ∈ S' ω} = ∅ := by
        ext ω
        simp [S']
      rw [this]
      exact MeasurableSet.empty
    | some i =>
      have : {ω | some i ∈ S' ω} = {ω | i ∈ S ω} := by
        ext ω
        simp [S']
      rw [this]
      exact hS i
  refine ⟨fun n => c' (e n), fun n => r' (e n), fun ω => e ⁻¹' S' ω, fun n => hc' _,
    fun n => hr' _, fun n => hS' (e n), fun ω => ?_⟩
  rw [hU ω]
  refine Subset.antisymm (iUnion₂_subset fun i hi => ?_) (iUnion₂_subset fun n hn => ?_)
  · obtain ⟨n, hn⟩ := he (some i)
    refine subset_iUnion₂_of_subset n (show e n ∈ S' ω from hn ▸ mem_image_of_mem _ hi) ?_
    change eBall (c i ω) (r i ω) ⊆ eBall (c' (e n) ω) (r' (e n) ω)
    rw [hn]
    exact Subset.rfl
  · obtain ⟨i, hi, hin⟩ := (show e n ∈ S' ω from hn)
    refine subset_iUnion₂_of_subset i hi ?_
    change eBall (c' (e n) ω) (r' (e n) ω) ⊆ eBall (c i ω) (r i ω)
    rw [← hin]
    exact Subset.rfl

/-- Change of the parameter. -/
theorem comp (hU : HasBallListing U) {φ : Ω' → Ω} (hφ : Measurable φ) :
    HasBallListing (fun ω => U (φ ω)) := by
  obtain ⟨c, r, S, hc, hr, hS, h⟩ := hU
  exact ⟨fun i ω => c i (φ ω), fun i ω => r i (φ ω), fun ω => S (φ ω), fun i => (hc i).comp hφ,
    fun i => (hr i).comp hφ, fun i => hφ (hS i), fun ω => h (φ ω)⟩

/-- A random open ball. -/
theorem ball {c : Ω → Vec d} {r : Ω → ℝ} (hc : Measurable c) (hr : Measurable r) :
    HasBallListing (fun ω => eBall (c ω) (r ω)) :=
  of_countable (ι := Unit) (fun _ => c) (fun _ => r) (fun _ => univ) (fun _ => hc) (fun _ => hr)
    (fun _ => by simp) fun ω => by
      simp only [biUnion_univ, iUnion_const]

/-- A countable union. -/
theorem iUnion {κ : Type*} [Countable κ] {U : κ → Ω → Set (Vec d)}
    (hU : ∀ k, HasBallListing (U k)) : HasBallListing (fun ω => ⋃ k, U k ω) := by
  choose c r S hc hr hS h using hU
  refine of_countable (ι := κ × ℕ) (fun p => c p.1 p.2) (fun p => r p.1 p.2)
    (fun ω => {p | p.2 ∈ S p.1 ω}) (fun p => hc p.1 p.2) (fun p => hr p.1 p.2)
    (fun p => hS p.1 p.2) fun ω => ?_
  ext x
  simp only [h, mem_iUnion, mem_ofPred_eq, exists_prop, Prod.exists]

/-- The union of the balls attached to the members of a listed set. -/
theorem biUnion_ball {F : Ω → Set Z} (hF : HasMeasListing F) {c : Ω × Z → Vec d}
    {r : Ω × Z → ℝ} (hc : Measurable c) (hr : Measurable r) :
    HasBallListing (fun ω => ⋃ z ∈ F ω, eBall (c (ω, z)) (r (ω, z))) := by
  obtain ⟨ℓ, S, hℓ, hS, -, himg⟩ := hF
  refine ⟨fun i ω => c (ω, ℓ i ω), fun i ω => r (ω, ℓ i ω), S,
    fun i => hc.comp (measurable_id.prodMk (hℓ i)),
    fun i => hr.comp (measurable_id.prodMk (hℓ i)), hS, fun ω => ?_⟩
  change ⋃ z ∈ F ω, _ = _
  rw [← himg ω, biUnion_image]

/-- The union over a listed set of random open sets, each listed jointly in the parameter and the
index. -/
theorem biUnion {F : Ω → Set Z} (hF : HasMeasListing F) {U : Ω × Z → Set (Vec d)}
    (hU : HasBallListing U) : HasBallListing (fun ω => ⋃ z ∈ F ω, U (ω, z)) := by
  obtain ⟨ℓ, S, hℓ, hS, -, himg⟩ := hF
  obtain ⟨c, r, T, hc, hr, hT, h⟩ := hU
  have hm : ∀ i, Measurable fun ω => (ω, ℓ i ω) := fun i => measurable_id.prodMk (hℓ i)
  refine of_countable (ι := ℕ × ℕ) (fun p ω => c p.2 (ω, ℓ p.1 ω))
    (fun p ω => r p.2 (ω, ℓ p.1 ω)) (fun ω => {p | p.1 ∈ S ω ∧ p.2 ∈ T (ω, ℓ p.1 ω)})
    (fun p => (hc p.2).comp (hm p.1)) (fun p => (hr p.2).comp (hm p.1))
    (fun p => (hS p.1).inter (hm p.1 (hT p.2))) fun ω => ?_
  rw [← himg ω, biUnion_image]
  ext x
  simp only [h, mem_iUnion, mem_ofPred_eq, exists_prop, Prod.exists]
  exact ⟨fun ⟨i, hi, j, hj, hx⟩ => ⟨i, j, ⟨hi, hj⟩, hx⟩,
    fun ⟨i, j, ⟨hi, hj⟩, hx⟩ => ⟨i, hi, j, hj, hx⟩⟩

/-- A listed set is open. -/
theorem isOpen (hU : HasBallListing U) (ω : Ω) : IsOpen (U ω) := by
  obtain ⟨c, r, S, -, -, -, h⟩ := hU
  rw [h ω]
  exact isOpen_biUnion fun i _ => Foundations.ConstitutiveCore.isOpen_eBall _ _

/-- The graph of the random set. -/
theorem measurableSet_graph (hU : HasBallListing U) :
    MeasurableSet {q : Ω × Vec d | q.2 ∈ U q.1} := by
  obtain ⟨c, r, S, hc, hr, hS, h⟩ := hU
  have : {q : Ω × Vec d | q.2 ∈ U q.1} =
      ⋃ i, {q : Ω × Vec d | i ∈ S q.1} ∩ {q | q.2 ∈ eBall (c i q.1) (r i q.1)} := by
    ext q
    simp only [mem_ofPred_eq, h, mem_iUnion, mem_inter_iff, exists_prop]
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    (measurable_fst (hS i)).inter (measurableSet_graph_eBall (hc i) (hr i))

/-- Membership of a measurable point. -/
theorem measurableSet_mem (hU : HasBallListing U) {φ : X → Ω} {x : X → Vec d} (hφ : Measurable φ)
    (hx : Measurable x) : MeasurableSet {a | x a ∈ U (φ a)} :=
  (hφ.prodMk hx) hU.measurableSet_graph

/-- A random open set meets a random open ball. -/
theorem measurableSet_inter_eBall_nonempty (hU : HasBallListing U) {φ : X → Ω} {c : X → Vec d}
    {r : X → ℝ} (hφ : Measurable φ) (hc : Measurable c) (hr : Measurable r) :
    MeasurableSet {a | (U (φ a) ∩ eBall (c a) (r a)).Nonempty} := by
  obtain ⟨c', r', S, hc', hr', hS, h⟩ := hU
  have : {a | (U (φ a) ∩ eBall (c a) (r a)).Nonempty} =
      ⋃ i, {a | i ∈ S (φ a)} ∩
        {a | (eBall (c' i (φ a)) (r' i (φ a)) ∩ eBall (c a) (r a)).Nonempty} := by
    ext a
    simp only [mem_ofPred_eq, h, iUnion_inter, nonempty_iUnion, mem_iUnion, mem_inter_iff,
      exists_prop]
  rw [this]
  exact MeasurableSet.iUnion fun i => (hφ (hS i)).inter
    (measurableSet_eBall_inter_nonempty ((hc' i).comp hφ) ((hr' i).comp hφ) hc hr)

/-- Two random open sets meet. -/
theorem measurableSet_inter_nonempty (hU : HasBallListing U) (hV : HasBallListing V) :
    MeasurableSet {ω | (U ω ∩ V ω).Nonempty} := by
  obtain ⟨c, r, S, hc, hr, hS, h⟩ := hV
  have : {ω | (U ω ∩ V ω).Nonempty} =
      ⋃ i, {ω | i ∈ S ω} ∩ {ω | (U ω ∩ eBall (c i ω) (r i ω)).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, h, inter_iUnion, nonempty_iUnion, mem_iUnion, mem_inter_iff,
      exists_prop]
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    (hS i).inter (hU.measurableSet_inter_eBall_nonempty measurable_id (hc i) (hr i))

/-- A random closed ball lies in the random open set. -/
theorem measurableSet_closedEBall_subset (hU : HasBallListing U) {φ : X → Ω} {c : X → Vec d}
    {r : X → ℝ} (hφ : Measurable φ) (hc : Measurable c) (hr : Measurable r) :
    MeasurableSet {a | closedEBall (c a) (r a) ⊆ U (φ a)} := by
  obtain ⟨c', r', S, hc', hr', hS, h⟩ := hU
  have := UpdateMeasGeometry.measurableSet_closedEBall_subset hc hr
    (c' := fun i a => c' i (φ a)) (r' := fun i a => r' i (φ a)) (S := fun a => S (φ a))
    (fun i => (hc' i).comp hφ) (fun i => (hr' i).comp hφ) (fun i => hφ (hS i))
  simpa only [h] using this

/-- A random open ball lies in the random open set. -/
theorem measurableSet_eBall_subset (hU : HasBallListing U) {φ : X → Ω} {c : X → Vec d}
    {r : X → ℝ} (hφ : Measurable φ) (hc : Measurable c) (hr : Measurable r) :
    MeasurableSet {a | eBall (c a) (r a) ⊆ U (φ a)} := by
  obtain ⟨c', r', S, hc', hr', hS, h⟩ := hU
  have := UpdateMeasGeometry.measurableSet_eBall_subset hc hr
    (c' := fun i a => c' i (φ a)) (r' := fun i a => r' i (φ a)) (S := fun a => S (φ a))
    (fun i => (hc' i).comp hφ) (fun i => (hr' i).comp hφ) (fun i => hφ (hS i))
  simpa only [h] using this

/-- Inclusion between two random open sets. -/
theorem measurableSet_subset (hU : HasBallListing U) (hV : HasBallListing V) :
    MeasurableSet {ω | U ω ⊆ V ω} := by
  obtain ⟨c, r, S, hc, hr, hS, h⟩ := hU
  have : {ω | U ω ⊆ V ω} =
      ⋂ i, {ω | i ∈ S ω}ᶜ ∪ {ω | eBall (c i ω) (r i ω) ⊆ V ω} := by
    ext ω
    simp only [mem_ofPred_eq, h, iUnion₂_subset_iff, mem_iInter, mem_union, mem_compl_iff,
      imp_iff_not_or]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    (hS i).compl.union (hV.measurableSet_eBall_subset measurable_id (hc i) (hr i))

/-- Equality of two random open sets. -/
theorem measurableSet_eq (hU : HasBallListing U) (hV : HasBallListing V) :
    MeasurableSet {ω | U ω = V ω} := by
  have : {ω | U ω = V ω} = {ω | U ω ⊆ V ω} ∩ {ω | V ω ⊆ U ω} := by
    ext ω
    exact Subset.antisymm_iff
  rw [this]
  exact (hU.measurableSet_subset hV).inter (hV.measurableSet_subset hU)

/-- The graph of the closure of the random set. -/
theorem measurableSet_graph_closure (hU : HasBallListing U) :
    MeasurableSet {q : Ω × Vec d | q.2 ∈ closure (U q.1)} := by
  have : {q : Ω × Vec d | q.2 ∈ closure (U q.1)} =
      ⋂ k : ℕ, {q | (U q.1 ∩ eBall q.2 (1 / (k + 1 : ℝ))).Nonempty} := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h k
      have hk : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      obtain ⟨z, hz1, hz2⟩ := _root_.mem_closure_iff.1 h _
        (Foundations.ConstitutiveCore.isOpen_eBall q.2 (1 / (k + 1 : ℝ)))
        (show vecEuclideanNorm (q.2 - q.2) < _ by
          rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
          exact hk)
      exact ⟨z, hz2, hz1⟩
    · intro h
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨z, hz, hz'⟩ := h k
      refine ⟨z, hz, ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact ((norm_le_vecEuclideanNorm _).trans_lt hz').trans hk
  rw [this]
  exact MeasurableSet.iInter fun k =>
    hU.measurableSet_inter_eBall_nonempty measurable_fst measurable_snd measurable_const

/-- The connected component of a measurable point in the random open set. -/
theorem component (hU : HasBallListing U) {y : Ω → Vec d} (hy : Measurable y) :
    HasBallListing (fun ω => connectedComponentIn (U ω) (y ω)) := by
  obtain ⟨c, r, S, hc, hr, hS, h⟩ := hU
  let B : Ω → ℕ → Set (Vec d) := fun ω i => eBall (c i ω) (r i ω)
  have hreach : ∀ n j, MeasurableSet {ω | j ∈ chainReach (B ω) (S ω) (y ω) n} := by
    intro n
    induction n with
    | zero => exact fun j => (hS j).inter (measurableSet_mem_eBall hy (hc j) (hr j))
    | succ n ih =>
      intro j
      have : {ω | j ∈ chainReach (B ω) (S ω) (y ω) (n + 1)} =
          {ω | j ∈ chainReach (B ω) (S ω) (y ω) n} ∪ ({ω | j ∈ S ω} ∩
            ⋃ k, {ω | k ∈ chainReach (B ω) (S ω) (y ω) n} ∩ {ω | (B ω k ∩ B ω j).Nonempty}) := by
        ext ω
        simp only [chainReach, mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion]
      rw [this]
      exact (ih j).union ((hS j).inter (MeasurableSet.iUnion fun k => (ih k).inter
        (measurableSet_eBall_inter_nonempty (hc k) (hr k) (hc j) (hr j))))
  refine ⟨c, r, fun ω => ⋃ n, chainReach (B ω) (S ω) (y ω) n, hc, hr, fun j => ?_, fun ω => ?_⟩
  · have : {ω | j ∈ ⋃ n, chainReach (B ω) (S ω) (y ω) n} =
        ⋃ n, {ω | j ∈ chainReach (B ω) (S ω) (y ω) n} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
    rw [this]
    exact MeasurableSet.iUnion fun n => hreach n j
  · change connectedComponentIn (U ω) (y ω) = _
    rw [h ω]
    refine connectedComponentIn_biUnion_eq (B := B ω)
      (fun i _ => Foundations.ConstitutiveCore.isOpen_eBall _ _) (fun i _ => ?_) (y ω)
    change IsPreconnected (eBall (c i ω) (r i ω))
    rcases le_or_gt (r i ω) 0 with hr0 | hr0
    · rw [eBall_eq_empty_of_nonpos _ hr0]
      exact isPreconnected_empty
    · exact Foundations.ConstitutiveCore.isPreconnected_eBall _ hr0

/-- The graph of the components: the set of `(ω, y, x)` with `x` in the component of `y`. -/
theorem measurableSet_graph_component (hU : HasBallListing U) :
    MeasurableSet {q : (Ω × Vec d) × Vec d | q.2 ∈ connectedComponentIn (U q.1.1) q.1.2} :=
  ((hU.comp (φ := Prod.fst (β := Vec d)) measurable_fst).component measurable_snd).measurableSet_graph

end HasBallListing

end IsotropicDrift.Proofs.UpdateMeasGeometry

end
