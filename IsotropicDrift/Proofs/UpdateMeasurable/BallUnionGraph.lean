/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import PDEFoundation.Ambient.EuclideanNorm
import Mathlib.Topology.Instances.Rat
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The union of the balls of a random configuration has a measurable graph

For a random configuration `F : Ω → Set Z` of marks (labels, labelled balls) which is measurable
for the configuration σ-algebra `configSigma Z`, and Borel centre and radius functions
`c : Z → ℝ^d`, `s : Z → ℝ`, the set
`{(ω, x) | ∃ z ∈ F ω, |x - c z| < s z}` is measurable.  This is the hypothesis `K ω` with
measurable graph of the random-domain Dirichlet solves of `Foundations/MeasFields`, and the
indicator of the random obstacle in the cut-offs.  No enumeration of the configuration is used:
a point lies in the union iff some rational ball `B_q(y)` with
`B_q(y) ⊆ B_{s z}(c z)` is contained in a ball of the configuration, and this is a countable
union of events `(F ω ∩ E_{y,q}).Nonempty` with `E_{y,q}` a measurable set of marks.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Proofs.UpdateMeasurable

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Counting the points of a configuration in a measurable set of marks is `configSigma`-measurable. -/
theorem measurable_encard_configSigma {E : Set Z} (hE : MeasurableSet E) :
    @Measurable (Set Z) ℕ∞ (configSigma Z) _ (fun C => (C ∩ E).encard) :=
  Measurable.of_comap_le (le_iSup₂_of_le E hE le_rfl)

/-- A configuration meets a measurable set of marks on a `configSigma`-measurable event. -/
theorem measurableSet_inter_nonempty {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Set Z}
    (hF : Measurable[_, configSigma Z] F) {E : Set Z} (hE : MeasurableSet E) :
    MeasurableSet {ω | (F ω ∩ E).Nonempty} := by
  have h : Measurable fun ω => (F ω ∩ E).encard := (measurable_encard_configSigma hE).comp hF
  have : {ω | (F ω ∩ E).Nonempty} = (fun ω => (F ω ∩ E).encard) ⁻¹' {0}ᶜ := by
    ext ω
    simp [Set.nonempty_iff_ne_empty, ← Set.encard_eq_zero]
  rw [this]
  exact (h (measurableSet_singleton 0)).compl

/-- The rational points of `ℝ^d` are dense for the Euclidean norm. -/
private theorem exists_rat_point_near (x : Vec d) {q : ℝ} (hq : 0 < q) :
    ∃ y : Fin d → ℚ, vecEuclideanNorm (x - fun i => (y i : ℝ)) < q := by
  have hdense : DenseRange (fun y : Fin d → ℚ => fun i => (y i : ℝ)) :=
    DenseRange.piMap (fun _ : Fin d => Rat.denseRange_cast (𝕜 := ℝ))
  have hopen : IsOpen {y : Vec d | vecEuclideanNorm (x - y) < q} :=
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_const.sub continuous_id))
      continuous_const
  have hx : x ∈ {y : Vec d | vecEuclideanNorm (x - y) < q} := by
    show vecEuclideanNorm (x - x) < q
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hq
  obtain ⟨y, hy⟩ := hdense.exists_mem_open hopen ⟨x, hx⟩
  exact ⟨y, hy⟩

/-- **The union of the balls of a random configuration has a measurable graph.** -/
theorem measurableSet_graph_ballUnion {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Set Z}
    (hF : Measurable[_, configSigma Z] F) {c : Z → Vec d} {s : Z → ℝ} (hc : Measurable c)
    (hs : Measurable s) :
    MeasurableSet {q : Ω × Vec d | ∃ z ∈ F q.1, vecEuclideanNorm (q.2 - c z) < s z} := by
  -- the measurable sets of marks `E_{y,r}` of balls containing the rational ball `B_r(y)`
  let E : (Fin d → ℚ) × ℚ → Set Z := fun yr =>
    {z | vecEuclideanNorm ((fun i => (yr.1 i : ℝ)) - c z) + 2 * (yr.2 : ℝ) < s z}
  have hE : ∀ yr, MeasurableSet (E yr) := fun yr => by
    refine measurableSet_lt ?_ hs
    exact (continuous_vecEuclideanNorm.measurable.comp
      (measurable_const.sub hc)).add_const _
  have hset : {q : Ω × Vec d | ∃ z ∈ F q.1, vecEuclideanNorm (q.2 - c z) < s z} =
      ⋃ yr : (Fin d → ℚ) × ℚ,
        (Prod.fst ⁻¹' {ω | (F ω ∩ E yr).Nonempty}) ∩
          (Prod.snd ⁻¹' {x | vecEuclideanNorm (x - fun i => (yr.1 i : ℝ)) < (yr.2 : ℝ)}) := by
    ext ⟨ω, x⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨z, hz, hxz⟩
      obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < (s z - vecEuclideanNorm (x - c z)) / 4
        by linarith only [hxz])
      obtain ⟨y, hy⟩ := exists_rat_point_near x hr0
      have hyz : vecEuclideanNorm ((fun i => (y i : ℝ)) - c z) ≤
          vecEuclideanNorm ((fun i => (y i : ℝ)) - x) + vecEuclideanNorm (x - c z) := by
        have := vecEuclideanNorm_add_le ((fun i => (y i : ℝ)) - x) (x - c z)
        rwa [sub_add_sub_cancel] at this
      have hyx : vecEuclideanNorm ((fun i => (y i : ℝ)) - x) < r := by
        rwa [vecEuclideanNorm_sub_comm]
      refine ⟨(y, r), ⟨z, hz, ?_⟩, ?_⟩
      · change vecEuclideanNorm ((fun i => (y i : ℝ)) - c z) + 2 * (r : ℝ) < s z
        linarith only [hyz, hyx, hr, hxz]
      · exact hy
    · rintro ⟨⟨y, r⟩, ⟨z, hz, hzE⟩, hxy⟩
      refine ⟨z, hz, ?_⟩
      change vecEuclideanNorm ((fun i => (y i : ℝ)) - c z) + 2 * (r : ℝ) < s z at hzE
      have h1 := vecEuclideanNorm_add_le (x - fun i => (y i : ℝ)) ((fun i => (y i : ℝ)) - c z)
      rw [sub_add_sub_cancel] at h1
      have hr : (0 : ℝ) < r := lt_of_le_of_lt (vecEuclideanNorm_nonneg _) hxy
      linarith only [h1, hxy, hzE, hr]
  rw [hset]
  refine MeasurableSet.iUnion fun yr => ?_
  refine (measurable_fst (measurableSet_inter_nonempty hF (hE yr))).inter ?_
  exact measurable_snd (measurableSet_lt (continuous_vecEuclideanNorm.measurable.comp
    (measurable_id.sub measurable_const)) measurable_const)

end IsotropicDrift.Proofs.UpdateMeasurable

end
