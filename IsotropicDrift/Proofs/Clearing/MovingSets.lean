/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Proofs.Clearing.LabelEnumeration
import IsotropicDrift.Proofs.Clearing.Localization
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Borel tests for compact windows and moving obstacle exteriors -/

public section

open PDE Set MeasureTheory TopologicalSpace
open scoped Topology

namespace IsotropicDrift.Construction

/-- Positivity on a fixed compact test set is a Borel condition for a
continuous spatial function with Borel dependence at fixed points. -/
theorem measurableSet_forall_pos_on_compact {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y]
    {Q : Set Y} (hQ : IsCompact Q) {f : X → Y → ℝ}
    (hc : ∀ x, Continuous (f x)) (hm : ∀ y, Measurable fun x => f x y) :
    MeasurableSet {x | ∀ y ∈ Q, 0 < f x y} := by
  classical
  by_cases hQ₀ : Q = ∅
  · simp [hQ₀]
  have hQn := Set.nonempty_iff_ne_empty.mpr hQ₀
  obtain ⟨S, hSc, hSQ, hQS⟩ := exists_countable_dense_subset Q
  have he : {x | ∀ y ∈ Q, 0 < f x y} =
      ⋃ i : ℕ, ⋂ y : S, {x | (1 / ((i : ℝ) + 1)) ≤ f x y.val} := by
    ext x
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨y, hy, hmin⟩ := hQ.exists_isMinOn hQn (hc x).continuousOn
      have hypos := hx y hy
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt hypos
      exact ⟨i, fun z => hi.le.trans (hmin (hSQ z.property))⟩
    · rintro ⟨i, hi⟩ y hy
      have hclosed : IsClosed {z | (1 / ((i : ℝ) + 1)) ≤ f x z} := isClosed_le continuous_const (hc x)
      have hh := closure_minimal (show S ⊆ {z | (1 / ((i : ℝ) + 1)) ≤ f x z}
        from fun z hz => hi ⟨z, hz⟩) hclosed (hQS hy)
      exact (by positivity : 0 < 1 / ((i : ℝ) + 1)).trans_le hh
  rw [he]
  let : Countable S := hSc.to_subtype
  exact MeasurableSet.iUnion fun i => MeasurableSet.iInter fun y =>
    measurableSet_le measurable_const (hm y.val)

private theorem measurableSet_read_none {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Unit ⊕ Y} (hf : Measurable f) : MeasurableSet {x | f x = .inl ()} := by
  change MeasurableSet (f ⁻¹' {Sum.inl ()})
  apply hf
  rw [measurableSet_sum_iff]
  constructor
  · rw [show Sum.inl ⁻¹' ({Sum.inl ()} : Set (Unit ⊕ Y)) = univ by ext u; cases u; simp]
    exact MeasurableSet.univ
  · rw [show Sum.inr ⁻¹' ({Sum.inl ()} : Set (Unit ⊕ Y)) = ∅ by ext y; simp]
    exact MeasurableSet.empty

/-- The locally finite closed obstacle has a jointly Borel incidence test
and a Borel inclusion test for every fixed compact window. -/
theorem clearing_moving_exterior_measurable {X : Type*} [MeasurableSpace X] {d : ℕ}
    (Bs : X → Set (Label d)) (hBs : Measurable[inferInstance, ballsSigma] Bs)
    (hloc : ∀ x, LocallyFinite (fun β : Bs x => eBall β.val.center β.val.radius))
    (hpos : ∀ x β, β ∈ Bs x → 0 < β.radius) :
    MeasurableSet {a : X × Vec d | a.2 ∈ (obstacleSet (Bs a.1))ᶜ} ∧
    ∀ Q : Set (Vec d), IsCompact Q → MeasurableSet {x | Q ⊆ (obstacleSet (Bs x))ᶜ} := by
  obtain ⟨r, hr, hcover⟩ := exists_measurable_clearing_labels d
  let G (i : ℕ × ℕ) (x : X) := r i.1 i.2 (Bs x)
  let c (i : ℕ × ℕ) (x : X) : Vec d := (G i x).elim (fun _ => 0) Prod.fst
  let b (i : ℕ × ℕ) (x : X) : ℝ := (G i x).elim (fun _ => 0) (fun a => a.2.1)
  have hG (i : ℕ × ℕ) : Measurable (G i) := (hr i.1 i.2).comp hBs
  have hc (i : ℕ × ℕ) : Measurable (c i) :=
    (measurable_const.sumElim measurable_fst).comp (hG i)
  have hb (i : ℕ × ℕ) : Measurable (b i) :=
    (measurable_const.sumElim measurable_snd.fst).comp (hG i)
  have hblank (i : ℕ × ℕ) : MeasurableSet {x | G i x = .inl ()} := measurableSet_read_none (hG i)
  have hlabel (x : X) (i : ℕ × ℕ) (a : Vec d × ℝ × ℕ) (h : G i x = .inr a) :
      ∃ β ∈ Bs x, Label.toTuple β = a := by
    have hh : a ∈ {a | ∃ l, r i.1 l (Bs x) = .inr a} := ⟨i.2, h⟩
    rw [hcover _ (hloc x) (hpos x) i.1] at hh
    exact hh.1
  have hex (x : X) (β : Label d) (hβ : β ∈ Bs x) :
      ∃ i, G i x = .inr (Label.toTuple β) := by
    obtain ⟨m, hm⟩ := exists_nat_ge ‖β.center‖
    have hh : Label.toTuple β ∈ (Label.toTuple '' Bs x) ∩ {a | ‖a.1‖ ≤ (m : ℝ)} :=
      ⟨mem_image_of_mem _ hβ, hm⟩
    rw [← hcover _ (hloc x) (hpos x) m] at hh
    obtain ⟨j, hj⟩ := hh
    exact ⟨(m, j), hj⟩
  have hpoint (x : X) (y : Vec d) :
      y ∈ (obstacleSet (Bs x))ᶜ ↔ ∀ i, G i x = .inl () ∨ b i x < vecEuclideanNorm (y - c i x) := by
    rw [obstacleSet_eq_iUnion_closedBall (hloc x) (hpos x)]
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · intro h i
      cases hg : G i x with
      | inl v =>
        cases v
        exact Or.inl rfl
      | inr a =>
        obtain ⟨β, hβ, rfl⟩ := hlabel x i a hg
        right
        have hno := h ⟨β, hβ⟩
        rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (hpos x β hβ).le, not_le] at hno
        simpa [b, c, hg, Label.toTuple] using hno
    · intro h β
      obtain ⟨i, hi⟩ := hex x β.val β.property
      rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (hpos x β.val β.property).le, not_le]
      have h' := (h i).resolve_left (by rw [hi]; simp)
      simpa [b, c, hi, Label.toTuple] using h'
  constructor
  · have he :
        {a : X × Vec d | a.2 ∈ (obstacleSet (Bs a.1))ᶜ} =
        ⋂ i : ℕ × ℕ, (Prod.fst ⁻¹' {x | G i x = .inl ()}) ∪
          {a : X × Vec d | b i a.1 < vecEuclideanNorm (a.2 - c i a.1)} := by
      ext a
      simpa only [mem_iInter, mem_union, mem_preimage, mem_ofPred_eq] using hpoint a.1 a.2
    rw [he]
    exact MeasurableSet.iInter fun i => (measurable_fst (hblank i)).union
      (measurableSet_lt ((hb i).comp measurable_fst)
        (continuous_vecEuclideanNorm.measurable.comp (measurable_snd.sub ((hc i).comp measurable_fst))))
  · intro Q hQ
    have he : {x | Q ⊆ (obstacleSet (Bs x))ᶜ} =
        ⋂ i : ℕ × ℕ, {x | G i x = .inl ()} ∪ {x | ∀ y ∈ Q, 0 < vecEuclideanNorm (y - c i x) - b i x} := by
      ext x
      simp only [Set.subset_def, mem_iInter, mem_union, mem_ofPred_eq, sub_pos]
      constructor
      · intro h i
        by_cases hi : G i x = .inl ()
        · exact Or.inl hi
        · exact Or.inr fun y hy => ((hpoint x y).mp (h y hy) i).resolve_left hi
      · intro h y hy
        exact (hpoint x y).mpr fun i => (h i).imp_right fun hh => hh y hy
    rw [he]
    refine MeasurableSet.iInter fun i => (hblank i).union
      (measurableSet_forall_pos_on_compact hQ (fun x => ?_) (fun y => ?_))
    · exact (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)).sub continuous_const
    · exact (continuous_vecEuclideanNorm.measurable.comp (measurable_const.sub (hc i))).sub (hb i)

end IsotropicDrift.Construction
