/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GraphNodesB.s_holes_projection
public import IsotropicDrift.Proofs.GraphNodes.s_holes_measurability
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Graph node `s.holes#measurability`: first-order functions of marked tuples

Section 7: "Balls carry their labels as marks. On each Borel set of families on which
the number and generations of the members meeting a bounded window are fixed, their marked
tuples, in lexicographic order, are Borel in the vague topology; a function of these tuples given
by a first-order formula over the reals is then Borel, its preimages of rational boxes being
semialgebraic by the Tarski–Seidenberg theorem."

First-order formulas over the ordered field of reals, with real parameters, are
`GraphNodeBFormula`; their solution sets are semialgebraic
(`graphNodeB_semialg_formula`, the Tarski–Seidenberg theorem).  A function whose graph is
defined by a formula has semialgebraic preimages of rational boxes and is Borel
(`graphNodeB_measurable_of_formula`).  `graphNodeB_s_holes_measurability` is the node for
families of labels; "Borel in the vague topology" is the counting `σ`-algebra
`Construction.configSigma`.
-/

public section

open MeasureTheory Set MvPolynomial

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction IsotropicDrift.GraphNodes

/-- First-order formulas over the ordered field of real numbers with real parameters, in `n` free
variables.  The quantifier binds the first variable. -/
inductive GraphNodeBFormula : ℕ → Type
  | pos {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : GraphNodeBFormula n
  | not {n : ℕ} (φ : GraphNodeBFormula n) : GraphNodeBFormula n
  | and {n : ℕ} (φ ψ : GraphNodeBFormula n) : GraphNodeBFormula n
  | ex {n : ℕ} (φ : GraphNodeBFormula (n + 1)) : GraphNodeBFormula n

/-- Satisfaction of a formula. -/
@[expose] def GraphNodeBFormula.Holds : {n : ℕ} → GraphNodeBFormula n → (Fin n → ℝ) → Prop
  | _, .pos P, x => 0 < eval x P
  | _, .not φ, x => ¬φ.Holds x
  | _, .and φ ψ, x => φ.Holds x ∧ ψ.Holds x
  | _, .ex φ, x => ∃ t : ℝ, φ.Holds (Fin.cons t x)

/-- **Tarski–Seidenberg**: the solution set of a first-order formula is semialgebraic. -/
theorem graphNodeB_semialg_formula {n : ℕ} (φ : GraphNodeBFormula n) :
    {x : Fin n → ℝ | φ.Holds x} ∈ graphNodeBSemialg n := by
  induction φ with
  | pos P => exact graphNodeB_semialg_pos P
  | not φ ih => exact graphNodeB_semialg_compl ih
  | and φ ψ ih₁ ih₂ => exact graphNodeB_semialg_inter ih₁ ih₂
  | ex φ ih => exact graphNodeB_semialg_projection ih

/-- The point of `ℝ^{n+k}` with first `k` coordinates `y` followed by `x`. -/
@[expose] def graphNodeBAppend {n : ℕ} :
    (k : ℕ) → (Fin k → ℝ) → (Fin n → ℝ) → Fin (n + k) → ℝ
  | 0, _, x => x
  | k + 1, y, x => Fin.cons (y 0) (graphNodeBAppend k (Fin.tail y) x)

theorem graphNodeB_append_left {n k : ℕ} (y : Fin k → ℝ) (x : Fin n → ℝ) (i : Fin k) :
    graphNodeBAppend k y x ⟨i.val, by omega⟩ = y i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (Fin.tail y) j

/-- Projection of a block of coordinates preserves semialgebraic sets. -/
theorem graphNodeB_semialg_projection_block {n k : ℕ} {S : Set (Fin (n + k) → ℝ)}
    (hS : S ∈ graphNodeBSemialg (n + k)) :
    {x : Fin n → ℝ | ∃ y : Fin k → ℝ, graphNodeBAppend k y x ∈ S} ∈ graphNodeBSemialg n := by
  induction k with
  | zero =>
    have h : {x : Fin n → ℝ | ∃ y : Fin 0 → ℝ, graphNodeBAppend 0 y x ∈ S} = S := by
      ext x
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun i => i.elim0, h⟩⟩
    rw [h]
    exact hS
  | succ k ih =>
    have h := ih (graphNodeB_semialg_projection (n := n + k) hS)
    have e : {x : Fin n → ℝ | ∃ y : Fin (k + 1) → ℝ, graphNodeBAppend (k + 1) y x ∈ S} =
        {x : Fin n → ℝ | ∃ y : Fin k → ℝ, graphNodeBAppend k y x ∈
          {z : Fin (n + k) → ℝ | ∃ t : ℝ, (Fin.cons t z : Fin (n + k + 1) → ℝ) ∈ S}} := by
      ext x
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨Fin.tail y, y 0, hy⟩
      · rintro ⟨y, t, ht⟩
        refine ⟨Fin.cons t y, ?_⟩
        change (Fin.cons ((Fin.cons t y : Fin (k + 1) → ℝ) 0)
          (graphNodeBAppend k (Fin.tail (Fin.cons t y : Fin (k + 1) → ℝ)) x) :
            Fin (n + k + 1) → ℝ) ∈ S
        rwa [Fin.cons_zero, Fin.tail_cons]
    rw [e]
    exact h

/-- For a function whose graph is defined by a formula on `D`, the part of `D` mapped into a set
cut out coordinatewise by semialgebraic conditions is the trace of a semialgebraic set. -/
private theorem graphNodeB_preimage_semialg {n k : ℕ} (φ : GraphNodeBFormula (n + k))
    (D : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → Fin k → ℝ)
    (hF : ∀ x ∈ D, ∀ y, φ.Holds (graphNodeBAppend k y x) ↔ y = F x)
    {B : Set (Fin (n + k) → ℝ)} (hB : B ∈ graphNodeBSemialg (n + k)) (T : Set (Fin k → ℝ))
    (hBT : ∀ x y, graphNodeBAppend k y x ∈ B ↔ y ∈ T) :
    ∃ S ∈ graphNodeBSemialg n, D ∩ F ⁻¹' T = D ∩ S := by
  refine ⟨_, graphNodeB_semialg_projection_block
    (graphNodeB_semialg_inter (graphNodeB_semialg_formula φ) hB), ?_⟩
  ext x
  refine and_congr_right fun hx => ⟨fun h => ?_, ?_⟩
  · exact ⟨F x, (hF x hx _).mpr rfl, (hBT x _).mpr h⟩
  · rintro ⟨y, hy, hyB⟩
    have e : y = F x := (hF x hx y).mp hy
    change F x ∈ T
    rw [← e]
    exact (hBT x y).mp hyB

private theorem graphNodeB_semialg_lt_coord {m : ℕ} (c : ℝ) (j : Fin m) :
    {z : Fin m → ℝ | c < z j} ∈ graphNodeBSemialg m := by
  have h := graphNodeB_semialg_pos (X j - C c : MvPolynomial (Fin m) ℝ)
  simpa only [map_sub, eval_X, eval_C, sub_pos] using h

private theorem graphNodeB_semialg_coord_lt {m : ℕ} (c : ℝ) (j : Fin m) :
    {z : Fin m → ℝ | z j < c} ∈ graphNodeBSemialg m := by
  have h := graphNodeB_semialg_pos (C c - X j : MvPolynomial (Fin m) ℝ)
  simpa only [map_sub, eval_X, eval_C, sub_pos] using h

/-- **Preimages of boxes are semialgebraic** (Section 7). -/
theorem graphNodeB_preimage_box_semialg {n k : ℕ} (φ : GraphNodeBFormula (n + k))
    (D : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → Fin k → ℝ)
    (hF : ∀ x ∈ D, ∀ y, φ.Holds (graphNodeBAppend k y x) ↔ y = F x) (a b : Fin k → ℝ) :
    ∃ S ∈ graphNodeBSemialg n,
      D ∩ F ⁻¹' (univ.pi fun i => Ioo (a i) (b i)) = D ∩ S := by
  let B : Set (Fin (n + k) → ℝ) := ⋂ i : Fin k,
    {z | a i < z (⟨i.val, by omega⟩ : Fin (n + k))} ∩
      {z | z (⟨i.val, by omega⟩ : Fin (n + k)) < b i}
  have hB : B ∈ graphNodeBSemialg (n + k) := by
    have h : B = ⋂ i ∈ (Finset.univ : Finset (Fin k)),
        {z : Fin (n + k) → ℝ | a i < z (⟨i.val, by omega⟩ : Fin (n + k))} ∩
          {z | z (⟨i.val, by omega⟩ : Fin (n + k)) < b i} := by
      simp only [B, Finset.mem_univ, iInter_true]
    rw [h]
    exact (graphNodeB_semialg_isSetAlgebra (n + k)).biInter_mem _ fun i _ =>
      graphNodeB_semialg_inter (graphNodeB_semialg_lt_coord _ _)
        (graphNodeB_semialg_coord_lt _ _)
  refine graphNodeB_preimage_semialg φ D F hF hB (univ.pi fun i => Ioo (a i) (b i))
    fun x y => ?_
  simp only [B, mem_iInter, mem_inter_iff, mem_ofPred_eq, graphNodeB_append_left,
    mem_univ_pi, mem_Ioo]

/-- Semialgebraic sets are Borel. -/
theorem graphNodeB_measurableSet_semialg {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : S ∈ graphNodeBSemialg n) : MeasurableSet S := by
  refine generateSetAlgebra_induction (motive := fun s _ => MeasurableSet s)
    (fun s hs => ?_) MeasurableSet.empty (fun _ _ ih => ih.compl)
    (fun _ _ _ _ ihs iht => ihs.union iht) hS
  obtain ⟨P, rfl⟩ := hs
  exact (isOpen_lt continuous_const (MvPolynomial.continuous_eval P)).measurableSet

/-- **A function given by a first-order formula over the reals is Borel** on its domain. -/
theorem graphNodeB_measurable_of_formula {n k : ℕ} (φ : GraphNodeBFormula (n + k))
    (D : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → Fin k → ℝ)
    (hF : ∀ x ∈ D, ∀ y, φ.Holds (graphNodeBAppend k y x) ↔ y = F x) :
    Measurable fun x : D => F x.1 := by
  refine measurable_pi_iff.mpr fun i => measurable_of_Ioi fun c => ?_
  obtain ⟨S, hS, e⟩ := graphNodeB_preimage_semialg φ D F hF
    (graphNodeB_semialg_lt_coord c (⟨i.val, by omega⟩ : Fin (n + k))) {y | c < y i}
    fun x y => by simp only [mem_ofPred_eq, graphNodeB_append_left]
  have h : (fun x : D => F x.1 i) ⁻¹' Ioi c = Subtype.val ⁻¹' S := by
    ext ⟨x, hx⟩
    have h := Set.ext_iff.mp e x
    simp only [mem_inter_iff, hx, true_and] at h
    exact h
  rw [h]
  exact measurable_subtype_coe (graphNodeB_measurableSet_semialg hS)

/-- The real coordinates of a tuple of `N` labels. -/
@[expose] def graphNodeBTupleCoords {d N : ℕ} (τ : Fin N → Label d) :
    Fin (N * (d + 2)) → ℝ :=
  fun j => graphNodeLabelCoords (τ (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2

theorem graphNodeB_measurable_tupleCoords (d N : ℕ) :
    Measurable (graphNodeBTupleCoords (d := d) (N := N)) :=
  measurable_pi_iff.mpr fun _ =>
    (measurable_pi_apply _).comp
      ((graphNode_measurable_labelCoords d).comp (measurable_pi_apply _))

/-- **Graph node `s.holes#measurability`** (Section 7).  On the Borel set of families
with exactly `N` members in the measurable set `E` (for instance the balls meeting a window,
`graphNode_measurableSet_labels_meeting`), the marked tuple in lexicographic order is a
measurable function of the family; fixing the generations cuts out a Borel set; and every
function of the tuple given by a first-order formula over the reals is measurable. -/
theorem graphNodeB_s_holes_measurability {d : ℕ} {E : Set (Label d)} (hE : MeasurableSet E)
    (N : ℕ) :
    MeasurableSet[configSigma (Label d)] (graphNodeFamilies E N) ∧
    ∃ t : graphNodeFamilies E N → Fin N → Label d,
      (∀ C, StrictMono (fun k => toLex (graphNodeLabelCoords (t C k))) ∧
        range (t C) = C.1 ∩ E) ∧
      Measurable[(configSigma (Label d)).comap Subtype.val] t ∧
      (∀ g : Fin N → ℕ, MeasurableSet[(configSigma (Label d)).comap Subtype.val]
        {C | ∀ i, (t C i).generation = g i}) ∧
      ∀ (k : ℕ) (φ : GraphNodeBFormula (N * (d + 2) + k))
        (D : Set (Fin (N * (d + 2)) → ℝ)) (F : (Fin (N * (d + 2)) → ℝ) → Fin k → ℝ),
        (∀ x ∈ D, ∀ y, φ.Holds (graphNodeBAppend k y x) ↔ y = F x) →
        ∀ K : Set (graphNodeFamilies E N), (∀ C ∈ K, graphNodeBTupleCoords (t C) ∈ D) →
          Measurable[((configSigma (Label d)).comap Subtype.val).comap Subtype.val]
            fun C : K => F (graphNodeBTupleCoords (t C.1)) := by
  obtain ⟨hm, t, ht, htm, _⟩ := graphNode_s_holes_measurability hE N
  refine ⟨hm, t, ht, htm, fun g => ?_, fun k φ D F hF K hK => ?_⟩
  · let : MeasurableSpace (graphNodeFamilies E N) := (configSigma (Label d)).comap Subtype.val
    have hgen : Measurable fun β : Label d => β.generation := by
      have h : Measurable (Label.toTuple (d := d)) := comap_measurable _
      exact measurable_snd.comp (measurable_snd.comp h)
    have e : {C : graphNodeFamilies E N | ∀ i, (t C i).generation = g i} =
        ⋂ i, (fun C => (t C i).generation) ⁻¹' {g i} := by
      ext C
      simp
    rw [e]
    exact MeasurableSet.iInter fun i =>
      hgen.comp ((measurable_pi_apply i).comp htm) (measurableSet_singleton _)
  · let : MeasurableSpace (graphNodeFamilies E N) := (configSigma (Label d)).comap Subtype.val
    have h1 : Measurable fun C : K =>
        (⟨graphNodeBTupleCoords (t C.1), hK C.1 C.2⟩ : D) :=
      (((graphNodeB_measurable_tupleCoords d N).comp htm).comp
        measurable_subtype_coe).subtype_mk
    exact (graphNodeB_measurable_of_formula φ D F hF).comp h1

end IsotropicDrift.GraphNodesB

end
