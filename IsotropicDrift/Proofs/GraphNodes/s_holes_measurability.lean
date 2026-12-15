/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Order.PiLex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.MvPolynomial
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Graph node `s.holes#measurability`

Section 7, the measurability principle for ball families.  "Borel in the vague
topology" is the counting `σ`-algebra `Construction.configSigma`.

On each Borel set of families with a fixed number `N` of members in a measurable set `E` (for
instance the balls meeting a window), the members listed in lexicographic order of their marks
form a measurable function of the family (`graphNode_exists_measurable_lex_tuple`, and for
labels `graphNode_s_holes_measurability`).  Hence every measurable function of the ordered tuple
is measurable on that set; the generations of the members are such functions.

The paper's last step, that a function given by a first-order formula over the reals is Borel
"its preimages of rational boxes being semialgebraic by the Tarski–Seidenberg theorem", is split
as printed: the Tarski–Seidenberg theorem (quantifier elimination) is the external input, and
`graphNode_measurable_of_semialgebraic_preimages` proves that a function whose preimages of
rational boxes are semialgebraic (finite Boolean combinations of sets `{P > 0}`) is Borel.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.Construction

section Counting

variable {X : Type*} [MeasurableSpace X]

/-- The families with exactly `N` members in `E`. -/
@[expose] def graphNodeFamilies (E : Set X) (N : ℕ) : Set (Set X) := {C | (C ∩ E).encard = N}

private theorem graphNode_measurable_encard {E : Set X} (hE : MeasurableSet E) :
    Measurable[configSigma X] fun C : Set X => (C ∩ E).encard := by
  refine Measurable.of_comap_le ?_
  exact le_iSup₂ (f := fun (E : Set X) (_ : MeasurableSet E) =>
    MeasurableSpace.comap (fun C : Set X => (C ∩ E).encard) inferInstance) E hE

/-- The set of families with `N` members in `E` is measurable. -/
theorem graphNode_measurableSet_families {E : Set X} (hE : MeasurableSet E) (N : ℕ) :
    MeasurableSet[configSigma X] (graphNodeFamilies E N) :=
  graphNode_measurable_encard hE (measurableSet_singleton (N : ℕ∞))

omit [MeasurableSpace X] in
private theorem graphNode_finite {E : Set X} {N : ℕ} {C : Set X}
    (hC : C ∈ graphNodeFamilies E N) : (C ∩ E).Finite :=
  finite_of_encard_eq_coe hC

/-- The members of a family in `E`, as a finite set. -/
private noncomputable def graphNodeMembers {E : Set X} {N : ℕ}
    (C : graphNodeFamilies E N) : Finset X :=
  (graphNode_finite C.2).toFinset

omit [MeasurableSpace X] in
private theorem graphNodeMembers_card {E : Set X} {N : ℕ} (C : graphNodeFamilies E N) :
    (graphNodeMembers C).card = N := by
  have h := (graphNode_finite C.2).encard_eq_coe_toFinset_card
  rw [show (C.1 ∩ E).encard = N from C.2] at h
  exact_mod_cast h.symm

omit [MeasurableSpace X] in
private theorem mem_graphNodeMembers {E : Set X} {N : ℕ} (C : graphNodeFamilies E N) (x : X) :
    x ∈ graphNodeMembers C ↔ x ∈ C.1 ∩ E :=
  Finite.mem_toFinset _

open scoped Classical in
/-- The number of `N`-tuples of members which lie in `R`. -/
private noncomputable def graphNodeCount {E : Set X} {N : ℕ} (R : Set (Fin N → X))
    (C : graphNodeFamilies E N) : ℝ≥0∞ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin N => graphNodeMembers C), R.indicator 1 x

/-- The number of tuples of members lying in a measurable set is a measurable function of the
family. -/
private theorem graphNode_measurable_count {E : Set X} (hE : MeasurableSet E) {N : ℕ}
    {R : Set (Fin N → X)} (hR : MeasurableSet R) :
    Measurable[(configSigma X).comap Subtype.val]
      (graphNodeCount (E := E) (N := N) R) := by
  classical
  let : MeasurableSpace (graphNodeFamilies E N) := (configSigma X).comap Subtype.val
  have htotal : ∀ C : graphNodeFamilies E N,
      graphNodeCount univ C = (N : ℝ≥0∞) ^ N := by
    intro C
    unfold graphNodeCount
    simp only [indicator_univ, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
      Fintype.card_piFinset, graphNodeMembers_card, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow]
  refine MeasurableSpace.induction_on_inter
    (C := fun R _ => Measurable (graphNodeCount (E := E) (N := N) R))
    generateFrom_pi.symm isPiSystem_pi ?_ ?_ ?_ ?_ R hR
  · have h0 : graphNodeCount (E := E) (N := N) ∅ = fun _ => 0 := by
      funext C
      simp [graphNodeCount]
    rw [h0]
    exact measurable_const
  · rintro _ ⟨A, hA, rfl⟩
    have hA' : ∀ k, MeasurableSet (A k) := fun k => hA k (mem_univ k)
    have hrect : graphNodeCount (E := E) (N := N) (univ.pi A) =
        fun C => ∏ k, (((C.1 ∩ (E ∩ A k)).encard : ℕ∞) : ℝ≥0∞) := by
      funext C
      have hone : ∀ k, (((C.1 ∩ (E ∩ A k)).encard : ℕ∞) : ℝ≥0∞) =
          ∑ y ∈ graphNodeMembers C, (A k).indicator 1 y := by
        intro k
        have hset : C.1 ∩ (E ∩ A k) = ((graphNodeMembers C).filter (· ∈ A k) : Set X) := by
          ext y
          rw [Finset.coe_filter]
          simp only [mem_ofPred_eq, mem_graphNodeMembers, mem_inter_iff, and_assoc]
        rw [hset, encard_coe_eq_coe_finsetCard, Finset.card_filter, ENat.toENNReal_coe,
          Nat.cast_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ A k
        · rw [ite_eq_left hy, indicator_of_mem hy, Nat.cast_one, Pi.one_apply]
        · rw [ite_eq_right hy, indicator_of_notMem hy, Nat.cast_zero]
      simp only [hone]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ univ.pi A
      · rw [indicator_of_mem hx, Pi.one_apply,
          Finset.prod_eq_one fun k _ => by
            rw [indicator_of_mem (hx k (mem_univ k)), Pi.one_apply]]
      · rw [indicator_of_notMem hx]
        obtain ⟨k, hk⟩ : ∃ k, x k ∉ A k := by
          by_contra h
          push Not at h
          exact hx fun k _ => h k
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _)).symm
    rw [hrect]
    refine Finset.measurable_fun_prod _ fun k _ => ?_
    have hm : Measurable fun C : graphNodeFamilies E N => (C.1 ∩ (E ∩ A k)).encard :=
      (graphNode_measurable_encard (hE.inter (hA' k))).comp (comap_measurable Subtype.val)
    exact (Measurable.of_discrete (f := fun n : ℕ∞ => (n : ℝ≥0∞))).comp hm
  · intro t _ ht
    have hc : graphNodeCount (E := E) (N := N) tᶜ =
        fun C => (N : ℝ≥0∞) ^ N - graphNodeCount t C := by
      funext C
      have hfin : graphNodeCount t C ≠ ∞ := by
        refine ENNReal.sum_ne_top.mpr fun x _ => ?_
        by_cases hx : x ∈ t
        · rw [indicator_of_mem hx]
          exact ENNReal.one_ne_top
        · rw [indicator_of_notMem hx]
          exact ENNReal.zero_ne_top
      have hadd : graphNodeCount t C + graphNodeCount tᶜ C = (N : ℝ≥0∞) ^ N := by
        rw [← htotal C]
        unfold graphNodeCount
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [indicator_self_add_compl_apply, indicator_univ]
      rw [← hadd, ENNReal.add_sub_cancel_left hfin]
    rw [hc]
    exact measurable_const.sub ht
  · intro f hdisj _ hf
    have hu : graphNodeCount (E := E) (N := N) (⋃ i, f i) =
        fun C => ∑' i, graphNodeCount (f i) C := by
      funext C
      unfold graphNodeCount
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ ⋃ i, f i
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        rw [indicator_of_mem hx, tsum_eq_single j fun i hi => ?_, indicator_of_mem hj]
        exact indicator_of_notMem (fun hi' => (hdisj hi).le_bot ⟨hi', hj⟩) _
      · rw [indicator_of_notMem hx]
        refine (ENNReal.tsum_eq_zero.mpr fun i => ?_).symm
        exact indicator_of_notMem (fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩)) _
    rw [hu]
    exact Measurable.tsum hf

/-- **The ordered tuple is a measurable function of the family.**  Let `κ` be an injective
choice of real coordinates on the marks such that the lexicographic order of the coordinates is
measurable.  On the set of families with exactly `N` members in the measurable set `E` there is a
measurable function listing these members in lexicographic order. -/
theorem graphNode_exists_measurable_lex_tuple {m : ℕ} {κ : X → Fin m → ℝ}
    (hinj : Function.Injective κ) (hκ : Measurable κ) {E : Set X} (hE : MeasurableSet E)
    (N : ℕ) :
    ∃ t : graphNodeFamilies E N → Fin N → X,
      Measurable[(configSigma X).comap Subtype.val] t ∧
      ∀ C, StrictMono (fun k => toLex (κ (t C k))) ∧ range (t C) = C.1 ∩ E := by
  classical
  let : MeasurableSpace (graphNodeFamilies E N) := (configSigma X).comap Subtype.val
  let : LinearOrder X := LinearOrder.lift' (fun x => toLex (κ x))
    (toLex.injective.comp hinj)
  let t (C : graphNodeFamilies E N) : Fin N → X :=
    (graphNodeMembers C).orderEmbOfFin (graphNodeMembers_card C)
  have ht (C : graphNodeFamilies E N) :
      StrictMono (fun k => toLex (κ (t C k))) ∧ range (t C) = C.1 ∩ E := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · exact ((graphNodeMembers C).orderEmbOfFin (graphNodeMembers_card C)).strictMono hij
    · rw [show range (t C) = (graphNodeMembers C : Set X) from
        Finset.range_orderEmbOfFin _ _]
      ext x
      rw [Finset.mem_coe, mem_graphNodeMembers]
  refine ⟨t, measurable_pi_iff.mpr fun i A hA => ?_, ht⟩
  -- the set of increasing tuples is measurable
  set Inc : Set (Fin N → X) := {x | StrictMono fun k => toLex (κ (x k))} with hInc
  have hlex : ∀ a b : Fin N,
      MeasurableSet {x : Fin N → X | toLex (κ (x a)) < toLex (κ (x b))} := by
    intro a b
    have he : {x : Fin N → X | toLex (κ (x a)) < toLex (κ (x b))} =
        ⋃ i : Fin m, (⋂ j : Fin m, ⋂ _ : j < i, {x | κ (x a) j = κ (x b) j}) ∩
          {x | κ (x a) i < κ (x b) i} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
      rfl
    rw [he]
    have hc : ∀ (a : Fin N) (j : Fin m), Measurable fun x : Fin N → X => κ (x a) j :=
      fun a j => (measurable_pi_apply j).comp (hκ.comp (measurable_pi_apply a))
    refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun (hc a j) (hc b j)
    · exact measurableSet_lt (hc a i) (hc b i)
  have hIncm : MeasurableSet Inc := by
    have he : Inc = ⋂ a : Fin N, ⋂ b : Fin N, ⋂ _ : a < b,
        {x | toLex (κ (x a)) < toLex (κ (x b))} := by
      ext x
      simp only [hInc, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h a b hab => h hab, fun h a b hab => h a b hab⟩
    rw [he]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun _ => hlex a b
  set R : Set (Fin N → X) := Inc ∩ (fun x => x i) ⁻¹' A with hR
  have hRm : MeasurableSet R := hIncm.inter (measurable_pi_apply i hA)
  -- the only increasing tuple of members is the ordered one
  have huniq (C : graphNodeFamilies E N) (x : Fin N → X)
      (hx : x ∈ Fintype.piFinset (fun _ : Fin N => graphNodeMembers C)) (hxI : x ∈ Inc) :
      x = t C := by
    refine Finset.orderEmbOfFin_unique (graphNodeMembers_card C)
      (fun k => Fintype.mem_piFinset.mp hx k) fun a b hab => ?_
    exact hxI hab
  have htmem (C : graphNodeFamilies E N) :
      t C ∈ Fintype.piFinset (fun _ : Fin N => graphNodeMembers C) :=
    Fintype.mem_piFinset.mpr fun k => Finset.orderEmbOfFin_mem _ _ _
  have hcount : (fun C => t C i) ⁻¹' A = graphNodeCount R ⁻¹' {1} := by
    ext C
    have hval : graphNodeCount R C = R.indicator 1 (t C) := by
      refine Finset.sum_eq_single (t C) (fun x hx hne => ?_) fun h => absurd (htmem C) h
      exact indicator_of_notMem (fun h => hne (huniq C x hx h.1)) _
    change t C i ∈ A ↔ graphNodeCount R C = 1
    rw [hval]
    have hI : t C ∈ Inc := (ht C).1
    by_cases hA' : t C i ∈ A
    · rw [indicator_of_mem (show t C ∈ R from ⟨hI, hA'⟩)]
      exact ⟨fun _ => rfl, fun _ => hA'⟩
    · rw [indicator_of_notMem (show t C ∉ R from fun h => hA' h.2)]
      exact ⟨fun h => absurd h hA', fun h => absurd h zero_ne_one⟩
  rw [hcount]
  exact graphNode_measurable_count hE hRm (measurableSet_singleton 1)

end Counting

/-- The real coordinates of a label: its center, radius and generation. -/
@[expose] def graphNodeLabelCoords {d : ℕ} (β : Label d) : Fin (d + 2) → ℝ :=
  Fin.snoc (Fin.snoc β.center β.radius : Fin (d + 1) → ℝ) (β.generation : ℝ)

theorem graphNodeLabelCoords_injective (d : ℕ) :
    Function.Injective (graphNodeLabelCoords (d := d)) := by
  rintro ⟨c, r, k⟩ ⟨c', r', k'⟩ h
  obtain ⟨h1, h2⟩ := Fin.snoc_inj.mp h
  obtain ⟨h3, h4⟩ := Fin.snoc_inj.mp h1
  have h5 : k = k' := Nat.cast_injective h2
  subst h3 h4 h5
  rfl

theorem graphNode_measurable_labelCoords (d : ℕ) :
    Measurable (graphNodeLabelCoords (d := d)) := by
  have ht : Measurable (Label.toTuple (d := d)) := comap_measurable _
  have hc : Measurable fun β : Label d => β.center := measurable_fst.comp ht
  have hr : Measurable fun β : Label d => β.radius :=
    measurable_fst.comp (measurable_snd.comp ht)
  have hg : Measurable fun β : Label d => (β.generation : ℝ) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp
      (measurable_snd.comp (measurable_snd.comp ht))
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [graphNodeLabelCoords, Fin.snoc_last] using hg
  simp only [graphNodeLabelCoords, Fin.snoc_castSucc]
  refine Fin.lastCases ?_ (fun l => ?_) j
  · simpa only [Fin.snoc_last] using hr
  simp only [Fin.snoc_castSucc]
  exact (measurable_pi_apply l).comp hc

/-- The labels whose balls `B_{θ r̃_β}(x_β)` meet the window `W` form a measurable set. -/
theorem graphNode_measurableSet_labels_meeting (d : ℕ) (θ : ℝ) (W : Set (PDE.Vec d)) :
    MeasurableSet {β : Label d | (eBall β.center (θ * β.radius) ∩ W).Nonempty} := by
  let U : Set (PDE.Vec d × ℝ) := ⋃ y ∈ W, {p | PDE.vecEuclideanNorm (y - p.1) < θ * p.2}
  have hU : IsOpen U := by
    refine isOpen_biUnion fun y _ => isOpen_lt ?_ (continuous_const.mul continuous_snd)
    exact (PDE.continuous_vecEuclideanNorm).comp (continuous_const.sub continuous_fst)
  have hm : Measurable fun β : Label d => (β.center, β.radius) := by
    have ht : Measurable (Label.toTuple (d := d)) := comap_measurable _
    exact (measurable_fst.comp ht).prodMk (measurable_fst.comp (measurable_snd.comp ht))
  have he : {β : Label d | (eBall β.center (θ * β.radius) ∩ W).Nonempty} =
      (fun β : Label d => (β.center, β.radius)) ⁻¹' U := by
    ext β
    simp only [mem_ofPred_eq, mem_preimage, U, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, hy, hyW⟩
      exact ⟨y, hyW, hy⟩
    · rintro ⟨y, hyW, hy⟩
      exact ⟨y, hy, hyW⟩
  rw [he]
  exact hm hU.measurableSet

/-- **`s.holes#measurability`** (Section 7) for families of labels: on the Borel set of
families with exactly `N` members in the measurable set `E`, the members in lexicographic order
of (center, radius, generation) are a measurable function of the family, and so is every
measurable function of this tuple. -/
theorem graphNode_s_holes_measurability {d : ℕ} {E : Set (Label d)} (hE : MeasurableSet E)
    (N : ℕ) :
    MeasurableSet[configSigma (Label d)] (graphNodeFamilies E N) ∧
    ∃ t : graphNodeFamilies E N → Fin N → Label d,
      (∀ C, StrictMono (fun k => toLex (graphNodeLabelCoords (t C k))) ∧
        range (t C) = C.1 ∩ E) ∧
      Measurable[(configSigma (Label d)).comap Subtype.val] t ∧
      ∀ {Y : Type} [MeasurableSpace Y] (F : (Fin N → Label d) → Y), Measurable F →
        Measurable[(configSigma (Label d)).comap Subtype.val] fun C => F (t C) := by
  obtain ⟨t, htm, ht⟩ := graphNode_exists_measurable_lex_tuple
    (graphNodeLabelCoords_injective d) (graphNode_measurable_labelCoords d) hE N
  refine ⟨graphNode_measurableSet_families hE N, t, ht, htm, fun F hF => ?_⟩
  exact hF.comp htm

/-- A function on `ℝ^n` whose preimages of rational boxes are semialgebraic, that is, finite
Boolean combinations of sets `{P > 0}` with `P` a polynomial, is Borel. -/
theorem graphNode_measurable_of_semialgebraic_preimages {n k : ℕ}
    {F : (Fin n → ℝ) → Fin k → ℝ}
    (hF : ∀ a b : Fin k → ℚ,
      F ⁻¹' (univ.pi fun i => Ioo (a i : ℝ) (b i : ℝ)) ∈
        generateSetAlgebra (range fun P : MvPolynomial (Fin n) ℝ =>
          {x : Fin n → ℝ | 0 < MvPolynomial.eval x P})) :
    Measurable F := by
  have hsa : ∀ S ∈ generateSetAlgebra (range fun P : MvPolynomial (Fin n) ℝ =>
      {x : Fin n → ℝ | 0 < MvPolynomial.eval x P}), MeasurableSet S := by
    intro S hS
    refine generateSetAlgebra_induction (motive := fun s _ => MeasurableSet s)
      (fun s hs => ?_) MeasurableSet.empty (fun _ _ ih => ih.compl)
      (fun _ _ _ _ ihs iht => ihs.union iht) hS
    obtain ⟨P, rfl⟩ := hs
    exact (isOpen_lt continuous_const (MvPolynomial.continuous_eval P)).measurableSet
  refine measurable_pi_iff.mpr fun i => ?_
  -- one coordinate, from the preimages of boxes
  have hbox : ∀ a b : Fin k → ℚ,
      MeasurableSet (F ⁻¹' (univ.pi fun i => Ioo (a i : ℝ) (b i : ℝ))) :=
    fun a b => hsa _ (hF a b)
  refine measurable_of_Ioi fun c => ?_
  have he : (fun x => F x i) ⁻¹' Ioi c =
      ⋃ a : Fin k → ℚ, ⋃ b : Fin k → ℚ, ⋃ _ : c ≤ (a i : ℝ),
        F ⁻¹' (univ.pi fun i => Ioo (a i : ℝ) (b i : ℝ)) := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_univ_pi, mem_Ioo, exists_prop]
    constructor
    · intro hx
      have ha : ∀ j, ∃ q : ℚ, (q : ℝ) < F x j ∧ (j = i → c ≤ (q : ℝ)) := by
        intro j
        by_cases hj : j = i
        · subst hj
          obtain ⟨q, h1, h2⟩ := exists_rat_btwn hx
          exact ⟨q, h2, fun _ => h1.le⟩
        · obtain ⟨q, hq⟩ := exists_rat_lt (F x j)
          exact ⟨q, hq, fun h => absurd h hj⟩
      choose a ha1 ha2 using ha
      choose b hb using fun j => exists_rat_gt (F x j)
      exact ⟨a, b, ha2 i rfl, fun j => ⟨ha1 j, hb j⟩⟩
    · rintro ⟨a, b, hc, h⟩
      exact hc.trans_lt (h i).1
  rw [he]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun _ => hbox a b

end IsotropicDrift.GraphNodes

end
