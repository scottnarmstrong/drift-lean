/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.FixedObstacle.BorelTests
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Existence
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import Mathlib.Data.Finset.Preimage

/-!
# A Borel selector for insertion against a finite tuple

The graph tests for a unique permitted parent set and a unique nearest
point. Lusin–Souslin gives a measurable read of the selected ball.
-/

public section

open PDE Set MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ} {ι : Type*} [Finite ι]

private theorem measurable_graph_selection {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] (G : Set (X × Y)) (hG : MeasurableSet G)
    (hunique : Set.InjOn Prod.fst G) :
    ∃ f : X → Unit ⊕ Y, Measurable f ∧
      ∀ x y, f x = .inr y ↔ (x, y) ∈ G := by
  classical
  let dom := Prod.fst '' G
  have hdom : MeasurableSet dom := hG.image_of_measurable_injOn measurable_fst hunique
  have hsel (x : X) (hx : x ∈ dom) : ∃ y, (x,y) ∈ G := by
    obtain ⟨⟨z, y⟩, hz, rfl⟩ := hx
    exact ⟨y, hz⟩
  let f (x : X) : Unit ⊕ Y := if hx : x ∈ dom then .inr (hsel x hx).choose else .inl ()
  have hiff (x : X) (y : Y) : f x = .inr y ↔ (x,y) ∈ G := by
    by_cases hx : x ∈ dom
    · simp only [f, dite_eq_left hx, Sum.inr.injEq]
      exact ⟨fun h => h ▸ (hsel x hx).choose_spec,
        fun h => congrArg Prod.snd (hunique (hsel x hx).choose_spec h rfl)⟩
    · simp only [f, dite_eq_right hx, reduceCtorEq, false_iff]
      exact fun h => hx ⟨(x,y), h, rfl⟩
  refine ⟨f, ?_, hiff⟩
  intro T hT
  have hright : MeasurableSet (Prod.fst '' (G ∩ Prod.snd ⁻¹' (Sum.inr ⁻¹' T))) :=
    (hG.inter ((measurable_inr hT).preimage measurable_snd)).image_of_measurable_injOn
      measurable_fst (hunique.mono inter_subset_left)
  let left : Set X := if Sum.inl () ∈ T then domᶜ else ∅
  have hleft : MeasurableSet left := by
    unfold left
    split
    · exact hdom.compl
    · exact MeasurableSet.empty
  have he : f ⁻¹' T = left ∪ Prod.fst '' (G ∩ Prod.snd ⁻¹' (Sum.inr ⁻¹' T)) := by
    ext x
    by_cases hx : x ∈ dom
    · have hn : x ∉ left := by
        unfold left
        split <;> simp [hx]
      rw [mem_union, or_iff_right hn]
      constructor
      · intro ht
        exact ⟨(x, (hsel x hx).choose), ⟨(hsel x hx).choose_spec, by
          simpa only [mem_preimage, f, dite_eq_left hx] using ht⟩, rfl⟩
      · rintro ⟨⟨z, y⟩, ⟨hzy, hy⟩, rfl⟩
        simpa only [mem_preimage, (hiff z y).mpr hzy] using hy
    · have hnone : x ∉ Prod.fst '' (G ∩ Prod.snd ⁻¹' (Sum.inr ⁻¹' T)) :=
        fun h => hx (image_mono inter_subset_left h)
      simp only [mem_union, hnone, or_false, mem_preimage, f, dite_eq_right hx, left]
      split <;> simp_all
  rw [he]
  exact hleft.union hright

private abbrev Input := FiniteInsertionInput d ι

private def closeTest (x : Input (d := d) (ι := ι)) : Prop :=
  ∃ i, ∃ p ∈ (x.2 i).ball, vecEuclideanNorm (x.1.center - p) < 6 * x.1.radius

private def searchTest (x : Input (d := d) (ι := ι)) (J : Finset ι) (κ : ℝ) : Prop :=
  ∃ p, exposedConstraints x.2 J p ∧ vecEuclideanNorm (p - x.1.center) < κ * x.1.radius

private def qualifies (x : Input (d := d) (ι := ι)) (J : Finset ι) : Prop :=
  J.Nonempty ∧ J.card ≤ d ∧ searchTest x J (12 ^ J.card)

private def uniqueMaximal (x : Input (d := d) (ι := ι)) (J : Finset ι) : Prop :=
  qualifies x J ∧ ∀ I, qualifies x I → I.card < J.card ∨ I = J

private def uniqueNearest (x : Input (d := d) (ι := ι)) (J : Finset ι) (p : Vec d) : Prop :=
  exposedConstraints x.2 J p ∧ ∀ q, exposedConstraints x.2 J q → q ≠ p →
    vecEuclideanNorm (p - x.1.center) < vecEuclideanNorm (q - x.1.center)

private theorem measurableSet_qualifies (J : Finset ι) :
    MeasurableSet {x : Input (d := d) (ι := ι) | qualifies x J} := by
  by_cases h : J.Nonempty ∧ J.card ≤ d
  · simpa only [qualifies, searchTest, h.1, h.2, true_and] using measurableSet_close_exposed (d := d) J (12 ^ J.card)
  · have he : {x : Input (d := d) (ι := ι) | qualifies x J} = ∅ := by
      ext x
      exact ⟨fun hq => h ⟨hq.1, hq.2.1⟩, False.elim⟩
    rw [he]
    exact MeasurableSet.empty

private theorem measurableSet_uniqueMaximal (J : Finset ι) :
    MeasurableSet {x : Input (d := d) (ι := ι) | uniqueMaximal x J} := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have htest (I : Finset ι) : MeasurableSet {x : Input (d := d) (ι := ι) |
      qualifies x I → I.card < J.card ∨ I = J} := by
    by_cases h : I.card < J.card ∨ I = J
    · simp only [h, implies_true, ofPred_true, MeasurableSet.univ]
    · simp only [h, imp_false]
      exact (measurableSet_qualifies (d := d) I).compl
  convert (measurableSet_qualifies (d := d) J).inter (MeasurableSet.iInter htest) using 1
  ext x
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, uniqueMaximal]

private def birthGraph (t : ℝ) : Set (Input (d := d) (ι := ι) × LBall d) :=
  {z | searchTest z.1 ∅ t ∧
    ((¬ closeTest z.1 ∧ z.2 = z.1.1.dilate t) ∨
      (closeTest z.1 ∧ ∃ J, uniqueMaximal z.1 J ∧ uniqueNearest z.1 J z.2.center ∧
        z.2.label = z.1.1.label ∧ z.2.radius = (12 ^ J.card + 3) * z.1.1.radius))}

private theorem measurableSet_birthGraph (t : ℝ) : MeasurableSet (birthGraph (d := d) (ι := ι) t) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let X := Input (d := d) (ι := ι)
  have ht : MeasurableSet {z : X × LBall d | searchTest z.1 ∅ t} :=
    (measurableSet_close_exposed (∅ : Finset ι) t).preimage measurable_fst
  have hc : MeasurableSet {z : X × LBall d | closeTest z.1} :=
    measurableSet_close_higher.preimage measurable_fst
  have hr : MeasurableSet {z : X × LBall d | z.2 = z.1.1.dilate t} := by
    have hdil : Continuous (fun x : X × LBall d => x.1.1.dilate t) :=
      continuous_ball_mk (continuous_ball_label.comp (continuous_fst.comp continuous_fst))
        (continuous_ball_center.comp (continuous_fst.comp continuous_fst))
        (continuous_const.mul (continuous_ball_radius.comp (continuous_fst.comp continuous_fst)))
    exact (isClosed_eq continuous_snd hdil).measurableSet
  have ha (J : Finset ι) : MeasurableSet {z : X × LBall d |
      uniqueMaximal z.1 J ∧ uniqueNearest z.1 J z.2.center ∧
        z.2.label = z.1.1.label ∧ z.2.radius = (12 ^ J.card + 3) * z.1.1.radius} := by
    have h₁ : MeasurableSet {z : X × LBall d | uniqueMaximal z.1 J} :=
      (measurableSet_uniqueMaximal (d := d) J).preimage measurable_fst
    have h₂ : MeasurableSet {z : X × LBall d | uniqueNearest z.1 J z.2.center} :=
      (measurableSet_unique_nearest_exposed J).preimage
        (measurable_fst.prodMk (continuous_ball_center.measurable.comp measurable_snd))
    have h₃ : MeasurableSet {z : X × LBall d | z.2.label = z.1.1.label} :=
      (isClosed_eq (continuous_ball_label.comp continuous_snd)
        (continuous_ball_label.comp (continuous_fst.comp continuous_fst))).measurableSet
    have h₄ : MeasurableSet {z : X × LBall d | z.2.radius = (12 ^ J.card + 3) * z.1.1.radius} :=
      (isClosed_eq (continuous_ball_radius.comp continuous_snd)
        (continuous_const.mul (continuous_ball_radius.comp (continuous_fst.comp continuous_fst)))).measurableSet
    exact h₁.inter (h₂.inter (h₃.inter h₄))
  convert ht.inter ((hc.compl.inter hr).union (hc.inter (MeasurableSet.iUnion ha))) using 1
  ext z
  simp only [birthGraph, mem_inter_iff, mem_union, mem_compl_iff, mem_iUnion]
  rfl

omit [Finite ι] in
private theorem birthGraph_injOn (t : ℝ) :
    Set.InjOn Prod.fst (birthGraph (d := d) (ι := ι) t) := by
  rintro ⟨x, B⟩ hB ⟨x', B'⟩ hB' hr
  change x = x' at hr
  subst x'
  rcases hB.2 with ⟨hfar, he⟩ | ⟨hn, J, hJ, hp, hl, hR⟩
  · rcases hB'.2 with ⟨_, he'⟩ | ⟨hn', _⟩
    · exact congrArg (Prod.mk x) (he.trans he'.symm)
    · exact (hfar hn').elim
  · rcases hB'.2 with ⟨hfar, _⟩ | ⟨_, I, hI, hp', hl', hR'⟩
    · exact (hfar hn).elim
    have hJI : J = I := by
      rcases hI.2 J hJ.1 with h | h
      · rcases hJ.2 I hI.1 with h' | h'
        · omega
        · exact h'.symm
      · exact h
    subst I
    have he : B.center = B'.center := by
      by_contra hne
      exact (hp.2 B'.center hp'.1 (fun hh => hne hh.symm)).not_gt (hp'.2 B.center hp.1 hne)
    apply congrArg (Prod.mk x)
    have hlabels := hl.trans hl'.symm
    have hradii := hR.trans hR'.symm
    cases B
    cases B'
    congr

omit [Finite ι] in
open scoped Classical in
private theorem exposedConstraints_iff {u : ι → LBall d} (hpos : ∀ i, 0 < (u i).radius)
    {J : Finset ι} (hJ : J.Nonempty) {p : Vec d} :
    exposedConstraints u J p ↔ p ∈ sphereStratum (ballsUnion (range u)) (J.image u) := by
  classical
  constructor
  · rintro ⟨ho, hp⟩
    have hfront (i : ι) (hi : i ∈ J) : p ∈ frontier (u i).ball :=
      (mem_ball_frontier_iff (hpos i)).mpr (hp i hi)
    have hout : p ∉ ballsUnion (range u) := by
      intro h
      obtain ⟨_, ⟨i, rfl⟩, hpi⟩ := mem_ballsUnion.mp h
      exact (ho i).not_gt hpi
    obtain ⟨i, hi⟩ := hJ
    refine ⟨mem_frontier_of_mem_frontier_ball (mem_range_self i) (hfront i hi) hout,
      mem_iInter₂.mpr ?_⟩
    intro B hB
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    exact hfront j hj
  · intro hp
    refine ⟨fun i => le_of_not_gt fun hi => ?_, fun i hi => ?_⟩
    · have hpU := hp.1
      rw [frontier, (isOpen_ballsUnion _).interior_eq] at hpU
      exact hpU.2 (mem_ballsUnion.mpr ⟨_, ⟨i, rfl⟩, hi⟩)
    · exact norm_sub_eq_radius_of_mem_frontier (mem_iInter₂.mp hp.2 _ (Finset.mem_image_of_mem _ hi))

omit [Finite ι] in
private theorem searchTest_nominal {x : Input (d := d) (ι := ι)} {t : ℝ} :
    searchTest x ∅ t ↔ ¬ eBall x.1.center (t * x.1.radius) ⊆ ballsUnion (range x.2) := by
  rw [not_subset]
  refine exists_congr fun p => ?_
  unfold exposedConstraints
  simp only [Finset.notMem_empty, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨hp, fun hU => ?_⟩
    obtain ⟨_, ⟨i, rfl⟩, hpi⟩ := mem_ballsUnion.mp hU
    exact (h i).not_gt hpi
  · rintro ⟨hp, h⟩
    exact ⟨fun i => le_of_not_gt fun hi => h (mem_ballsUnion.mpr ⟨_, ⟨i,rfl⟩, hi⟩), hp⟩

omit [Finite ι] in
private theorem closeTest_iff {x : Input (d := d) (ι := ι)} :
    closeTest x ↔ ∃ y ∈ ballsUnion (range x.2), vecEuclideanNorm (x.1.center - y) < 6 * x.1.radius := by
  constructor
  · rintro ⟨i, p, hp, hdp⟩
    exact ⟨p, mem_ballsUnion.mpr ⟨_, ⟨i, rfl⟩, hp⟩, hdp⟩
  · rintro ⟨p, hp, hdp⟩
    obtain ⟨_, ⟨i, rfl⟩, hpi⟩ := mem_ballsUnion.mp hp
    exact ⟨i, p, hpi, hdp⟩

omit [Finite ι] in
open scoped Classical in
private theorem qualifies_iff {x : Input (d := d) (ι := ι)}
    (hpos : ∀ i, 0 < (x.2 i).radius) (hinj : Function.Injective x.2)
    {J : Finset ι} (hJ : J.Nonempty) :
    qualifies x J ↔ IsAdmissibleStratum (range x.2) x.1.center x.1.radius (J.image x.2) := by
  classical
  unfold qualifies IsAdmissibleStratum searchTest
  have hsub : (↑(J.image x.2) : Set (LBall d)) ⊆ range x.2 := by
    rw [Finset.coe_image]
    exact image_subset_range _ _
  simp only [hJ, true_and, Finset.card_image_of_injective _ hinj, hsub,
    exposedConstraints_iff hpos hJ]

/-- Measurably read the insertion against a finite tuple; the read agrees with the rule wherever
the rule has a unique outcome, or the nominal ball is swallowed. -/
theorem exists_measurable_finiteInsertion (t : ℝ) :
    ∃ f : FiniteInsertionInput d ι → Unit ⊕ LBall d, Measurable f ∧
      ∀ (c : LBall d) (u : ι → LBall d), (∀ i, 0 < (u i).radius) → Function.Injective u →
        (eBall c.center (t * c.radius) ⊆ ballsUnion (range u) → f (c,u) = .inl ()) ∧
        ∀ Q, IsInsertionOutcome t (range u) c Q →
          (∀ P, IsInsertionOutcome t (range u) c P → P = Q) →
          ((∃ y ∈ ballsUnion (range u), vecEuclideanNorm (c.center - y) < 6 * c.radius) →
            Q.parents.Nonempty) →
          f (c,u) = .inr Q.ball := by
  classical
  obtain ⟨f, hf, hgraph⟩ := measurable_graph_selection _ (measurableSet_birthGraph (d := d) (ι := ι) t)
    (birthGraph_injOn t)
  refine ⟨f, hf, ?_⟩
  intro c u hpos hinj
  refine ⟨fun hsub => ?_, ?_⟩
  · rcases h : f (c,u) with ⟨⟩ | B
    · rfl
    · exact (searchTest_nominal.mp ((hgraph _ _).mp h).1 hsub).elim
  intro Q hQ hu hne
  apply (hgraph _ _).mpr
  refine ⟨searchTest_nominal.mpr hQ.2.1, ?_⟩
  rcases hQ.2.2 with ⟨hfar, hroot⟩ | ⟨hn, hJ, hmax, hp, hmin, hR⟩
  · exact Or.inl ⟨fun h => by
      obtain ⟨y, hy, hdy⟩ := closeTest_iff.mp h
      exact (hfar y hy).not_gt hdy, congrArg Retained.ball hroot⟩
  have hjne := hne hn
  let J := Q.parents.preimage u hinj.injOn
  have hJimg : J.image u = Q.parents := by
    rw [Finset.image_preimage, Finset.filter_eq_self]
    exact fun _ h => hJ.2.1 h
  have hJne : J.Nonempty := Finset.image_nonempty.mp (hJimg.symm ▸ hjne)
  have hcard : J.card = Q.parents.card :=
    (Finset.card_image_of_injective J hinj).symm.trans (congrArg Finset.card hJimg)
  refine Or.inr ⟨closeTest_iff.mpr hn, J, ?_, ?_, hQ.1, ?_⟩
  · refine ⟨(qualifies_iff hpos hinj hJne).mpr (hJimg.symm ▸ hJ), ?_⟩
    intro I hI
    have hi := (qualifies_iff hpos hinj hI.1).mp hI
    have himax := hmax _ hi
    rw [Finset.card_image_of_injective I hinj, ← hcard] at himax
    rcases lt_or_eq_of_le himax with h | he
    · exact Or.inl h
    · obtain ⟨q, hq, _⟩ := hi.2.2
      obtain ⟨p, hpI, hpmin⟩ := stratum_has_nearest hq
      let P : Retained d := ⟨⟨c.label, p, (12 ^ (I.image u).card + 3) * c.radius⟩, I.image u⟩
      have hP : IsInsertionOutcome t (range u) c P := by
        refine ⟨rfl, hQ.2.1, Or.inr ⟨hn, hi, ?_, hpI, hpmin, rfl⟩⟩
        intro U hU
        rw [show P.parents.card = I.card from Finset.card_image_of_injective I hinj, he, hcard]
        exact hmax U hU
      have hIp := congrArg Retained.parents (hu P hP)
      exact Or.inr (Finset.image_injective hinj (hIp.trans hJimg.symm))
  · refine ⟨(exposedConstraints_iff hpos hJne).mpr (hJimg.symm ▸ hp), ?_⟩
    intro p hp' hnp
    have hS : p ∈ sphereStratum (ballsUnion (range u)) Q.parents :=
      hJimg ▸ (exposedConstraints_iff hpos hJne).mp hp'
    apply lt_of_le_of_ne (hmin p hS)
    intro he
    let P : Retained d := ⟨⟨c.label, p, (12 ^ Q.parents.card + 3) * c.radius⟩, Q.parents⟩
    have hP : IsInsertionOutcome t (range u) c P :=
      ⟨rfl, hQ.2.1, Or.inr ⟨hn, hJ, hmax, hS, fun q hq => he ▸ hmin q hq, rfl⟩⟩
    exact hnp (congrArg (fun P : Retained d => P.ball.center) (hu P hP))
  · rw [hcard]
    exact hR

end IsotropicDrift.Construction
