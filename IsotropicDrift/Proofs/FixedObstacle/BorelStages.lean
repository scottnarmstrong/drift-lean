/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.FixedObstacle.BallBorel
import IsotropicDrift.Proofs.FixedObstacle.BorelBirth
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.Enumeration
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Steps

/-!
# Borel insertion on finite input tuples

At each generation the active higher slots give a finite tuple for the
single-birth read. The active slot pattern is a finite measurable case split.
-/

public section

open PDE Set MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem measurable_by_countable_cases {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable I] (s : X → I) (hs : ∀ i, MeasurableSet {x | s x = i})
    {f : I → X → Y} (hf : ∀ i, Measurable (f i)) : Measurable fun x => f (s x) x := by
  intro E hE
  have he : (fun x => f (s x) x) ⁻¹' E = ⋃ i, {x | s x = i} ∩ f i ⁻¹' E := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨s x, rfl, h⟩, fun ⟨i, he, h⟩ => he.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => (hs i).inter (hf i hE)

private theorem exists_measurable_slot_update {ι : Type*} [Fintype ι] (t : ℝ) :
    ∃ update : (ι → Unit ⊕ LBall d) × LBall d → Unit ⊕ LBall d, Measurable update ∧
      ∀ (F : ι → Unit ⊕ LBall d) (c : LBall d),
        let U := {B | ∃ i, F i = .inr B}
        (∀ B ∈ U, 0 < B.radius) →
        (∀ i j B, F i = .inr B → F j = .inr B → i = j) →
        (eBall c.center (t * c.radius) ⊆ ballsUnion U → update (F,c) = .inl ()) ∧
        ∀ Q, IsInsertionOutcome t U c Q →
          (∀ P, IsInsertionOutcome t U c P → P = Q) →
          ((∃ y ∈ ballsUnion U, vecEuclideanNorm (c.center - y) < 6 * c.radius) →
            Q.parents.Nonempty) →
          update (F,c) = .inr Q.ball := by
  classical
  let B₀ : LBall d := ⟨⟨0, 0, 0⟩, 0, 0⟩
  let val : Unit ⊕ LBall d → LBall d := Sum.elim (fun _ => B₀) id
  have hval : Measurable val := measurable_const.sumElim measurable_id
  choose read hread hspec using fun s : Finset ι =>
    exists_measurable_finiteInsertion (ι := ↥s) (d := d) t
  let X := (ι → Unit ⊕ LBall d) × LBall d
  let active (x : X) : Finset ι := Finset.univ.filter fun i => x.1 i ≠ .inl ()
  let higher (s : Finset ι) (x : X) (i : s) := val (x.1 i.val)
  let f (s : Finset ι) (x : X) := read s (x.2, higher s x)
  have hf (s : Finset ι) : Measurable (f s) :=
    (hread s).comp (measurable_snd.prodMk (Measurable.of_eval fun i : s =>
      hval.comp ((measurable_pi_apply i.val).comp measurable_fst)))
  have ha (s : Finset ι) : MeasurableSet {x | active x = s} := by
    have hb (i : ι) : MeasurableSet {x : X | (x.1 i ≠ .inl ()) ↔ i ∈ s} := by
      have hme : MeasurableSet {x : X | x.1 i = .inl ()} :=
        measurableSet_sum_eq_fun B₀ ((measurable_pi_apply i).comp
        (measurable_fst (α := ι → Unit ⊕ LBall d) (β := LBall d))) measurable_const
      by_cases hi : i ∈ s
      · simp only [hi, iff_true]
        exact hme.compl
      · simp only [hi, iff_false, ne_eq, not_not]
        exact hme
    convert MeasurableSet.iInter hb using 1
    ext x
    simp only [mem_iInter]
    change active x = s ↔ ∀ i, (x.1 i ≠ .inl ()) ↔ i ∈ s
    rw [Finset.ext_iff]
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun x => f (active x) x, measurable_by_countable_cases active ha hf, ?_⟩
  intro F c U hpos hinj
  let s := active (F,c)
  let u := higher s (F,c)
  have hu (i : s) : F i.val = .inr (u i) := by
    have hi : F i.val ≠ .inl () := (Finset.mem_filter.mp i.property).2
    cases h : F i.val with
    | inl a => exact (hi (by cases a; exact h)).elim
    | inr B => simp only [u, higher, h, val, Sum.elim_inr, id_eq]
  have hrange : range u = U := by
    ext B
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, hu i⟩
    · rintro ⟨i, hi⟩
      have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change F i ≠ .inl ()
        rw [hi]
        exact Sum.inr_ne_inl⟩
      exact ⟨⟨i, his⟩, Sum.inr.inj ((hu ⟨i, his⟩).symm.trans hi)⟩
  have hup i : 0 < (u i).radius := hpos _ (hrange ▸ mem_range_self i)
  have hui : Function.Injective u := by
    intro i j h
    exact Subtype.ext (hinj i j _ (hu i) (h.symm ▸ hu j))
  change (eBall c.center (t * c.radius) ⊆ ballsUnion U → read s (c,u) = .inl ()) ∧ _
  simpa only [hrange] using hspec s c u hup hui

theorem exists_measurable_finite_obstacle
    {ι : Type*} [Fintype ι] {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (hd : 3 ≤ d) (n : ℕ) (A t : ℝ) (hA : A ≤ 2 * cAttach d) (ht : 1.05 ≤ t) (ht' : t ≤ 2.50)
    (hsep : 100 * (cRad d * cAttach d) ≤ K.rSep) (hm : 100 ≤ K.tau α * S.mBase)
    (hg : 0 < gHole S) (hgs : 1000000 * ((d : ℝ) + 1) * gHole S ≤ 1) :
    ∃ f : (ι → LBall d) → ι → Unit ⊕ LBall d, Measurable f ∧
      ∀ (a : ι → LBall d) (H : Set (Label d)), Function.Injective a →
        IsAdmissibleHierarchy S n H → IsRescaledList H A (range a) →
        ∀ i B, f a i = .inr B ↔
          B ∈ obstacleBalls t (range a) ∧ B.label = (a i).label := by
  classical
  obtain ⟨update, hup, huspec⟩ := exists_measurable_slot_update (ι := ι) (d := d) t
  have stages (j : ℕ) (hj : j ≤ n + 1) :
      ∃ f : (ι → LBall d) → ι → Unit ⊕ LBall d, Measurable f ∧
        ∀ (a : ι → LBall d) (H : Set (Label d)), Function.Injective a →
          IsAdmissibleHierarchy S n H → IsRescaledList H A (range a) →
          ∀ i B, f a i = .inr B ↔ B ∈ obstacleBalls t (range a) ∧
            B.label = (a i).label ∧ n + 1 - j ≤ B.label.generation := by
    induction j with
    | zero =>
      refine ⟨fun _ _ => .inl (), measurable_const, fun a H _ hH hL i B => ?_⟩
      constructor
      · exact Sum.inl_ne_inr.elim
      · rintro ⟨hB, hl, hgen⟩
        have h := list_generation_le hH hL _ (mem_range_self i)
        rw [hl] at hgen
        omega
    | succ j ih =>
      obtain ⟨f, hf, hspec⟩ := ih (by omega)
      let q (a : ι → LBall d) (i : ι) :=
        if (a i).label.generation = n - j then update (f a, a i) else f a i
      have hq : Measurable q := by
        apply Measurable.of_eval
        intro i
        have he : MeasurableSet {a : ι → LBall d | (a i).label.generation = n - j} :=
          (continuous_label_generation.measurable.comp
            (continuous_ball_label.measurable.comp (measurable_pi_apply i))) (measurableSet_singleton _)
        exact Measurable.ite he (hup.comp (hf.prodMk (measurable_pi_apply i)))
          ((measurable_pi_apply i).comp hf)
      refine ⟨q, hq, ?_⟩
      intro a H hai hH hL i B
      have hj' : j ≤ n := by omega
      have hgen₁ : n + 1 - (j + 1) = n - j := by omega
      have hgen₂ : n + 1 - j = n - j + 1 := by omega
      rw [hgen₁]
      by_cases hi : (a i).label.generation = n - j
      · rw [show q a i = update (f a, a i) from ite_eq_left hi]
        let U := {B | ∃ i, f a i = .inr B}
        have hU : U = higherRetained t (range a) (a i).label.generation := by
          ext C
          constructor
          · rintro ⟨k, hk⟩
            obtain ⟨hC, hl, hg'⟩ := (hspec a H hai hH hL k C).mp hk
            exact ⟨hC, by omega⟩
          · rintro ⟨hC, hg'⟩
            obtain ⟨Q, hQ, rfl⟩ := hC
            obtain ⟨c, ⟨k, rfl⟩, ho⟩ :=
              (mem_retained_iff t (range a) n (list_generation_le hH hL) Q).mp hQ
            exact ⟨k, (hspec a H hai hH hL k Q.ball).mpr ⟨⟨Q, hQ, rfl⟩, ho.1, by omega⟩⟩
        have hUpos : ∀ C ∈ U, 0 < C.radius := fun C hC =>
          retained_member_pos hd hH hL ht ht' (show C ∈ higherRetained t (range a) _ from hU ▸ hC).1
        have hUinj (k l : ι) (C : LBall d) (hk : f a k = .inr C) (hl : f a l = .inr C) :
            k = l :=
          hai (hL.1 (mem_range_self k) (mem_range_self l)
            (((hspec a H hai hH hL k C).mp hk).2.1.symm.trans ((hspec a H hai hH hL l C).mp hl).2.1))
        have hw := huspec (f a) (a i) hUpos hUinj
        rw [show {B | ∃ i, f a i = .inr B} = higherRetained t (range a) (a i).label.generation from hU] at hw
        have hgeo := fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs
          (a i) (mem_range_self i)
        have hiff : (∃ Q, Q.ball = B ∧ IsInsertionOutcome t
            (higherRetained t (range a) (a i).label.generation) (a i) Q) ↔
            B ∈ obstacleBalls t (range a) ∧ B.label = (a i).label ∧ n - j ≤ B.label.generation := by
          constructor
          · rintro ⟨Q, rfl, ho⟩
            have hmem := (mem_retained_iff t (range a) n (list_generation_le hH hL) Q).mpr
              ⟨a i, mem_range_self i, ho⟩
            exact ⟨⟨Q, hmem, rfl⟩, ho.1, by rw [ho.1, hi]⟩
          · rintro ⟨⟨Q, hQ, rfl⟩, he, _⟩
            obtain ⟨c, hc, ho⟩ := (mem_retained_iff t (range a) n (list_generation_le hH hL) Q).mp hQ
            have hc' := hL.1 hc (mem_range_self i) (ho.1.symm.trans he)
            exact ⟨Q, rfl, hc' ▸ ho⟩
        rw [← hiff]
        rcases hgeo.1 with hsub | ⟨Q, hQ, huniq⟩
        · rw [hw.1 hsub]
          constructor
          · exact Sum.inl_ne_inr.elim
          · rintro ⟨P, _, hP⟩
            exact (hP.2.1 hsub).elim
        · rw [hw.2 Q hQ huniq (fun h => (hgeo.2 Q hQ h).1)]
          simp only [Sum.inr.injEq]
          exact ⟨fun he => ⟨Q, he, hQ⟩, fun ⟨P, he, hP⟩ => (congrArg Retained.ball (huniq P hP)).symm.trans he⟩
      · rw [show q a i = f a i from ite_eq_right hi, hspec a H hai hH hL i B, hgen₂]
        exact and_congr_right fun _ => and_congr_right fun hl => by
          rw [hl]
          omega
  obtain ⟨f, hf, hspec⟩ := stages (n + 1) le_rfl
  exact ⟨f, hf, fun a H ha hH hL i B => by
    simpa only [Nat.sub_self, Nat.zero_le, and_true] using hspec a H ha hH hL i B⟩

end IsotropicDrift.Construction
