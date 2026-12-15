/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.SweepCore.BorelBalls
import IsotropicDrift.Foundations.SweepCore.BorelCalculus

/-!
# The canonical active union is a Borel function of the data

The test of Section 8 selects the components of the union of the
relevant balls of `V` which meet the closed observation ball and carry a
positive amount of the incoming field inside `U`. Components are
described by finite chains of overlapping small balls.
-/

public section

open MeasureTheory Set Relation
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {A : Type*} [MeasurableSpace A] {d : ℕ}

/-- One link of a chain of overlapping small balls drawn from `G`. -/
private def atomLink (G : Set (ℕ × ℚ)) (i j : ℕ × ℚ) : Prop :=
  j ∈ G ∧ (sweepAtom (d := d) i ∩ sweepAtom j).Nonempty

private theorem mem_of_chain {G : Set (ℕ × ℚ)} {i k : ℕ × ℚ} (hi : i ∈ G)
    (h : ReflTransGen (atomLink (d := d) G) i k) : k ∈ G := by
  induction h with
  | refl => exact hi
  | tail _ h _ => exact h.1

private theorem connectedComponentIn_atoms {G : Set (ℕ × ℚ)} {i : ℕ × ℚ} (hi : i ∈ G)
    {x : Vec d} (hx : x ∈ sweepAtom i) :
    connectedComponentIn (⋃ j ∈ G, sweepAtom (d := d) j) x =
      ⋃ k ∈ {k | ReflTransGen (atomLink (d := d) G) i k}, sweepAtom k := by
  let V := ⋃ j ∈ G, sweepAtom (d := d) j
  have hsub (j : ℕ × ℚ) (hj : j ∈ G) : sweepAtom (d := d) j ⊆ V :=
    fun y hy => mem_iUnion₂.mpr ⟨j, hj, hy⟩
  have hxV : x ∈ V := hsub i hi hx
  apply Subset.antisymm
  · let W₁ := ⋃ k ∈ {k | ReflTransGen (atomLink (d := d) G) i k}, sweepAtom (d := d) k
    let W₂ := ⋃ k ∈ {k | k ∈ G ∧ ¬ReflTransGen (atomLink (d := d) G) i k},
      sweepAtom (d := d) k
    have h₁ : IsOpen W₁ := isOpen_biUnion fun k _ => isOpen_sweepAtom k
    have h₂ : IsOpen W₂ := isOpen_biUnion fun k _ => isOpen_sweepAtom k
    have hdis : Disjoint W₁ W₂ := by
      refine Set.disjoint_left.mpr fun y hy hy' => ?_
      obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
      obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.mp hy'
      exact hl.2 (ReflTransGen.tail hk ⟨hl.1, y, hyk, hyl⟩)
    have hcover : connectedComponentIn V x ⊆ W₁ ∪ W₂ := by
      intro y hy
      obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp (connectedComponentIn_subset V x hy)
      by_cases h : ReflTransGen (atomLink (d := d) G) i k
      · exact Or.inl (mem_iUnion₂.mpr ⟨k, h, hyk⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨k, ⟨hk, h⟩, hyk⟩)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union h₁ h₂ hdis hcover
      ⟨x, mem_connectedComponentIn hxV, mem_iUnion₂.mpr ⟨i, ReflTransGen.refl, hx⟩⟩
  · refine iUnion₂_subset fun k hk => ?_
    change ReflTransGen (atomLink (d := d) G) i k at hk
    induction hk with
    | refl => exact (isPreconnected_sweepAtom i).subset_connectedComponentIn hx (hsub i hi)
    | tail _ h ih =>
      obtain ⟨z, hz, hz'⟩ := h.2
      rw [connectedComponentIn_eq (ih hz)]
      exact (isPreconnected_sweepAtom _).subset_connectedComponentIn hz' (hsub _ h.1)

private theorem measurableSet_chain {G : A → Set (ℕ × ℚ)}
    (hG : ∀ i, MeasurableSet {a | i ∈ G a}) (i k : ℕ × ℚ) :
    MeasurableSet {a | ReflTransGen (atomLink (d := d) (G a)) i k} := by
  let P : ℕ → ℕ × ℚ → A → Prop := Nat.rec (fun k _ => i = k)
    (fun _ ih k a => ∃ j, ih j a ∧ atomLink (d := d) (G a) j k)
  have hP (n : ℕ) : ∀ k, MeasurableSet {a | P n k a} := by
    induction n with
    | zero => exact fun k => MeasurableSet.const (i = k)
    | succ n ih =>
      intro k
      have he : {a | P (n + 1) k a} = ⋃ j, {a | P n j a} ∩ ({a | k ∈ G a} ∩
          {_a : A | (sweepAtom (d := d) j ∩ sweepAtom k).Nonempty}) := by
        ext a
        rw [mem_iUnion]
        rfl
      rw [he]
      exact MeasurableSet.iUnion fun j => (ih j).inter ((hG k).inter (MeasurableSet.const _))
  have he : {a | ReflTransGen (atomLink (d := d) (G a)) i k} = ⋃ n, {a | P n k a} := by
    ext a
    rw [mem_iUnion]
    constructor
    · intro h
      change ReflTransGen (atomLink (d := d) (G a)) i k at h
      induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ h ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, _, hn, h⟩
    · rintro ⟨n, hn⟩
      change ReflTransGen (atomLink (d := d) (G a)) i k
      have h (n : ℕ) : ∀ k, P n k a → ReflTransGen (atomLink (d := d) (G a)) i k := by
        induction n with
        | zero =>
          intro k hk
          change i = k at hk
          exact hk ▸ ReflTransGen.refl
        | succ n ih =>
          rintro k ⟨j, hj, hjk⟩
          exact ReflTransGen.tail (ih j hj) hjk
      exact h n k hn
  rw [he]
  exact MeasurableSet.iUnion fun n => hP n k

/-- Membership in the canonical active union of Section 8 is a Borel
relation, provided a jointly measurable representative of the field is
available on the relevant components. -/
theorem exists_measurableSet_activeUnion {Us Vs : A → Set (Label d)}
    (hUs : Measurable[inferInstance, ballsSigma] Us)
    (hVs : Measurable[inferInstance, ballsSigma] Vs) {c : A → Vec d} {ρ r : A → ℝ}
    (hc : Measurable c) (hρ : Measurable ρ) (hr : Measurable r) {dom : A → SweepDomain}
    (hrel : ∀ a, sweepRelevantBalls (c a) (ρ a) (dom a) (Vs a) =
      labelsMeeting (eBall (c a) (r a)) (Vs a))
    {J : A → Vec d → Vec d} {F : A × Vec d → Vec d} (hF : Measurable F)
    (hFJ : ∀ a, let V := ballsSet (sweepRelevantBalls (c a) (ρ a) (dom a) (Vs a))
      ∀ x ∈ V ∩ closure (eBall (c a) (ρ a)),
        J a =ᵐ[volume.restrict (connectedComponentIn V x)] fun y => F (a, y)) :
    MeasurableSet {q : A × Vec d | q.2 ∈ activeUnion (Us q.1) (Vs q.1) (c q.1) (ρ q.1)
      (dom q.1) (J q.1)} := by
  let G (a : A) := sweepGoodAtoms (Vs a) (c a) (r a)
  have hG (i : ℕ × ℚ) : MeasurableSet {a | i ∈ G a} := measurableSet_sweepGoodAtoms hVs hc hr i
  have hU : MeasurableSet {q : A × Vec d | q.2 ∈ ballsSet (Us q.1)} :=
    measurableSet_ballsSet_family hUs
  let g (q : A × Vec d) : ℝ≥0∞ := ENNReal.ofReal (vecEuclideanNorm (F q)) ^ (2 * d)
  have hg : Measurable g :=
    ((continuous_vecEuclideanNorm.measurable.comp hF).ennreal_ofReal).pow_const _
  let hit (k : ℕ × ℚ) : Set A := {a | ∃ n : ℕ × ℚ,
    sweepAtomIn n (c a) (ρ a) ∧ (sweepAtom (d := d) k ∩ sweepAtom n).Nonempty}
  have hhit (k : ℕ × ℚ) : MeasurableSet (hit k) := by
    have he : hit k = ⋃ n : ℕ × ℚ, {a | sweepAtomIn n (c a) (ρ a)} ∩
        {_a : A | (sweepAtom (d := d) k ∩ sweepAtom n).Nonempty} := by
      ext a
      rw [mem_iUnion]
      rfl
    rw [he]
    exact MeasurableSet.iUnion fun n =>
      (measurableSet_sweepAtomIn n hc hρ).inter (MeasurableSet.const _)
  let pos (m : ℕ × ℚ) : Set A := {a | 0 < ∫⁻ y in ballsSet (Us a) ∩ sweepAtom m, g (a, y)}
  have hpos (m : ℕ × ℚ) : MeasurableSet (pos m) := by
    have hS : MeasurableSet {q : A × Vec d | q.2 ∈ ballsSet (Us q.1) ∩ sweepAtom m} :=
      hU.inter ((isOpen_sweepAtom m).measurableSet.preimage measurable_snd)
    exact measurableSet_lt measurable_const (measurable_lintegral_family hS hg)
  have key (a : A) (x : Vec d) :
      x ∈ activeUnion (Us a) (Vs a) (c a) (ρ a) (dom a) (J a) ↔
        ∃ i k m : ℕ × ℚ, i ∈ G a ∧ x ∈ sweepAtom i ∧
          ReflTransGen (atomLink (d := d) (G a)) i k ∧ a ∈ hit k ∧
          ReflTransGen (atomLink (d := d) (G a)) i m ∧ a ∈ pos m := by
    let V := ballsSet (sweepRelevantBalls (c a) (ρ a) (dom a) (Vs a))
    have hV : V = ⋃ j ∈ G a, sweepAtom (d := d) j := by
      unfold V
      rw [hrel]
      exact ballsSet_labelsMeeting_eq _ _ _
    have hVo : IsOpen V := hV ▸ isOpen_biUnion fun k _ => isOpen_sweepAtom k
    have hcomp {i : ℕ × ℚ} (hi : i ∈ G a) {y : Vec d} (hy : y ∈ sweepAtom i) :
        connectedComponentIn V y =
          ⋃ k ∈ {k | ReflTransGen (atomLink (d := d) (G a)) i k}, sweepAtom k := by
      rw [hV]
      exact connectedComponentIn_atoms hi hy
    have hae {x₀ : Vec d} (hx₀ : x₀ ∈ V ∩ closure (eBall (c a) (ρ a)))
        {W : Set (Vec d)} (hW : W ⊆ connectedComponentIn V x₀) :
        (∫⁻ y in W, ENNReal.ofReal (vecEuclideanNorm (J a y)) ^ (2 * d)) =
          ∫⁻ y in W, g (a, y) := by
      apply lintegral_congr_ae
      filter_upwards [(hFJ a x₀ hx₀).filter_mono (ae_mono (Measure.restrict_mono_set _ hW))]
        with y hy
      unfold g
      rw [hy]
    unfold activeUnion
    change x ∈ (⋃ x₀ ∈ {x₀ ∈ V ∩ closure (eBall (c a) (ρ a)) | 0 <
      ∫⁻ y in ballsSet (Us a) ∩ connectedComponentIn V x₀,
        ENNReal.ofReal (vecEuclideanNorm (J a y)) ^ (2 * d)}, connectedComponentIn V x₀) ↔ _
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨x₀, ⟨hx₀, hp⟩, hx⟩
      have hxV : x ∈ V := connectedComponentIn_subset _ _ hx
      have hxV' := hxV
      rw [hV] at hxV'
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxV'
      have he : connectedComponentIn V x₀ =
          ⋃ k ∈ {k | ReflTransGen (atomLink (d := d) (G a)) i k}, sweepAtom k := by
        rw [connectedComponentIn_eq hx]
        exact hcomp hi hxi
      have hx₀c := mem_connectedComponentIn (F := V) hx₀.1
      rw [he] at hx₀c
      obtain ⟨k, hk, hx₀k⟩ := mem_iUnion₂.mp hx₀c
      have hhitk : a ∈ hit k := by
        obtain ⟨y, hyk, hyB⟩ := mem_closure_iff.mp hx₀.2 _ (isOpen_sweepAtom k) hx₀k
        obtain ⟨n, hyn, hn, _⟩ := exists_sweepAtom hyB hyB
        exact ⟨n, hn, y, hyk, hyn⟩
      rw [hae hx₀ inter_subset_right, he, inter_iUnion] at hp
      simp_rw [inter_iUnion] at hp
      have hex : ∃ m, ReflTransGen (atomLink (d := d) (G a)) i m ∧ a ∈ pos m := by
        by_contra h
        apply hp.ne'
        refine nonpos_iff_eq_zero.mp ((lintegral_iUnion_le _ _).trans ?_)
        refine (ENNReal.tsum_eq_zero.mpr fun m => ?_).le
        by_cases hm : ReflTransGen (atomLink (d := d) (G a)) i m
        · have h0 : (∫⁻ y in ballsSet (Us a) ∩ sweepAtom m, g (a, y)) = 0 :=
            nonpos_iff_eq_zero.mp (le_of_not_gt fun hm' => h ⟨m, hm, hm'⟩)
          refine nonpos_iff_eq_zero.mp (le_trans (lintegral_mono_set ?_) h0.le)
          exact iUnion_subset fun _ => subset_rfl
        · have h0 : (⋃ _ : m ∈ {k | ReflTransGen (atomLink (d := d) (G a)) i k},
              ballsSet (Us a) ∩ sweepAtom m) = ∅ :=
            iUnion_eq_empty.mpr fun h => absurd h hm
          rw [h0, setLIntegral_empty]
      obtain ⟨m, hm, hpm⟩ := hex
      exact ⟨i, k, m, hi, hxi, hk, hhitk, hm, hpm⟩
    · rintro ⟨i, k, m, hi, hxi, hik, ⟨n, hn, y, hyk, hyn⟩, him, hpm⟩
      have hk : k ∈ G a := mem_of_chain hi hik
      have hyV : y ∈ V := by
        rw [hV]
        exact mem_iUnion₂.mpr ⟨k, hk, hyk⟩
      have hyc : y ∈ connectedComponentIn V x := by
        rw [hcomp hi hxi]
        exact mem_iUnion₂.mpr ⟨k, hik, hyk⟩
      have hxV : x ∈ V := by
        rw [hV]
        exact mem_iUnion₂.mpr ⟨i, hi, hxi⟩
      have he : connectedComponentIn V y = connectedComponentIn V x :=
        (connectedComponentIn_eq hyc).symm
      have hy : y ∈ V ∩ closure (eBall (c a) (ρ a)) :=
        ⟨hyV, subset_closure (sweepAtom_subset hn hyn)⟩
      have hm : sweepAtom (d := d) m ⊆ connectedComponentIn V y := by
        rw [he, hcomp hi hxi]
        exact fun z hz => mem_iUnion₂.mpr ⟨m, him, hz⟩
      refine ⟨y, ⟨hy, ?_⟩, ?_⟩
      · rw [hae hy inter_subset_right]
        exact lt_of_lt_of_le hpm (lintegral_mono_set (inter_subset_inter_right _ hm))
      · rw [he]
        exact mem_connectedComponentIn hxV
  have he : {q : A × Vec d | q.2 ∈ activeUnion (Us q.1) (Vs q.1) (c q.1) (ρ q.1)
      (dom q.1) (J q.1)} = ⋃ i : ℕ × ℚ, ⋃ k : ℕ × ℚ, ⋃ m : ℕ × ℚ,
        (Prod.fst ⁻¹' {a | i ∈ G a}) ∩ (Prod.snd ⁻¹' sweepAtom i) ∩
        (Prod.fst ⁻¹' {a | ReflTransGen (atomLink (d := d) (G a)) i k}) ∩
        (Prod.fst ⁻¹' hit k) ∩
        (Prod.fst ⁻¹' {a | ReflTransGen (atomLink (d := d) (G a)) i m}) ∩
        (Prod.fst ⁻¹' pos m) := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, and_assoc]
    exact key q.1 q.2
  rw [he]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun m => ?_
  exact (((((hG i).preimage measurable_fst).inter
    ((isOpen_sweepAtom i).measurableSet.preimage measurable_snd)).inter
    ((measurableSet_chain hG i k).preimage measurable_fst)).inter
    ((hhit k).preimage measurable_fst)).inter
    ((measurableSet_chain hG i m).preimage measurable_fst) |>.inter
    ((hpos m).preimage measurable_fst)

end IsotropicDrift.Foundations.SweepCore

end
