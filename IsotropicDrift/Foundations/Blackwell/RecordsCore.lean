/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RecordsDefs
import IsotropicDrift.Foundations.Blackwell.Coordinates
import IsotropicDrift.Foundations.Blackwell.CountingFamily
import IsotropicDrift.Foundations.Blackwell.Integrability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The countably many observables of the inputs of `p.records` (Section 4, Section 13)

* `mem_iff_mem_of_measurableSet_recordsInputSigma`: realizations with the same observables on
  `V` are not separated by `recordsInputSigma`.
* `recordsInputSigma_le_realSigmaOn_univ`: the sub-σ-algebra property.
* `blackwell_exists_records_core`: a countably generated sub-σ-algebra of `recordsInputSigma`
  whose atoms determine all the observables on `V`.
-/

public section

open MeasureTheory Set MeasurableSpace
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ### Measurable structure of the marks -/

private theorem blackwell_exists_label_counts (d : ℕ) :
    ∃ D : ℕ → Set (Label d), (∀ n, MeasurableSet (D n)) ∧
      ∀ L L' : Set (Label d), L.Finite → L'.Finite →
        (∀ n, (L ∩ D n).encard = (L' ∩ D n).encard) → L = L' := by
  refine Foundations.blackwell_exists_determining_counts (Label.toTuple (d := d))
    (comap_measurable _) ?_
  rintro ⟨c, r, k⟩ ⟨c', r', k'⟩ h
  simp only [Label.toTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

private theorem blackwell_exists_pending_counts (d : ℕ) :
    ∃ D : ℕ → Set (PendingEntry d), (∀ n, MeasurableSet (D n)) ∧
      ∀ L L' : Set (PendingEntry d), L.Finite → L'.Finite →
        (∀ n, (L ∩ D n).encard = (L' ∩ D n).encard) → L = L' := by
  classical
  obtain ⟨S, hS, hsep⟩ := Foundations.blackwell_exists_determining_counts
    (id : PDE.Vec d → PDE.Vec d) measurable_id Function.injective_id
  let Φ : PendingEntry d → (Bool × ℕ × PDE.Vec d × ℝ) × (ℕ → ℕ) :=
    fun e => (e.toTuple, fun n => e.siteCount (S n))
  have hΦ : Measurable Φ := by
    refine Measurable.prodMk ?_ (Measurable.of_eval fun n => ?_)
    · exact measurable_iff_comap_le.mpr le_sup_left
    · refine measurable_iff_comap_le.mpr (le_trans ?_ le_sup_right)
      exact le_iSup₂ (f := fun (B : Set (PDE.Vec d)) (_ : MeasurableSet B) =>
        MeasurableSpace.comap (PendingEntry.siteCount B) inferInstance) (S n) (hS n)
  refine Foundations.blackwell_exists_determining_counts Φ hΦ ?_
  intro e e' h
  have h1 : e.toTuple = e'.toTuple := congrArg Prod.fst h
  have h2 : ∀ n, e.siteCount (S n) = e'.siteCount (S n) := fun n =>
    congrFun (congrArg Prod.snd h) n
  have hsites : (e.owner.sites : Set (PDE.Vec d)) = e'.owner.sites := by
    refine hsep _ _ e.owner.sites.finite_toSet e'.owner.sites.finite_toSet fun n => ?_
    have hc : ∀ s : Finset (PDE.Vec d),
        ((s : Set (PDE.Vec d)) ∩ S n).encard = ((s.filter (· ∈ S n)).card : ℕ∞) := by
      intro s
      rw [← encard_coe_eq_coe_finsetCard, Finset.coe_filter]
      rfl
    rw [hc, hc]
    exact_mod_cast h2 n
  obtain ⟨k, ⟨date, sites⟩, c, r⟩ := e
  obtain ⟨k', ⟨date', sites'⟩, c', r'⟩ := e'
  simp only [PendingEntry.toTuple, Prod.mk.injEq] at h1
  obtain ⟨hk, rfl, rfl, rfl⟩ := h1
  obtain rfl : sites = sites' := Finset.coe_injective hsites
  obtain rfl : k = k' := by
    cases k <;> cases k' <;> simp at hk ⊢
  rfl

/-! ### Indistinguishable realizations -/

/-- The σ-algebra of the sets which do not separate two given points. -/
@[reducible] private def blackwellNonSep {X : Type*} (x y : X) : MeasurableSpace X where
  MeasurableSet' s := x ∈ s ↔ y ∈ s
  measurableSet_empty := Iff.rfl
  measurableSet_compl _ hs := not_congr hs
  measurableSet_iUnion f hf := by
    simp only [mem_iUnion]
    exact exists_congr hf

private theorem blackwell_comap_le_nonSep {X Y : Type*} (M : MeasurableSpace Y) (f : X → Y)
    {x y : X} (h : ∀ s, MeasurableSet[M] s → (f x ∈ s ↔ f y ∈ s)) :
    MeasurableSpace.comap f M ≤ blackwellNonSep x y := by
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

private theorem blackwell_state_nonSep {V : Set (PDE.Vec d)} {st st' : State d}
    (hf : localIntegrals V st.fields.values = localIntegrals V st'.fields.values)
    (hl : labelsMeeting V st.labels = labelsMeeting V st'.labels)
    (hp : pendingMeeting V st.pending = pendingMeeting V st'.pending) :
    stateSigma V ≤ blackwellNonSep st st' := by
  refine sup_le (sup_le ?_ (iSup₂_le fun A _ => ?_)) (iSup₂_le fun A _ => ?_)
  · change MeasurableSpace.comap State.fields (MeasurableSpace.comap
      (fun F : FieldPair d => localIntegrals V F.values) inferInstance) ≤ _
    rw [MeasurableSpace.comap_comp]
    refine blackwell_comap_le_nonSep _ _ fun s _ => ?_
    change localIntegrals V st.fields.values ∈ s ↔ localIntegrals V st'.fields.values ∈ s
    rw [hf]
  · refine blackwell_comap_le_nonSep _ _ fun s _ => ?_
    rw [hl]
  · refine blackwell_comap_le_nonSep _ _ fun s _ => ?_
    rw [hp]

/-- Realizations with the same observables on `V` (states, good events, updated pair and the
realization itself) are not separated by `recordsInputSigma`. -/
theorem mem_iff_mem_of_measurableSet_recordsInputSigma {p : ConstructionParams d}
    {run : Run d} {E : ℕ → (Fin d → ℤ) → Realization d → Prop} {n : ℕ}
    {V : Set (PDE.Vec d)} {ω ω' : RealSpace d p.Lam}
    (hst : ∀ k ≤ n,
      localIntegrals V (run.state k ω.1).fields.values =
          localIntegrals V (run.state k ω'.1).fields.values ∧
        labelsMeeting V (run.state k ω.1).labels =
          labelsMeeting V (run.state k ω'.1).labels ∧
        pendingMeeting V (run.state k ω.1).pending =
          pendingMeeting V (run.state k ω'.1).pending)
    (hev : ∀ k ≤ n, ∀ z : Fin d → ℤ, latticePoint z ∈ V → (E k z ω.1 ↔ E k z ω'.1))
    (hup : localIntegrals V (run.upd n ω.1).values =
      localIntegrals V (run.upd n ω'.1).values)
    (ha : ω.1.a =ᵐ[volume.restrict V] ω'.1.a)
    (hb : ∀ k ≤ p.S.m (n + 1), ω.1.b k =ᵐ[volume.restrict V] ω'.1.b k)
    {s : Set (RealSpace d p.Lam)} (hs : MeasurableSet[recordsInputSigma p run E n V] s) :
    ω ∈ s ↔ ω' ∈ s := by
  have hle : recordsInputSigma p run E n V ≤ blackwellNonSep ω ω' := by
    refine sup_le (sup_le (sup_le (iSup_le fun k => ?_) (generateFrom_le ?_)) ?_) ?_
    · have h := hst k (Nat.le_of_lt_succ k.2)
      exact blackwell_comap_le_nonSep _ _ fun t ht =>
        blackwell_state_nonSep h.1 h.2.1 h.2.2 t ht
    · rintro _ ⟨k, z, hz, rfl⟩
      exact hev k (Nat.le_of_lt_succ k.2) z hz
    · refine blackwell_comap_le_nonSep _ _ fun t _ => ?_
      rw [hup]
    · exact fun t ht => mem_iff_mem_of_ae_eq_of_measurableSet_realSigmaOn ha hb ht
  exact hle s hs

/-! ### The sub-σ-algebra -/

/-- `recordsInputSigma` is a sub-σ-algebra of `F_L(ℝ^d)`, `L ≥ m_{n+1}`, when the states
through stage `n`, the good events at the lattice points of `V` and the local integrals of the
updated pair are `F_L(ℝ^d)`-measurable. -/
theorem recordsInputSigma_le_realSigmaOn_univ {p : ConstructionParams d} {run : Run d}
    {E : ℕ → (Fin d → ℤ) → Realization d → Prop} {n L : ℕ} {V : Set (PDE.Vec d)}
    (hL : p.S.m (n + 1) ≤ L)
    (hst : ∀ k ≤ n, Measurable[realSigmaOn p.Lam L univ, stateSigma V]
      (fun ω : RealSpace d p.Lam => run.state k ω.1))
    (hev : ∀ k ≤ n, ∀ z : Fin d → ℤ, latticePoint z ∈ V →
      MeasurableSet[realSigmaOn p.Lam L univ] {ω : RealSpace d p.Lam | E k z ω.1})
    (hup : Measurable[realSigmaOn p.Lam L univ]
      (fun ω : RealSpace d p.Lam => localIntegrals V (run.upd n ω.1).values)) :
    recordsInputSigma p run E n V ≤ realSigmaOn p.Lam L univ := by
  refine sup_le (sup_le (sup_le (iSup_le fun k => ?_) (generateFrom_le ?_)) ?_) ?_
  · exact fun s hs => by
      obtain ⟨t, ht, rfl⟩ := hs
      exact hst k (Nat.le_of_lt_succ k.2) ht
  · rintro _ ⟨k, z, hz, rfl⟩
    exact hev k (Nat.le_of_lt_succ k.2) z hz
  · rintro _ ⟨t, ht, rfl⟩
    exact hup ht
  · exact realSigmaOn_le_realSigmaOn hL (subset_univ _)

/-! ### Countably many observables -/

/-- A countably generated sub-σ-algebra of `recordsInputSigma` whose atoms are already atoms of
all the observables on `V`. -/
theorem blackwell_exists_records_core {p : ConstructionParams d} {run : Run d}
    {E : ℕ → (Fin d → ℤ) → Realization d → Prop} {n : ℕ} {V : Set (PDE.Vec d)}
    (hV : MeasurableSet V) (hLam : 0 < p.Lam)
    (hstint : ∀ k ≤ n, ∀ ω : RealSpace d p.Lam, ∀ B : BoundedBorel V, ∀ o,
      IntegrableOn (fun x => (run.state k ω.1).fields.values x o) B.1 volume)
    (hupint : ∀ ω : RealSpace d p.Lam, ∀ B : BoundedBorel V, ∀ o,
      IntegrableOn (fun x => (run.upd n ω.1).values x o) B.1 volume)
    (hlab : ∀ k ≤ n, ∀ ω : RealSpace d p.Lam,
      (labelsMeeting V (run.state k ω.1).labels).Finite)
    (hpen : ∀ k ≤ n, ∀ ω : RealSpace d p.Lam,
      (pendingMeeting V (run.state k ω.1).pending).Finite) :
    ∃ G : MeasurableSpace (RealSpace d p.Lam),
      @CountablyGenerated (RealSpace d p.Lam) G ∧ G ≤ recordsInputSigma p run E n V ∧
      ∀ ω ω' : RealSpace d p.Lam, (∀ s, MeasurableSet[G] s → (ω ∈ s ↔ ω' ∈ s)) →
        (∀ k ≤ n,
          localIntegrals V (run.state k ω.1).fields.values =
              localIntegrals V (run.state k ω'.1).fields.values ∧
            labelsMeeting V (run.state k ω.1).labels =
              labelsMeeting V (run.state k ω'.1).labels ∧
            pendingMeeting V (run.state k ω.1).pending =
              pendingMeeting V (run.state k ω'.1).pending) ∧
        (∀ k ≤ n, ∀ z : Fin d → ℤ, latticePoint z ∈ V → (E k z ω.1 ↔ E k z ω'.1)) ∧
        localIntegrals V (run.upd n ω.1).values = localIntegrals V (run.upd n ω'.1).values ∧
        ω.1.a =ᵐ[volume.restrict V] ω'.1.a ∧
        ∀ k ≤ p.S.m (n + 1), ω.1.b k =ᵐ[volume.restrict V] ω'.1.b k := by
  obtain ⟨T, hT⟩ := Foundations.blackwell_exists_determining_testSets hV
  obtain ⟨DL, hDL, hDLsep⟩ := blackwell_exists_label_counts d
  obtain ⟨DP, hDP, hDPsep⟩ := blackwell_exists_pending_counts d
  -- the countably many observables
  let Φf : RealSpace d p.Lam → Fin (n + 1) → ℕ → Option (Fin d × Fin d) → ℝ :=
    fun ω k j o => ∫ x in (T j).1, (run.state k ω.1).fields.values x o
  let Φl : RealSpace d p.Lam → Fin (n + 1) → ℕ → ℕ∞ :=
    fun ω k j => (labelsMeeting V (run.state k ω.1).labels ∩ DL j).encard
  let Φp : RealSpace d p.Lam → Fin (n + 1) → ℕ → ℕ∞ :=
    fun ω k j => (pendingMeeting V (run.state k ω.1).pending ∩ DP j).encard
  let Φe : RealSpace d p.Lam → Fin (n + 1) → {z : Fin d → ℤ // latticePoint z ∈ V} → Prop :=
    fun ω k z => E k z.1 ω.1
  let Φu : RealSpace d p.Lam → ℕ → Option (Fin d × Fin d) → ℝ :=
    fun ω j o => ∫ x in (T j).1, (run.upd n ω.1).values x o
  let Φa : RealSpace d p.Lam → ℕ → Fin d → Fin d → ℝ :=
    fun ω j i i' => ∫ x in (T j).1, ω.1.a x i i'
  let Φb : RealSpace d p.Lam → Fin (p.S.m (n + 1) + 1) → ℕ → Fin d → ℝ :=
    fun ω k j i => ∫ x in (T j).1, ω.1.b k x i
  -- they are bundled into one map, whose pull-back is countably generated
  -- (the nested products are assembled by hand; instance search does not find them)
  have t0 : StandardBorelSpace (ℕ → Option (Fin d × Fin d) → ℝ) := inferInstance
  have t1 : StandardBorelSpace (Fin (n + 1) → ℕ → Option (Fin d × Fin d) → ℝ) :=
    StandardBorelSpace.pi_countable
  have t5 : StandardBorelSpace (ℕ → Fin d → ℝ) := inferInstance
  have t6 : StandardBorelSpace (ℕ → Fin d → Fin d → ℝ) := StandardBorelSpace.pi_countable
  have t7 : StandardBorelSpace (Fin (p.S.m (n + 1) + 1) → ℕ → Fin d → ℝ) :=
    StandardBorelSpace.pi_countable
  let Φ₁ := fun ω => (Φf ω, Φl ω, Φp ω, Φe ω)
  let Φ₂ := fun ω => (Φu ω, Φa ω, Φb ω)
  let Φ := fun ω => (Φ₁ ω, Φ₂ ω)
  have h₁ : @CountablyGenerated _ (MeasurableSpace.comap Φ₁ inferInstance) :=
    CountablyGenerated.comap Φ₁
  have h₂ : @CountablyGenerated _ (MeasurableSpace.comap Φ₂ inferInstance) :=
    CountablyGenerated.comap Φ₂
  have hsplit : MeasurableSpace.comap Φ inferInstance =
      MeasurableSpace.comap Φ₁ inferInstance ⊔ MeasurableSpace.comap Φ₂ inferInstance := by
    change MeasurableSpace.comap Φ (MeasurableSpace.comap Prod.fst inferInstance ⊔
      MeasurableSpace.comap Prod.snd inferInstance) = _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  refine ⟨MeasurableSpace.comap Φ inferInstance,
    hsplit ▸ CountablyGenerated.sup h₁ h₂, ?_, ?_⟩
  · -- every observable is `recordsInputSigma`-measurable
    let M := recordsInputSigma p run E n V
    have hstate : ∀ k : Fin (n + 1), Measurable[M, stateSigma V]
        (fun ω : RealSpace d p.Lam => run.state k ω.1) := fun k => by
      refine measurable_iff_comap_le.mpr ?_
      exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left
        (le_iSup (fun k : Fin (n + 1) => (stateSigma V).comap
          (fun ω : RealSpace d p.Lam => run.state k ω.1)) k)))
    have hfields : ∀ k : Fin (n + 1), Measurable[M]
        (fun ω : RealSpace d p.Lam => localIntegrals V (run.state k ω.1).fields.values) := by
      intro k s hs
      refine hstate k (?_ : MeasurableSet[stateSigma V]
        ((fun st : State d => localIntegrals V st.fields.values) ⁻¹' s))
      refine (le_sup_of_le_left (le_sup_of_le_left le_rfl) :
        (fieldPairSigma V).comap State.fields ≤ stateSigma V) _ ?_
      exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hlabels : ∀ (k : Fin (n + 1)) (A : Set (Label d)), MeasurableSet A →
        Measurable[M] (fun ω : RealSpace d p.Lam =>
          (labelsMeeting V (run.state k ω.1).labels ∩ A).encard) := by
      intro k A hA s _
      refine hstate k (?_ : MeasurableSet[stateSigma V]
        ((fun st : State d => (labelsMeeting V st.labels ∩ A).encard) ⁻¹' s))
      refine (le_sup_of_le_left (le_sup_of_le_right
        (le_iSup₂ (f := fun (A : Set (Label d)) (_ : MeasurableSet A) =>
          MeasurableSpace.comap (fun st : State d => (labelsMeeting V st.labels ∩ A).encard)
            ⊤) A hA)) : _ ≤ stateSigma V) _ ?_
      exact ⟨s, trivial, rfl⟩
    have hpending : ∀ (k : Fin (n + 1)) (A : Set (PendingEntry d)), MeasurableSet A →
        Measurable[M] (fun ω : RealSpace d p.Lam =>
          (pendingMeeting V (run.state k ω.1).pending ∩ A).encard) := by
      intro k A hA s _
      refine hstate k (?_ : MeasurableSet[stateSigma V]
        ((fun st : State d => (pendingMeeting V st.pending ∩ A).encard) ⁻¹' s))
      refine (le_sup_of_le_right
        (le_iSup₂ (f := fun (A : Set (PendingEntry d)) (_ : MeasurableSet A) =>
          MeasurableSpace.comap (fun st : State d => (pendingMeeting V st.pending ∩ A).encard)
            ⊤) A hA) : _ ≤ stateSigma V) _ ?_
      exact ⟨s, trivial, rfl⟩
    have hevents : ∀ (k : Fin (n + 1)) (z : {z : Fin d → ℤ // latticePoint z ∈ V}),
        MeasurableSet[M] {ω : RealSpace d p.Lam | E k z.1 ω.1} := fun k z =>
      (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_right le_rfl)) :
        generateFrom {A | ∃ (k : Fin (n + 1)) (z : Fin d → ℤ), latticePoint z ∈ V ∧
          A = {ω : RealSpace d p.Lam | E k z ω.1}} ≤ M) _
        (measurableSet_generateFrom ⟨k, z.1, z.2, rfl⟩)
    have hupd : Measurable[M]
        (fun ω : RealSpace d p.Lam => localIntegrals V (run.upd n ω.1).values) := by
      refine measurable_iff_comap_le.mpr ?_
      exact le_sup_of_le_left (le_sup_of_le_right le_rfl)
    have hreal : realSigmaOn p.Lam (p.S.m (n + 1)) V ≤ M := le_sup_right
    have hcoord : ∀ (j : ℕ) (o : Option (Fin d × Fin d)),
        Measurable fun g : BoundedBorel V → Option (Fin d × Fin d) → ℝ => g (T j) o :=
      fun j o => (measurable_pi_apply o).comp (measurable_pi_apply (T j))
    refine measurable_iff_comap_le.mp ?_
    let : MeasurableSpace (RealSpace d p.Lam) := M
    refine Measurable.prodMk
      (Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)))
      (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
    · exact Measurable.of_eval fun k => Measurable.of_eval fun j => Measurable.of_eval fun o =>
        (hcoord j o).comp (hfields k)
    · exact Measurable.of_eval fun k => Measurable.of_eval fun j => hlabels k _ (hDL j)
    · exact Measurable.of_eval fun k => Measurable.of_eval fun j => hpending k _ (hDP j)
    · exact Measurable.of_eval fun k => Measurable.of_eval fun z =>
        measurableSet_setOfPred.mp (hevents k z)
    · exact Measurable.of_eval fun j => Measurable.of_eval fun o => (hcoord j o).comp hupd
    · exact Measurable.of_eval fun j => Measurable.of_eval fun i => Measurable.of_eval fun i' =>
        (measurable_realSigmaOn_integral_a (T j) i i').mono hreal le_rfl
    · exact Measurable.of_eval fun k => Measurable.of_eval fun j => Measurable.of_eval fun i =>
        (measurable_realSigmaOn_integral_b (T j) (Nat.le_of_lt_succ k.2) i).mono hreal le_rfl
  · -- equal countable observables give equal observables
    intro ω ω' hatom
    have hΦ₁ : Φ₁ ω' = Φ₁ ω := by
      have hmem : MeasurableSet[MeasurableSpace.comap Φ inferInstance] (Φ₁ ⁻¹' {Φ₁ ω}) := by
        rw [hsplit]
        exact (le_sup_left : MeasurableSpace.comap Φ₁ inferInstance ≤ _) _
          ⟨{Φ₁ ω}, measurableSet_singleton _, rfl⟩
      exact (hatom _ hmem).mp rfl
    have hΦ₂ : Φ₂ ω' = Φ₂ ω := by
      have hmem : MeasurableSet[MeasurableSpace.comap Φ inferInstance] (Φ₂ ⁻¹' {Φ₂ ω}) := by
        rw [hsplit]
        exact (le_sup_right : MeasurableSpace.comap Φ₂ inferInstance ≤ _) _
          ⟨{Φ₂ ω}, measurableSet_singleton _, rfl⟩
      exact (hatom _ hmem).mp rfl
    simp only [Φ₁, Prod.mk.injEq] at hΦ₁
    simp only [Φ₂, Prod.mk.injEq] at hΦ₂
    obtain ⟨hf, hl, hp, he⟩ := hΦ₁
    obtain ⟨hu, haa, hbb⟩ := hΦ₂
    have hvalues : ∀ F G : PDE.Vec d → Option (Fin d × Fin d) → ℝ,
        (∀ B : BoundedBorel V, ∀ o, IntegrableOn (fun x => F x o) B.1 volume) →
        (∀ B : BoundedBorel V, ∀ o, IntegrableOn (fun x => G x o) B.1 volume) →
        (∀ j o, ∫ x in (T j).1, F x o = ∫ x in (T j).1, G x o) →
        localIntegrals V F = localIntegrals V G := by
      intro F G hF hG h
      have hae : ∀ᵐ x ∂(volume.restrict V), ∀ o, F x o = G x o :=
        ae_all_iff.mpr fun o => hT _ _ (fun B => hF B o) (fun B => hG B o) fun j => h j o
      exact localIntegrals_congr_of_ae (hae.mono fun x hx => funext hx)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      let k' : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      refine ⟨hvalues _ _ (hstint k hk ω) (hstint k hk ω') fun j o =>
        (congrFun (congrFun (congrFun hf k') j) o).symm, ?_, ?_⟩
      · exact hDLsep _ _ (hlab k hk ω) (hlab k hk ω') fun j =>
          (congrFun (congrFun hl k') j).symm
      · exact hDPsep _ _ (hpen k hk ω) (hpen k hk ω') fun j =>
          (congrFun (congrFun hp k') j).symm
    · intro k hk z hz
      exact iff_of_eq (congrFun (congrFun he ⟨k, Nat.lt_succ_of_le hk⟩) ⟨z, hz⟩).symm
    · exact hvalues _ _ (hupint ω) (hupint ω') fun j o => (congrFun (congrFun hu j) o).symm
    · have h : ∀ᵐ x ∂(volume.restrict V), ∀ i i', ω.1.a x i i' = ω'.1.a x i i' :=
        ae_all_iff.mpr fun i => ae_all_iff.mpr fun i' =>
          hT _ _ (fun B => integrableOn_realization_a hLam ω i i' B.2.2.1)
            (fun B => integrableOn_realization_a hLam ω' i i' B.2.2.1) fun j =>
              (congrFun (congrFun (congrFun haa j) i) i').symm
      refine h.mono fun x hx => ?_
      ext i i'
      exact hx i i'
    · intro k hk
      have h : ∀ᵐ x ∂(volume.restrict V), ∀ i, ω.1.b k x i = ω'.1.b k x i :=
        ae_all_iff.mpr fun i =>
          hT _ _ (fun B => integrableOn_realization_b ω k i B.2.2.1)
            (fun B => integrableOn_realization_b ω' k i B.2.2.1) fun j =>
              (congrFun (congrFun (congrFun hbb ⟨k, Nat.lt_succ_of_le hk⟩) j) i).symm
      exact h.mono fun x hx => funext hx

end IsotropicDrift.Construction

end
