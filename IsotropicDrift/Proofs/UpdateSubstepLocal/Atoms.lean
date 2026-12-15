/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateMaskLocal.Agree
public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.UpdateSubstepLocal.Induction
import IsotropicDrift.Foundations.Blackwell.Coordinates
import IsotropicDrift.Foundations.Blackwell.RecordsAgree

/-!
# Pointwise determinacy from the local rules (H1) (Section 6, Section 11)

Two realizations whose data through level `m` agree a.e. on `V` are not separated by `F_m(V)`;
hence a local rule takes the same values at them. From (H1): the state of stage `k` on an open
bounded set is determined within `12 r_k`, and the good events within `30 r_k`, so agreement of
two realizations on `V^{(30 r_n)}` through level `m_n` gives `AgreeBelow` on `V`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ} {Lam : ℝ} {m : ℕ}

/-- The two realizations agree a.e. on `V` through level `m`. -/
@[expose] def SubLocRealAgree (m : ℕ) (V : Set (Vec d)) (ω ω' : Realization d) : Prop :=
  ω.a =ᵐ[volume.restrict V] ω'.a ∧ ∀ k ≤ m, ω.b k =ᵐ[volume.restrict V] ω'.b k

theorem SubLocRealAgree.mono {m' : ℕ} {V V' : Set (Vec d)} {ω ω' : Realization d}
    (h : SubLocRealAgree m V ω ω') (hV : V' ⊆ V) (hm : m' ≤ m) :
    SubLocRealAgree m' V' ω ω' :=
  ⟨ae_restrict_of_ae_restrict_of_subset hV h.1,
    fun k hk => ae_restrict_of_ae_restrict_of_subset hV (h.2 k (hk.trans hm))⟩

/-- An `F_m(V)`-measurable quantity takes the same value at realizations which agree on `V`
through level `m`. -/
theorem subLoc_eq_of_measurable {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    {V : Set (Vec d)} {f : RealSpace d Lam → β} (hf : Measurable[realSigmaOn Lam m V] f)
    {ω ω' : RealSpace d Lam} (h : SubLocRealAgree m V ω.1 ω'.1) : f ω = f ω' := by
  have hs := hf (MeasurableSet.singleton (f ω'))
  exact (mem_iff_mem_of_ae_eq_of_measurableSet_realSigmaOn h.1 h.2 hs).mpr rfl

/-- A label is a measurable singleton. -/
theorem subLoc_measurableSet_label (β : Label d) : MeasurableSet ({β} : Set (Label d)) := by
  refine ⟨{β.toTuple}, MeasurableSet.singleton _, ?_⟩
  ext γ
  refine ⟨fun h => ?_, fun h => by rw [mem_singleton_iff.mp h]; rfl⟩
  have h' : γ.toTuple = β.toTuple := h
  obtain ⟨c, r, k⟩ := γ
  obtain ⟨c', r', k'⟩ := β
  simp only [Label.toTuple, Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  rfl

/-- A pending entry is a measurable singleton. -/
theorem subLoc_measurableSet_pending (e : PendingEntry d) :
    MeasurableSet ({e} : Set (PendingEntry d)) := by
  classical
  have hT : Measurable (PendingEntry.toTuple (d := d)) :=
    measurable_iff_comap_le.mpr le_sup_left
  have hC (B : Set (Vec d)) (hB : MeasurableSet B) :
      Measurable (PendingEntry.siteCount (d := d) B) :=
    measurable_iff_comap_le.mpr (le_trans (le_iSup₂
      (f := fun (B : Set (Vec d)) (_ : MeasurableSet B) =>
        MeasurableSpace.comap (PendingEntry.siteCount B) inferInstance) B hB) le_sup_right)
  have hone (f : PendingEntry d) (x : Vec d) :
      PendingEntry.siteCount {x} f = 1 ↔ x ∈ f.owner.sites := by
    unfold PendingEntry.siteCount
    constructor
    · intro h
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h
      have hy' := Finset.mem_singleton_self y
      simp only [← hy, Finset.mem_filter, mem_singleton_iff] at hy'
      exact hy'.2 ▸ hy'.1
    · intro hx
      refine Finset.card_eq_one.mpr ⟨x, ?_⟩
      ext y
      simp only [Finset.mem_filter, mem_singleton_iff, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
  have hall (f : PendingEntry d) : PendingEntry.siteCount univ f = f.owner.sites.card := by
    unfold PendingEntry.siteCount
    refine congrArg Finset.card (Finset.ext fun y => ?_)
    simp only [Finset.mem_filter, mem_univ, and_true]
  have heq : ({e} : Set (PendingEntry d)) =
      PendingEntry.toTuple ⁻¹' {e.toTuple} ∩
        (⋂ x ∈ (e.owner.sites : Set (Vec d)),
          PendingEntry.siteCount {x} ⁻¹' {1}) ∩
        PendingEntry.siteCount univ ⁻¹' {e.owner.sites.card} := by
    ext f
    constructor
    · intro hf
      rw [mem_singleton_iff.mp hf]
      exact ⟨⟨rfl, mem_iInter₂.mpr fun x hx => (hone e x).mpr hx⟩, hall e⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hsub : e.owner.sites ⊆ f.owner.sites := fun x hx =>
        (hone f x).mp (mem_iInter₂.mp h2 x hx)
      have hcard : f.owner.sites.card = e.owner.sites.card := (hall f).symm.trans h3
      have hsites : e.owner.sites = f.owner.sites := Finset.eq_of_subset_of_card_le hsub hcard.le
      have h1' : f.toTuple = e.toTuple := h1
      obtain ⟨k, ⟨date, sites⟩, c, r⟩ := e
      obtain ⟨k', ⟨date', sites'⟩, c', r'⟩ := f
      simp only [PendingEntry.toTuple, Prod.mk.injEq] at h1'
      obtain ⟨hk, rfl, rfl, rfl⟩ := h1'
      obtain rfl : sites = sites' := hsites
      obtain rfl : k = k' := by
        cases k <;> cases k' <;> simp at hk ⊢
      rfl
  rw [heq]
  refine ((hT (MeasurableSet.singleton _)).inter
    (MeasurableSet.biInter e.owner.sites.finite_toSet.countable fun x _ =>
      hC {x} (MeasurableSet.singleton x) (MeasurableSet.singleton 1))).inter
    (hC univ MeasurableSet.univ (MeasurableSet.singleton _))

/-- Two sets whose counts in every singleton agree are equal. -/
theorem subLoc_set_eq_of_counts {α : Type*} {A B : Set α}
    (h : ∀ x, (A ∩ {x}).encard = (B ∩ {x}).encard) : A = B := by
  have key {A B : Set α} (h : ∀ x, (A ∩ {x}).encard = (B ∩ {x}).encard) : A ⊆ B := by
    intro x hx
    have h1 : (A ∩ {x}).encard ≠ 0 := by
      rw [Ne, encard_eq_zero]
      exact Set.Nonempty.ne_empty ⟨x, hx, rfl⟩
    rw [h x, Ne, encard_eq_zero] at h1
    obtain ⟨y, hyB, hy⟩ := nonempty_iff_ne_empty.mpr h1
    exact mem_singleton_iff.mp hy ▸ hyB
  exact Subset.antisymm (key h) (key fun x => (h x).symm)

/-- **(H1) for the state, pointwise**: a local state rule has the same fields (a.e.), labels and
pending entries on the open bounded set `U` at two realizations which agree on `U^{(R)}`. -/
theorem subLoc_state_agree {st : Realization d → State d} {R : ℝ}
    (hst : IsLocalState Lam m R st) {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {ω ω' : RealSpace d Lam}
    (h : SubLocRealAgree m (thicken R U) ω.1 ω'.1)
    (hrep : (st ω.1).fields.IsRepresentative) (hrep' : (st ω'.1).fields.IsRepresentative) :
    (∀ᵐ x ∂(volume.restrict U),
        (st ω.1).fields.rho x = (st ω'.1).fields.rho x ∧
        (st ω.1).fields.drho x = (st ω'.1).fields.drho x ∧
        (st ω.1).fields.h x = (st ω'.1).fields.h x ∧
        ∀ i j, (st ω.1).fields.dh i j x = (st ω'.1).fields.dh i j x) ∧
      labelsMeeting U (st ω.1).labels = labelsMeeting U (st ω'.1).labels ∧
      pendingMeeting U (st ω.1).pending = pendingMeeting U (st ω'.1).pending := by
  obtain ⟨hf, hl, hp⟩ := hst U hU hUb
  refine ⟨FieldPair.IsRepresentative.ae_agree_of_localIntegrals_eq hU hrep hrep' ?_,
    subLoc_set_eq_of_counts fun β => ?_, subLoc_set_eq_of_counts fun e => ?_⟩
  · funext E i
    exact subLoc_eq_of_measurable
      (f := fun ω : RealSpace d Lam => localIntegrals U (st ω.1).fields.values E i)
      ((measurable_pi_apply i).comp ((measurable_pi_apply E).comp hf)) h
  · exact subLoc_eq_of_measurable (hl _ (subLoc_measurableSet_label β)) h
  · exact subLoc_eq_of_measurable (hp _ (subLoc_measurableSet_pending e)) h

/-- **(H1) for the events, pointwise.** -/
theorem subLoc_events_agree {E : (Fin d → ℤ) → Realization d → Prop} {R : ℝ}
    (hE : IsLocalEvents Lam m R E) {y : Fin d → ℤ} {ω ω' : RealSpace d Lam}
    (h : SubLocRealAgree m (cube (latticePoint y) (2 * R)) ω.1 ω'.1) :
    E y ω.1 ↔ E y ω'.1 :=
  mem_iff_mem_of_ae_eq_of_measurableSet_realSigmaOn h.1 h.2 (hE y)

/-- Points of the cube `y + 2R □₀` are within sup distance `R` of `y`. -/
theorem subLoc_cube_subset_thicken {R : ℝ} (hR : 0 < R) {y : Vec d} {V : Set (Vec d)}
    (hy : y ∈ V) : cube y (2 * R) ⊆ thicken R V := by
  intro x hx
  refine Or.inr ⟨y, hy, (dist_pi_lt_iff hR).mpr fun i => ?_⟩
  have h : x i ∈ Ioo (y i - 2 * R / 2) (y i + 2 * R / 2) := hx i (mem_univ i)
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith only [h.1]
  · linarith only [h.2]

theorem subLoc_isBounded_thicken (R : ℝ) {U : Set (Vec d)} (hU : Bornology.IsBounded U) :
    Bornology.IsBounded (thicken R U) := by
  refine hU.union ?_
  refine (hU.thickening (δ := R)).subset fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := hx
  exact Metric.mem_thickening_iff.mpr ⟨y, hy, hxy⟩

/-- **`AgreeBelow` from agreement of the realizations** (H1): two realizations which agree a.e.
on `V^{(30 r_n)}` through level `m_n` have histories which agree on the open bounded set `V`
below the update of step `n`. -/
theorem subLoc_agreeBelow_of_realAgree {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hRun : IsRunUpTo p kit P X run (n + 1))
    (hInd : ∀ i ≤ n, InductionHypothesis p kit P X run i) {ω ω' : RealSpace d p.Lam}
    {V : Set (Vec d)} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hm : ∀ k ≤ n, p.S.m k ≤ p.S.m n) (hr : ∀ k ≤ n, p.S.r k ≤ p.S.r n)
    (hr0 : ∀ k, 0 < p.S.r k)
    (h : SubLocRealAgree (p.S.m n) (thicken (30 * p.S.r n) V) ω.1 ω'.1) :
    (RepairCtx.ofRun p (good p kit run) run ω.1).AgreeBelow
      (RepairCtx.ofRun p (good p kit run) run ω'.1) V n := by
  have hVsub : V ⊆ thicken (30 * p.S.r n) V := subLoc_subset_thicken _ _
  refine ⟨fun k hk => ?_, ae_restrict_of_ae_restrict_of_subset hVsub h.1,
    fun m hm' => ae_restrict_of_ae_restrict_of_subset hVsub (h.2 m hm')⟩
  have hrk := hr k hk
  have hrk0 := hr0 k
  have hI := hInd k hk
  have h12 : SubLocRealAgree (p.S.m k) (thicken (12 * p.S.r k) V) ω.1 ω'.1 :=
    h.mono (subLoc_thicken_mono (by linarith only [hrk, hrk0]) Subset.rfl) (hm k hk)
  obtain ⟨hs1, hs2, hs3⟩ := subLoc_state_agree hI.h1_state.1 hV hVb h12
    (hRun.state_representative k (hk.trans (Nat.le_succ n)) ω.1)
    (hRun.state_representative k (hk.trans (Nat.le_succ n)) ω'.1)
  refine ⟨hs1, hs2, hs3, fun y hy => ?_⟩
  refine subLoc_events_agree hI.h1_events.1 (h.mono ?_ (hm k hk))
  exact (subLoc_cube_subset_thicken (by positivity) hy).trans
    (subLoc_thicken_mono (by linarith only [hrk, hrk0]) Subset.rfl)

end IsotropicDrift.Construction

end
