/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.SweepConclusions
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.SweepCore.BorelCalculus
import IsotropicDrift.Foundations.SweepCore.BorelKernels
import IsotropicDrift.Foundations.SweepCore.BorelField
import IsotropicDrift.Foundations.SweepCore.BorelOpenGeometry
import IsotropicDrift.Foundations.SweepCore.BorelIterate
import IsotropicDrift.Foundations.SweepCore.GlobalIteration
import IsotropicDrift.Foundations.SweepCore.LocalIteration
import IsotropicDrift.Foundations.SweepCore.SweepLocality
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-!
# Borel dependence of the sweep potentials

The two potentials of Section 8 are Borel functions of the data
(Section 8). The incoming field enters through its local integrals and
the active union through a jointly measurable set which agrees with it
up to null sets.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {A : Type*} [MeasurableSpace A] {d n : ℕ}

private theorem subset_activeUnion_of_diff_null {Us Vs : Set (Label d)} {c : Vec d} {R : ℝ}
    {J : Vec d → Vec d} {VA : Set (Vec d)} (hA : IsActiveUnion Us Vs c R J VA)
    (hUV : ballsSet Us ⊆ ballsSet Vs) {β : Label d} (hβ : β ∈ Us) (hb : 0 < β.radius)
    (h : volume (eBall β.center β.radius \ VA) = 0) : eBall β.center β.radius ⊆ VA := by
  have he := GoodLambda.eBall_eq_roundBall β.center hb
  have hpos : 0 < volume (eBall β.center β.radius) := by
    rw [he]
    exact volume_euclideanBall_pos _ hb
  have hne : (eBall β.center β.radius ∩ VA).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hn
    rw [hn.sdiff_eq_left] at h
    exact hpos.ne' h
  obtain ⟨y, hy, hyA⟩ := hne
  obtain ⟨F, hF, _, rfl⟩ := hA
  obtain ⟨C, hC, hyC⟩ := mem_sUnion.mp hyA
  obtain ⟨x, _, rfl⟩ := hF C hC
  have hcon : IsPreconnected (eBall β.center β.radius) := by
    rw [he]
    exact (convex_euclideanBall _ _).isPreconnected
  have hsub : eBall β.center β.radius ⊆ ballsSet Vs :=
    fun z hz => hUV (mem_iUnion₂.mpr ⟨β, hβ, hz⟩)
  refine (hcon.subset_connectedComponentIn hy hsub).trans ?_
  rw [← connectedComponentIn_eq hyC]
  exact subset_sUnion_of_mem hC

/-- The domain case recorded by the sum, as in `SweepSpec`. -/
@[expose] def sweepDomainOf : Unit ⊕ ℝ → SweepDomain :=
  fun r => r.elim (fun _ => .outward) .inward

/-- The observation domain of a measurably varying sweep configuration has
a Borel membership relation. -/
theorem measurableSet_sweepBprime_family {c : A → Vec d} (hc : Measurable c)
    {r : A → Unit ⊕ ℝ} (hr : Measurable r) :
    MeasurableSet {q : A × Vec d | q.2 ∈ sweepBprime (c q.1) (sweepDomainOf (r q.1))} := by
  let t : A → ℝ := fun a => Sum.elim (fun _ => (0 : ℝ)) id (r a)
  have ht : Measurable t := (measurable_const.sumElim measurable_id).comp hr
  have he : {q : A × Vec d | q.2 ∈ sweepBprime (c q.1) (sweepDomainOf (r q.1))} =
      (Prod.fst ⁻¹' (r ⁻¹' range Sum.inl)) ∪
        ((Prod.fst ⁻¹' (r ⁻¹' range Sum.inr)) ∩ {q : A × Vec d | q.2 ∈ eBall (c q.1) (t q.1)}) := by
    ext q
    change q.2 ∈ sweepBprime (c q.1) (sweepDomainOf (r q.1)) ↔
      r q.1 ∈ range Sum.inl ∨ r q.1 ∈ range Sum.inr ∧ q.2 ∈ eBall (c q.1) (t q.1)
    unfold t
    rcases r q.1 with u | s
    · exact ⟨fun _ => Or.inl ⟨u, rfl⟩, fun _ => mem_univ _⟩
    · constructor
      · exact fun h => Or.inr ⟨⟨s, rfl⟩, h⟩
      · rintro (⟨u, hu⟩ | ⟨_, h⟩)
        · exact absurd hu Sum.inl_ne_inr
        · exact h
  rw [he]
  exact ((hr measurableSet_range_inl).preimage measurable_fst).union
    (((hr measurableSet_range_inr).preimage measurable_fst).inter
      (measurableSet_eBall_family hc ht))

/-- The observation domain is open. -/
theorem isOpen_sweepBprime (c : Vec d) (dom : SweepDomain) : IsOpen (sweepBprime c dom) := by
  cases dom
  · exact isOpen_univ
  · exact isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const

private theorem measurable_family_sweepObserve {c : A → Vec d} {ρ : A → ℝ} (hc : Measurable c)
    (hρ : Measurable ρ) {r : A → Unit ⊕ ℝ} (hr : Measurable r) {G : A × Vec d → Vec d}
    (hG : Measurable G) {Q : A → Vec d → Mat d} {i j : Fin d}
    (hQ : Measurable fun q : A × Vec d => Q q.1 q.2 i j) :
    Measurable (fun q : A × Vec d => sweepObserve (c q.1) (ρ q.1) (sweepDomainOf (r q.1))
      (fun y => G (q.1, y)) (Q q.1) q.2 i j) := by
  have hθ := measurable_family_roundDensity (d := d) hc hρ
  have hI := measurable_family_inwardHomotopy hc hρ hθ hG i j
  have hR := measurable_family_roundHomotopy hc hρ hθ hG i j
  have hS : MeasurableSet {q : A × Vec d | r q.1 ∈ range Sum.inl} :=
    (hr measurableSet_range_inl).preimage measurable_fst
  let : DecidablePred (· ∈ {q : A × Vec d | r q.1 ∈ range Sum.inl}) := Classical.decPred _
  have heq : (fun q : A × Vec d => sweepObserve (c q.1) (ρ q.1) (sweepDomainOf (r q.1))
      (fun y => G (q.1, y)) (Q q.1) q.2 i j) =
      {q : A × Vec d | r q.1 ∈ range Sum.inl}.piecewise
        ((fun q => Bogovskii.roundHomotopy (c q.1) (ρ q.1)
          (fun y => Bogovskii.scaledRoundDensity (c q.1) (ρ q.1)
            (NewtonGreen.radialMollifier (d := d) (1 / 8)) y)
          (fun y => G (q.1, y)) q.2 i j) + fun q => Q q.1 q.2 i j)
        ((fun q => NeumannForms.inwardHomotopy (c q.1) (ρ q.1)
          (fun y => Bogovskii.scaledRoundDensity (c q.1) (ρ q.1)
            (NewtonGreen.radialMollifier (d := d) (1 / 8)) y)
          (fun y => G (q.1, y)) q.2 i j) + fun q => Q q.1 q.2 i j) := by
    funext q
    rcases hq : r q.1 with u | s
    · have hdom : sweepDomainOf (Sum.inl u : Unit ⊕ ℝ) = .outward := rfl
      rw [piecewise_eq_of_mem _ _ _ (show q ∈ {q : A × Vec d | r q.1 ∈ range Sum.inl} from
        ⟨u, hq.symm⟩), hdom]
      rfl
    · have hdom : sweepDomainOf (Sum.inr s : Unit ⊕ ℝ) = .inward s := rfl
      rw [piecewise_eq_of_notMem _ _ _ (show q ∉ {q : A × Vec d | r q.1 ∈ range Sum.inl} from
        fun ⟨_, h⟩ => Sum.inl_ne_inr (h.trans hq)), hdom]
      rfl
  rw [heq]
  exact Measurable.piecewise hS (hR.add hQ) (hI.add hQ)

/-- The local integrals of both potentials of Section 8 are measurable in
the data, for any Borel choice of the active union. -/
theorem measurable_localIntegrals_sweepPotentials (hd : 0 < d) {Us Vs : A → Set (Label d)}
    (hUs : Measurable[inferInstance, ballsSigma] Us) (hU : ∀ a, IsHierarchy (n + 1) (Us a))
    (hUV : ∀ a, ballsSet (Us a) ⊆ ballsSet (Vs a))
    (hContain : ∀ a, ∀ β ∈ Us a, sweepBall n β ⊆ ballsSet (Vs a))
    {c : A → Vec d} {ρ : A → ℝ} (hc : Measurable c) (hρ : Measurable ρ)
    {r : A → Unit ⊕ ℝ} (hr : Measurable r) {J : A → Vec d → Vec d}
    (hJ : ∀ E i, Measurable (fun a => localIntegrals univ (J a) E i))
    {VA : A → Set (Vec d)}
    (hI : ∀ a, SweepInput (Us a) (Vs a) (c a) (ρ a) (sweepDomainOf (r a)) (VA a) (J a))
    {M : Set (A × Vec d)} (hM : MeasurableSet M)
    (hMe : ∀ a, {x | (a, x) ∈ M} =ᵐ[volume] VA a) :
    Measurable (fun a => localIntegrals (univ : Set (Vec d)) (fun x (ij : Fin d × Fin d) =>
        (sweepPotentials n (Us a) (c a) (ρ a) (sweepDomainOf (r a)) (VA a) (J a)).1
          x ij.1 ij.2)) ∧
      Measurable (fun a => localIntegrals (univ : Set (Vec d)) (fun x (ij : Fin d × Fin d) =>
        (sweepPotentials n (Us a) (c a) (ρ a) (sweepDomainOf (r a)) (VA a) (J a)).2
          x ij.1 ij.2)) := by
  let V (a : A) := sweepBprime (c a) (sweepDomainOf (r a))
  have hVm : MeasurableSet {q : A × Vec d | q.2 ∈ V q.1} :=
    measurableSet_sweepBprime_family hc hr
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  obtain ⟨F, hF, hFe⟩ := exists_joint_field_representative hp (V := V) (J := J)
    (fun a => isOpen_sweepBprime _ _) hVm hJ (fun a => (hI a).1.2.1)
  have hBound (a : A) : Bornology.IsBounded (VA a) := bounded_activeUnion (hI a)
  have hsel (β : A → Label d) (T : Set A) (hT : MeasurableSet T)
      (hβc : Measurable fun a => (β a).center) (hβr : Measurable fun a => (β a).radius)
      (hβ : ∀ a ∈ T, β a ∈ Us a) :
      MeasurableSet {a | a ∈ T ∧ eBall (β a).center (β a).radius ⊆ VA a} := by
    have he : {a | a ∈ T ∧ eBall (β a).center (β a).radius ⊆ VA a} =
        T ∩ {a | volume (eBall (β a).center (β a).radius \ {x | (a, x) ∈ M}) = 0} := by
      ext a
      refine and_congr_right fun ha => ?_
      change eBall (β a).center (β a).radius ⊆ VA a ↔
        volume (eBall (β a).center (β a).radius \ {x | (a, x) ∈ M}) = 0
      rw [measure_congr (ae_eq_set_sdiff (ae_eq_refl _) (hMe a))]
      refine ⟨fun h => by rw [sdiff_eq_empty.mpr h, measure_empty], fun h => ?_⟩
      exact subset_activeUnion_of_diff_null (hI a).2.1 (hUV a) (hβ a ha)
        ((hU a).1 _ (hβ a ha)).1 h
    rw [he]
    refine hT.inter (measurableSet_eq_fun (measurable_volume_family
      (S := fun a => eBall (β a).center (β a).radius \ {x | (a, x) ∈ M}) ?_) measurable_const)
    exact (measurableSet_eBall_family hβc hβr).diff hM
  obtain ⟨H, hH, hHe, hQ⟩ := exists_joint_sweepIterate hd hUs hU hBound hsel hF (n - 7)
  let P (a : A) := (sweepIterate n (Us a) (VA a) univ (fun x => F (a, x)) (n - 7)).2
  -- identification of the potentials with the measurable representatives
  have hid (a : A) :
      (sweepPotentials n (Us a) (c a) (ρ a) (sweepDomainOf (r a)) (VA a) (J a)).1 = P a ∧
        (sweepPotentials n (Us a) (c a) (ρ a) (sweepDomainOf (r a)) (VA a) (J a)).2 =
          sweepObserve (c a) (ρ a) (sweepDomainOf (r a))
            (fun x => F (a, x) - H (a, x)) (P a) := by
    let J' := sweepInputRepresentative (V a) (J a)
    have hJm : AEMeasurable (J a) (volume.restrict (V a)) :=
      aemeasurable_pi_iff.2 fun i => ((hI a).1.2.1 i).aestronglyMeasurable.aemeasurable
    have hJF : (fun x => F (a, x)) =ᵐ[volume.restrict (V a)] J a := hFe a
    have hJ'F : J' =ᵐ[volume.restrict (V a)] fun x => F (a, x) :=
      (sweepInputRepresentative_ae hJm).symm.trans hJF.symm
    have hAV : VA a ⊆ V a := activeUnion_subset_sweepBprime (hI a).1 (hI a).2.1
    have hWV : sweepSet n (Us a) (VA a) ⊆ V a := by
      intro x hx
      obtain ⟨β, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hβ, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hβA, hxb⟩ := mem_iUnion.mp hx
      exact hAV (sweepBall_subset_activeUnion hd (hI a).2.1 β ((hU a).1 β hβ).1 hβA
        (hContain a β hβ) hxb)
    have h₁ := sweepAssembled_congr hd (hU a) (hBound a) rfl (fun _ _ _ => rfl) hWV
      (fun _ _ _ _ _ => rfl) hJ'F
    have h₂ := sweepAssembled_eq_global hd (hU a) (hBound a) (fun x => F (a, x))
    have hQeq : (sweepAssembled n (Us a) (VA a) J').2 = P a := h₁.2.trans h₂.2
    have hHeq : (sweepAssembled n (Us a) (VA a) J').1 =ᵐ[volume] fun x => H (a, x) :=
      h₁.1.trans (h₂.1.trans (hHe a).symm)
    refine ⟨hQeq, ?_⟩
    change sweepObserve (c a) (ρ a) (sweepDomainOf (r a))
      (fun x => J a x - (sweepAssembled n (Us a) (VA a) J').1 x)
      (sweepAssembled n (Us a) (VA a) J').2 = _
    rw [hQeq]
    apply sweepObserve_congr_ae
    have hB : euclideanBall (c a) (ρ a) ⊆ V a := by
      rw [← GoodLambda.eBall_eq_roundBall (c a) (hI a).1.1]
      have hset := (hI a).1
      change eBall (c a) (ρ a) ⊆ sweepBprime (c a) (sweepDomainOf (r a))
      revert hset
      generalize sweepDomainOf (r a) = dom
      intro hset
      cases dom
      · exact subset_univ _
      · exact fun _ hx => lt_trans hx hset.2.2.2.1
    filter_upwards [ae_mono (Measure.restrict_mono_set _ hB) hJF.symm,
      ae_restrict_of_ae hHeq] with x h h'
    rw [h, h']
  have hint {G : A × Vec d → ℝ} (hG : Measurable G) (E : BoundedBorel (univ : Set (Vec d))) :
      Measurable (fun a => ∫ x in E.1, G (a, x)) :=
    measurable_setIntegral_family (S := fun _ => E.1) (E.2.1.preimage measurable_snd) hG
  constructor
  · refine measurable_pi_iff.mpr fun E => measurable_pi_iff.mpr fun ij => ?_
    have he : (fun a => localIntegrals (univ : Set (Vec d)) (fun x (ij : Fin d × Fin d) =>
          (sweepPotentials n (Us a) (c a) (ρ a) (sweepDomainOf (r a)) (VA a) (J a)).1
            x ij.1 ij.2) E ij) = fun a => ∫ x in E.1, P a x ij.1 ij.2 := by
      funext a
      unfold localIntegrals
      rw [(hid a).1]
    rw [he]
    exact hint (hQ ij.1 ij.2) E
  · refine measurable_pi_iff.mpr fun E => measurable_pi_iff.mpr fun ij => ?_
    have hm := measurable_family_sweepObserve hc hρ hr (G := fun q => F q - H q) (hF.sub hH)
      (Q := P) (hQ ij.1 ij.2)
    have he : (fun a => localIntegrals (univ : Set (Vec d)) (fun x (ij : Fin d × Fin d) =>
          (sweepPotentials n (Us a) (c a) (ρ a) (sweepDomainOf (r a)) (VA a) (J a)).2
            x ij.1 ij.2) E ij) =
        fun a => ∫ x in E.1, sweepObserve (c a) (ρ a) (sweepDomainOf (r a))
          (fun y => F (a, y) - H (a, y)) (P a) x ij.1 ij.2 := by
      funext a
      unfold localIntegrals
      rw [(hid a).2]
    rw [he]
    exact hint hm E

end IsotropicDrift.Foundations.SweepCore

end
