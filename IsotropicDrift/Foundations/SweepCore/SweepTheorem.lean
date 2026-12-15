/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.SweepConclusions
import IsotropicDrift.Foundations.SweepCore.SweepLinearity
import IsotropicDrift.Foundations.SweepCore.SweepLocality
import IsotropicDrift.Foundations.SweepCore.SweepCovariance
import IsotropicDrift.Foundations.SweepCore.BorelPotentials
import IsotropicDrift.Foundations.SweepCore.BorelActive
import IsotropicDrift.Foundations.SweepCore.BorelField

/-!
# Skew potentials with estimates off the holes

Proposition `p.sweep` (Section 8, proof Section 8), clauses (i)–(iv),
for the potentials built by the generation sweep. The geometric facts on
the removed sets of the holes which the printed proof quotes are explicit
hypotheses:

* `U` is a hierarchy at stage `n + 1`: positive radii, generations in
  `{9, …, n+1}` and local finiteness (Section 7);
* the pair is increasing, `U ⊆ V` (Section 7);
* every ball of `U` is a root or attached to its parents
  (Definition `d.attached`(i), Section 7; p.enlargement(a), Section 7);
* every sweep ball of `U` lies in `V` (p.enlargement(b),(c), Section 7,
  used at Section 8);
* the doubled balls of one generation of `U` are disjoint
  (l.hierarchy(a), used at Section 8).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d : ℕ}

/-- The skew correction `Q` of Section 8, with the argument list of
`SweepSpec`. It does not depend on the balls of `V`. -/
@[expose] noncomputable def sweepSkewQ : ℕ → Set (Label d) → Set (Label d) → Vec d → ℝ →
    SweepDomain → Set (Vec d) → (Vec d → Vec d) → Vec d → Mat d :=
  fun n Us _ c R dom VA J => (sweepPotentials n Us c R dom VA J).1

/-- The potential `Θ` of Section 8, with the argument list of
`SweepSpec`. It does not depend on the balls of `V`. -/
@[expose] noncomputable def sweepSkewTheta : ℕ → Set (Label d) → Set (Label d) → Vec d → ℝ →
    SweepDomain → Set (Vec d) → (Vec d → Vec d) → Vec d → Mat d :=
  fun n Us _ c R dom VA J => (sweepPotentials n Us c R dom VA J).2

/-- The data of the Borel clause: balls of `U` and `V`, center, radius,
domain case and field. -/
private abbrev SweepData (d : ℕ) :=
  Set (Label d) × Set (Label d) × Vec d × ℝ × (Unit ⊕ ℝ) × (Vec d → Vec d)

@[reducible] private noncomputable def sweepDataSigma (d : ℕ) : MeasurableSpace (SweepData d) :=
  MeasurableSpace.prod ballsSigma (MeasurableSpace.prod ballsSigma
    (MeasurableSpace.prod inferInstance (MeasurableSpace.prod inferInstance
      (MeasurableSpace.prod inferInstance (fieldsSigma (Fin d))))))

private structure SweepCoordinates {A : Type*} [MeasurableSpace A] (f : A → SweepData d) :
    Prop where
  us : Measurable[inferInstance, ballsSigma] fun a => (f a).1
  vs : Measurable[inferInstance, ballsSigma] fun a => (f a).2.1
  center : Measurable fun a => (f a).2.2.1
  radius : Measurable fun a => (f a).2.2.2.1
  case : Measurable fun a => (f a).2.2.2.2.1
  field : ∀ E i, Measurable fun a => localIntegrals univ (f a).2.2.2.2.2 E i

private theorem sweepCoordinates_val (D : Set (SweepData d)) :
    @SweepCoordinates d D (MeasurableSpace.comap Subtype.val (sweepDataSigma d))
      Subtype.val := by
  let : MeasurableSpace D := MeasurableSpace.comap Subtype.val (sweepDataSigma d)
  have h₀ : Measurable[inferInstance, sweepDataSigma d] (Subtype.val : D → SweepData d) :=
    Measurable.of_comap_le le_rfl
  let m₅ : MeasurableSpace ((Unit ⊕ ℝ) × (Vec d → Vec d)) :=
    MeasurableSpace.prod inferInstance (fieldsSigma (Fin d))
  let m₄ : MeasurableSpace (ℝ × (Unit ⊕ ℝ) × (Vec d → Vec d)) :=
    MeasurableSpace.prod inferInstance m₅
  let m₃ : MeasurableSpace (Vec d × ℝ × (Unit ⊕ ℝ) × (Vec d → Vec d)) :=
    MeasurableSpace.prod inferInstance m₄
  let m₂ : MeasurableSpace (Set (Label d) × Vec d × ℝ × (Unit ⊕ ℝ) × (Vec d → Vec d)) :=
    MeasurableSpace.prod ballsSigma m₃
  have h₁ : Measurable[inferInstance, ballsSigma] fun a : D => a.1.1 :=
    (@measurable_fst _ _ ballsSigma m₂).comp h₀
  have h₁' : Measurable[inferInstance, m₂] fun a : D => a.1.2 :=
    (@measurable_snd _ _ ballsSigma m₂).comp h₀
  have h₂ : Measurable[inferInstance, ballsSigma] fun a : D => a.1.2.1 :=
    (@measurable_fst _ _ ballsSigma m₃).comp h₁'
  have h₂' : Measurable[inferInstance, m₃] fun a : D => a.1.2.2 :=
    (@measurable_snd _ _ ballsSigma m₃).comp h₁'
  have h₃ : Measurable fun a : D => a.1.2.2.1 := (@measurable_fst _ _ _ m₄).comp h₂'
  have h₃' : Measurable[inferInstance, m₄] fun a : D => a.1.2.2.2 :=
    (@measurable_snd _ _ _ m₄).comp h₂'
  have h₄ : Measurable fun a : D => a.1.2.2.2.1 := (@measurable_fst _ _ _ m₅).comp h₃'
  have h₄' : Measurable[inferInstance, m₅] fun a : D => a.1.2.2.2.2 :=
    (@measurable_snd _ _ _ m₅).comp h₃'
  have h₅ : Measurable fun a : D => a.1.2.2.2.2.1 :=
    (@measurable_fst _ _ _ (fieldsSigma (Fin d))).comp h₄'
  have h₆ : Measurable[inferInstance, fieldsSigma (Fin d)] fun a : D => a.1.2.2.2.2.2 :=
    (@measurable_snd _ _ _ (fieldsSigma (Fin d))).comp h₄'
  have h₇ : Measurable[fieldsSigma (Fin d), inferInstance]
      (localIntegrals (ι := Fin d) (univ : Set (Vec d))) := Measurable.of_comap_le le_rfl
  refine ⟨h₁, h₂, h₃, h₄, h₅, fun E i => ?_⟩
  exact (measurable_pi_apply i).comp ((measurable_pi_apply E).comp (h₇.comp h₆))

/-- The admissibility facts used by the Borel argument. -/
private def SweepAdmissible (n : ℕ) (select : SweepData d → Set (Vec d)) (a : SweepData d) :
    Prop :=
  SweepInput a.1 a.2.1 a.2.2.1 a.2.2.2.1 (sweepDomainOf a.2.2.2.2.1) (select a) a.2.2.2.2.2 ∧
    IsHierarchy (n + 1) a.1 ∧ ballsSet a.1 ⊆ ballsSet a.2.1 ∧
    ∀ β ∈ a.1, sweepBall n β ⊆ ballsSet a.2.1

private theorem isBorelIn_sweepPotentials (hd : 0 < d) (n : ℕ)
    (select : SweepData d → Set (Vec d)) (D : Set (SweepData d))
    (hD : ∀ a ∈ D, SweepAdmissible n select a)
    (hM : let : MeasurableSpace D := MeasurableSpace.comap Subtype.val (sweepDataSigma d)
      ∃ M : Set (D × Vec d), MeasurableSet M ∧
        ∀ a : D, {x | (a, x) ∈ M} =ᵐ[volume] select a.1) :
    IsBorelIn (sweepDataSigma d) D (fun a x (ij : Fin d × Fin d) =>
        (sweepPotentials n a.1 a.2.2.1 a.2.2.2.1 (sweepDomainOf a.2.2.2.2.1) (select a)
          a.2.2.2.2.2).1 x ij.1 ij.2) ∧
      IsBorelIn (sweepDataSigma d) D (fun a x (ij : Fin d × Fin d) =>
        (sweepPotentials n a.1 a.2.2.1 a.2.2.2.1 (sweepDomainOf a.2.2.2.2.1) (select a)
          a.2.2.2.2.2).2 x ij.1 ij.2) := by
  let : MeasurableSpace D := MeasurableSpace.comap Subtype.val (sweepDataSigma d)
  obtain ⟨M, hMm, hMe⟩ := hM
  have h := sweepCoordinates_val D
  exact measurable_localIntegrals_sweepPotentials (A := D) (n := n) hd
    (Us := fun a => a.1.1) (Vs := fun a => a.1.2.1) h.us
    (fun a => (hD a.1 a.2).2.1) (fun a => (hD a.1 a.2).2.2.1) (fun a => (hD a.1 a.2).2.2.2)
    h.center h.radius h.case (J := fun a => a.1.2.2.2.2.2) h.field
    (VA := fun a => select a.1) (fun a => (hD a.1 a.2).1) hMm hMe

/-- A prescribed active union with Borel local integrals has a jointly
measurable version. -/
private theorem exists_set_of_prescribed (n : ℕ) (select : SweepData d → Set (Vec d))
    (D : Set (SweepData d)) (hD : ∀ a ∈ D, SweepAdmissible n select a)
    (hsel : IsBorelIn (ι := Unit) (sweepDataSigma d) univ
      (fun a x _ => (select a).indicator (fun _ => (1 : ℝ)) x)) :
    let : MeasurableSpace D := MeasurableSpace.comap Subtype.val (sweepDataSigma d)
    ∃ M : Set (D × Vec d), MeasurableSet M ∧
      ∀ a : D, {x | (a, x) ∈ M} =ᵐ[volume] select a.1 := by
  intro m
  let J (a : D) (x : Vec d) (_ : Unit) : ℝ := (select a.1).indicator (fun _ => (1 : ℝ)) x
  have hι : @Measurable D (univ : Set (SweepData d)) m
      (MeasurableSpace.comap Subtype.val (sweepDataSigma d))
      (fun a => ⟨a.1, mem_univ _⟩) := by
    apply Measurable.of_comap_le
    rw [MeasurableSpace.comap_comp]
    exact le_rfl
  have hJ (E : BoundedBorel (univ : Set (Vec d))) (i : Unit) :
      Measurable (fun a : D => localIntegrals univ (J a) E i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply E).comp (Measurable.comp hsel hι))
  have hLp (a : D) (i : Unit) :
      MemLp (fun x => J a x i) ∞ (volume.restrict (univ : Set (Vec d))) := by
    have ho : IsOpen (select a.1) := isOpen_activeUnion (hD a.1 a.2).1.2.1
    refine memLp_top_of_bound
      (measurable_const.indicator ho.measurableSet).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    refine (norm_indicator_le_norm_self (fun _ => (1 : ℝ)) x).trans ?_
    exact norm_one.le
  obtain ⟨F, hF, hFe⟩ := exists_joint_field_representative (A := D) (p := ∞) le_top
    (V := fun _ => (univ : Set (Vec d))) (J := J) (fun _ => isOpen_univ)
    (MeasurableSet.univ.preimage measurable_snd) hJ hLp
  refine ⟨{q | F q () = 1},
    measurableSet_eq_fun ((measurable_pi_apply ()).comp hF) measurable_const, fun a => ?_⟩
  have h := hFe a
  rw [Measure.restrict_univ] at h
  refine Filter.eventuallyEqSet_iff.mpr ?_
  filter_upwards [h] with x hx
  rw [hx]
  change (select a.1).indicator (fun _ => (1 : ℝ)) x = 1 ↔ x ∈ select a.1
  by_cases hxs : x ∈ select a.1
  · simp only [indicator_of_mem hxs, hxs]
  · simp only [indicator_of_notMem hxs, zero_ne_one, hxs]

/-- The canonical active union of Section 8. -/
@[reducible] private noncomputable def canonicalSelect (a : SweepData d) : Set (Vec d) :=
  activeUnion a.1 a.2.1 a.2.2.1 a.2.2.2.1 (sweepDomainOf a.2.2.2.2.1) a.2.2.2.2.2

private theorem exists_set_of_canonical (hd : 0 < d) (n : ℕ) (D : Set (SweepData d))
    (hD : ∀ a ∈ D, SweepAdmissible n canonicalSelect a) :
    let : MeasurableSpace D := MeasurableSpace.comap Subtype.val (sweepDataSigma d)
    ∃ M : Set (D × Vec d), MeasurableSet M ∧
      ∀ a : D, {x | (a, x) ∈ M} =ᵐ[volume] canonicalSelect a.1 := by
  intro m
  have h := sweepCoordinates_val D
  let V (a : D) := sweepBprime a.1.2.2.1 (sweepDomainOf a.1.2.2.2.2.1)
  have hVm : MeasurableSet {q : D × Vec d | q.2 ∈ V q.1} :=
    measurableSet_sweepBprime_family h.center h.case
  have hp : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * d by omega)
  obtain ⟨F, hF, hFe⟩ := exists_joint_field_representative (A := D) hp (V := V)
    (J := fun a => a.1.2.2.2.2.2) (fun a => isOpen_sweepBprime _ _) hVm h.field
    (fun a => (hD a.1 a.2).1.1.2.1)
  let r (a : D) : ℝ := Sum.elim (fun _ => a.1.2.2.2.1) id a.1.2.2.2.2.1
  have hr : Measurable r := by
    have hs : Measurable fun q : ℝ × (Unit ⊕ ℝ) => Sum.elim (fun _ => q.1) id q.2 := by
      have he : (fun q : ℝ × (Unit ⊕ ℝ) => Sum.elim (fun _ => q.1) id q.2) =
          fun q => Sum.elim (fun _ : Unit => (0 : ℝ)) id q.2 +
            Sum.elim (fun _ : Unit => (1 : ℝ)) (fun _ => 0) q.2 * q.1 := by
        funext q
        rcases q.2 with u | s
        · simp only [Sum.elim_inl, zero_add, one_mul]
        · simp only [Sum.elim_inr, id_eq, zero_mul, add_zero]
      rw [he]
      exact ((measurable_const.sumElim measurable_id).comp measurable_snd).add
        (((measurable_const.sumElim measurable_const).comp measurable_snd).mul measurable_fst)
    exact hs.comp (h.radius.prodMk h.case)
  have hrel (a : D) : sweepRelevantBalls a.1.2.2.1 a.1.2.2.2.1
      (sweepDomainOf a.1.2.2.2.2.1) a.1.2.1 = labelsMeeting (eBall a.1.2.2.1 (r a)) a.1.2.1 := by
    unfold r
    rcases a.1.2.2.2.2.1 with u | s <;> rfl
  have hFJ (a : D) :
      let W := ballsSet (sweepRelevantBalls a.1.2.2.1 a.1.2.2.2.1
        (sweepDomainOf a.1.2.2.2.2.1) a.1.2.1)
      ∀ x ∈ W ∩ closure (eBall a.1.2.2.1 a.1.2.2.2.1),
        a.1.2.2.2.2.2 =ᵐ[volume.restrict (connectedComponentIn W x)] fun y => F (a, y) := by
    intro W x hx
    have hW : W ⊆ ballsSet a.1.2.1 := by
      intro y hy
      obtain ⟨β, hy⟩ := mem_iUnion.mp hy
      obtain ⟨hβ, hy⟩ := mem_iUnion.mp hy
      exact mem_iUnion₂.mpr ⟨β, hβ.1, hy⟩
    have hsub : connectedComponentIn W x ⊆ V a := by
      have hset := (hD a.1 a.2).1.1
      refine (connectedComponentIn_mono x hW).trans ?_
      have hx' : x ∈ ballsSet a.1.2.1 ∩ closure (eBall a.1.2.2.1 a.1.2.2.2.1) :=
        ⟨hW hx.1, hx.2⟩
      unfold V
      revert hset
      generalize sweepDomainOf a.1.2.2.2.2.1 = dom
      intro hset
      cases dom
      · exact subset_univ _
      · exact hset.2.2.2.2 x hx'
    exact (hFe a).symm.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub))
  refine ⟨_, exists_measurableSet_activeUnion (A := D) (Us := fun a => a.1.1)
    (Vs := fun a => a.1.2.1) h.us h.vs h.center h.radius hr
    (dom := fun a => sweepDomainOf a.1.2.2.2.2.1) hrel (J := fun a => a.1.2.2.2.2.2) hF hFJ,
    fun a => Filter.EventuallyEq.rfl⟩

/-- **Proposition `p.sweep`** (Section 8), clauses (i)–(iv), conditional on
the geometry of the removed sets listed in the module docstring.

A constant `C = C(d)` is fixed first. For every kit constant at least `C`
and every parameter set whose increasing pairs satisfy the five geometric
facts, the potentials `sweepSkewQ`, `sweepSkewTheta` satisfy `SweepSpec`:
(i) `Q ∈ W^{1,2d}_0(V_A)`, `Θ ∈ W^{1,2d}(B)`, `∇·Θ = J`, with the outward
zero trace and compact support; (ii) `J̃ = J` off `W_A` and the bounds with
`2^{C(n+10)^2}` for `p ∈ {2, 2d}`; (iii) the kernel and supremum bounds;
(iv) linearity, locality, covariance and Borel dependence. -/
theorem sweep_core (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : KitConstants d, C ≤ κ.C → ∀ p : ConstructionParams d,
      (κ.Standing p → ∀ n Us Vs, IsIncreasingPairBalls p n Us Vs →
        IsHierarchy (n + 1) Us) →
      (κ.Standing p → ∀ n Us Vs, IsIncreasingPairBalls p n Us Vs →
        ballsSet Us ⊆ ballsSet Vs) →
      (κ.Standing p → ∀ n Us Vs, IsIncreasingPairBalls p n Us Vs →
        AttachedClauseI (varthetaD d) (nominalList Us)) →
      (κ.Standing p → ∀ n Us Vs, IsIncreasingPairBalls p n Us Vs →
        ∀ β ∈ Us, sweepBall n β ⊆ ballsSet Vs) →
      (κ.Standing p → ∀ n Us Vs, IsIncreasingPairBalls p n Us Vs →
        ∀ β ∈ Us, ∀ γ ∈ Us, β ≠ γ → β.generation = γ.generation →
          Disjoint (eBall β.center (2 * β.radius)) (eBall γ.center (2 * γ.radius))) →
      SweepSpec κ p sweepSkewQ sweepSkewTheta := by
  have hd₀ : 0 < d := by omega
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨C, hC, hconcl⟩ := sweepPotentials_concl hd
  refine ⟨C, hC, ?_⟩
  intro κ hκ p hHier hIncl hAttach hContain hSep hStanding n
  refine ⟨fun Us Vs hpair c R dom VA => ?_, ?_⟩
  · have hn : 8 ≤ n := hpair.1
    have hU := hHier hStanding n Us Vs hpair
    have hUV := hIncl hStanding n Us Vs hpair
    have hA := hAttach hStanding n Us Vs hpair
    have hB := hContain hStanding n Us Vs hpair
    have hS := hSep hStanding n Us Vs hpair
    refine ⟨fun J hJ => hconcl κ hκ n Us Vs hn hU hUV hA hB hS hJ,
      fun J J' a hJ hJ' => sweepPotentials_add_smul hd hn hU hUV hA hB hS hJ hJ' a,
      fun Us' Vs' hpair' hrel _ J J' hJ he => ?_,
      fun O hO z J hJ => sweepPotentials_covariant hO z hd₂ hU hUV hA hB hS hJ⟩
    exact sweepPotentials_local hd₀ hU (hHier hStanding n Us' Vs' hpair') hB hJ hrel he
  · intro SD m domain borel
    have hfacts (select : SweepData d → Set (Vec d)) (a : SweepData d)
        (hpair : IsIncreasingPairBalls p n a.1 a.2.1)
        (hI : SweepInput a.1 a.2.1 a.2.2.1 a.2.2.2.1 (sweepDomainOf a.2.2.2.2.1) (select a)
          a.2.2.2.2.2) : SweepAdmissible n select a :=
      ⟨hI, hHier hStanding n _ _ hpair, hIncl hStanding n _ _ hpair,
        hContain hStanding n _ _ hpair⟩
    constructor
    · let D : Set (SweepData d) := {a | IsIncreasingPairBalls p n a.1 a.2.1 ∧
        SweepInput a.1 a.2.1 a.2.2.1 a.2.2.2.1 (sweepDomainOf a.2.2.2.2.1) (canonicalSelect a)
          a.2.2.2.2.2}
      have hD (a : SweepData d) (ha : a ∈ D) : SweepAdmissible n canonicalSelect a :=
        hfacts _ a ha.1 ha.2
      exact isBorelIn_sweepPotentials hd₀ n canonicalSelect D hD
        (exists_set_of_canonical hd₀ n D hD)
    · intro select hselect
      let D : Set (SweepData d) := {a | IsIncreasingPairBalls p n a.1 a.2.1 ∧
        SweepInput a.1 a.2.1 a.2.2.1 a.2.2.2.1 (sweepDomainOf a.2.2.2.2.1) (select a)
          a.2.2.2.2.2}
      have hD (a : SweepData d) (ha : a ∈ D) : SweepAdmissible n select a :=
        hfacts _ a ha.1 ha.2
      exact isBorelIn_sweepPotentials hd₀ n select D hD
        (exists_set_of_prescribed n select D hD hselect)

end IsotropicDrift.Foundations.SweepCore

end
