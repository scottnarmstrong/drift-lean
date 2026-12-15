/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Topology.Bases

/-!
# Measurable existential quantifiers over configurations, and chains of balls

Tools for the Borel dependence of the pending material on the state (Section 10).
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace IsotropicDrift.Construction

/-- An open condition on a parameter and the mark of a member of a family is measurable after
quantifying over the member, as soon as hits of measurable mark sets are measurable. -/
theorem measurableSet_exists_mark_isOpen {Ω ι X Z : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {p : Ω → X} (hp : Measurable p) {F : Ω → Set ι} (g : ι → Z)
    (hF : ∀ E : Set Z, MeasurableSet E → MeasurableSet {ω | ∃ e ∈ F ω, g e ∈ E})
    {O : Set (X × Z)} (hO : IsOpen O) :
    MeasurableSet {ω | ∃ e ∈ F ω, (p ω, g e) ∈ O} := by
  let U (b : countableBasis Z) : Set X := ⋃₀ {A | IsOpen A ∧ A ×ˢ b.val ⊆ O}
  have hU (b : countableBasis Z) : IsOpen (U b) := isOpen_sUnion fun A hA => hA.1
  have hbox (b : countableBasis Z) : U b ×ˢ b.val ⊆ O := by
    rintro ⟨u, z⟩ ⟨hu, hz⟩
    obtain ⟨A, hA, huA⟩ := mem_sUnion.mp hu
    exact hA.2 ⟨huA, hz⟩
  have he : {ω | ∃ e ∈ F ω, (p ω, g e) ∈ O} =
      ⋃ b : countableBasis Z, (p ⁻¹' U b) ∩ {ω | ∃ e ∈ F ω, g e ∈ b.val} := by
    ext ω
    constructor
    · rintro ⟨e, he, hpe⟩
      obtain ⟨A, V, hA, hV, hpA, heV, hAV⟩ := isOpen_prod_iff.mp hO (p ω) (g e) hpe
      obtain ⟨B, hB, heB, hBV⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open heV hV
      exact mem_iUnion.mpr ⟨⟨B, hB⟩, mem_sUnion.mpr
        ⟨A, ⟨hA, fun _ h => hAV ⟨h.1, hBV h.2⟩⟩, hpA⟩, e, he, heB⟩
    · intro h
      obtain ⟨b, h1, e, he, heb⟩ := mem_iUnion.mp h
      exact ⟨e, he, hbox b ⟨h1, heb⟩⟩
  rw [he]
  have : Countable (countableBasis Z) := (countable_countableBasis Z).to_subtype
  exact MeasurableSet.iUnion fun b => (hp (hU b).measurableSet).inter
    (hF _ ((isBasis_countableBasis Z).isOpen b.property).measurableSet)

/-- A Borel condition is measurable after quantifying over a finite measurable
configuration. -/
theorem measurableSet_exists_mem_finite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {F : α → Set β} (hfin : ∀ a, (F a).Finite)
    (hF : ∀ E : Set β, MeasurableSet E → Measurable fun a => (F a ∩ E).encard)
    {G : Set (α × β)} (hG : MeasurableSet G) :
    MeasurableSet {a | ∃ b ∈ F a, (a, b) ∈ G} := by
  classical
  have happ (a : α) (E : Set β) (hE : MeasurableSet E) :
      (Measure.count.restrict (F a)) E = ((F a ∩ E).encard : ENNReal) := by
    rw [Measure.restrict_apply hE, inter_comm,
      Measure.count_apply ((hfin a).measurableSet.inter hE)]
  have hcast : Measurable (fun m : ℕ∞ => (m : ENNReal)) := measurable_of_countable _
  let κ : Kernel α β := ⟨fun a => Measure.count.restrict (F a),
    Measure.measurable_of_measurable_coe _ fun E hE => by
      simp only [happ _ E hE]
      exact hcast.comp (hF E hE)⟩
  have hlevel (n : ℕ) : MeasurableSet {a | (F a).encard = n} := by
    have h := (hF univ MeasurableSet.univ) (measurableSet_singleton (n : ℕ∞))
    simp only [inter_univ] at h
    exact h
  let κn (n : ℕ) : Kernel α β := Kernel.piecewise (hlevel n) κ 0
  have hfinite (n : ℕ) : IsFiniteKernel (κn n) := by
    refine ⟨⟨n, ENNReal.natCast_lt_top n, fun a => ?_⟩⟩
    change (if a ∈ {a | (F a).encard = n} then κ a else (0 : Kernel α β) a) univ ≤ n
    split
    · rename_i h
      change (Measure.count.restrict (F a)) univ ≤ n
      rw [happ a univ MeasurableSet.univ, inter_univ, show (F a).encard = n from h]
      exact le_of_eq rfl
    · simp only [zero_apply, Measure.coe_zero, Pi.zero_apply, zero_le]
  have hsum : κ = Kernel.sum κn := by
    ext a E hE
    rw [Kernel.sum_apply' _ _ hE]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (F a).encard = n :=
      ⟨(F a).ncard, ((hfin a).cast_ncard_eq).symm⟩
    rw [tsum_eq_single n]
    · change _ = (if a ∈ {a | (F a).encard = n} then κ a else (0 : Kernel α β) a) E
      rw [ite_eq_left (show a ∈ {a | (F a).encard = n} from hn)]
    · intro m hm
      change (if a ∈ {a | (F a).encard = m} then κ a else (0 : Kernel α β) a) E = 0
      rw [ite_eq_right (show a ∉ {a | (F a).encard = m} from fun h =>
        hm (by exact_mod_cast (show (F a).encard = m from h).symm.trans hn))]
      simp only [zero_apply, Measure.coe_zero, Pi.zero_apply]
  have : ∀ n, IsSFiniteKernel (κn n) := fun n => by
    have := hfinite n
    infer_instance
  have : IsSFiniteKernel κ := hsum ▸ Kernel.isSFiniteKernel_sum
  have hm := Kernel.measurable_kernel_prodMk_left (κ := κ) hG
  have he : {a | ∃ b ∈ F a, (a, b) ∈ G} = {a | κ a (Prod.mk a ⁻¹' G) = 0}ᶜ := by
    ext a
    have hE : MeasurableSet (Prod.mk a ⁻¹' G) := measurable_prodMk_left hG
    change _ ↔ ¬ (Measure.count.restrict (F a)) (Prod.mk a ⁻¹' G) = 0
    rw [happ a _ hE, ENat.toENNReal_eq_zero, encard_eq_zero, ← ne_eq,
      ← nonempty_iff_ne_empty]
    rfl
  rw [he]
  exact (hm (measurableSet_singleton 0)).compl

variable {d : ℕ}

/-- Two points lie in one component of a union of balls exactly when a finite chain of
intersecting balls joins them. -/
theorem mem_component_ballsUnion_iff_chain (Bs : Set (LBall d)) (u v : PDE.Vec d) :
    v ∈ connectedComponentIn (ballsUnion Bs) u ↔
      ∃ k : ℕ, ∃ t : Fin (k + 1) → LBall d, (∀ i, t i ∈ Bs) ∧ u ∈ (t 0).ball ∧
        v ∈ (t (Fin.last k)).ball ∧
        ∀ i : Fin k, ((t i.castSucc).ball ∩ (t i.succ).ball).Nonempty := by
  have hsub {B : LBall d} (hB : B ∈ Bs) : B.ball ⊆ ballsUnion Bs := fun _ hx =>
    mem_ballsUnion_iff.mpr ⟨B, hB, hx⟩
  have hpre (B : LBall d) : IsPreconnected B.ball := eBall_preconnected _ _
  constructor
  · intro hv
    let A : Set (PDE.Vec d) := {v | ∃ k : ℕ, ∃ t : Fin (k + 1) → LBall d, (∀ i, t i ∈ Bs) ∧
      u ∈ (t 0).ball ∧ v ∈ (t (Fin.last k)).ball ∧
      ∀ i : Fin k, ((t i.castSucc).ball ∩ (t i.succ).ball).Nonempty}
    change v ∈ A
    have hA : IsOpen A := by
      rw [isOpen_iff_forall_mem_open]
      rintro w ⟨k, t, ht, h0, hw, hc⟩
      exact ⟨(t (Fin.last k)).ball, fun x hx => ⟨k, t, ht, h0, hx, hc⟩, eBall_isOpen _ _, hw⟩
    have hC : IsOpen (ballsUnion Bs \ A) := by
      rw [isOpen_iff_forall_mem_open]
      rintro w ⟨hw, hwA⟩
      obtain ⟨B, hB, hwB⟩ := mem_ballsUnion_iff.mp hw
      refine ⟨B.ball, fun x hx => ⟨hsub hB hx, ?_⟩, eBall_isOpen _ _, hwB⟩
      rintro ⟨k, t, ht, h0, hxl, hc⟩
      refine hwA ⟨k + 1, Fin.snoc t B, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rwa [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]
          exact ht j
      · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
        exact h0
      · rwa [Fin.snoc_last]
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
          exact ⟨x, hxl, hx⟩
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hc j
    have huW : u ∈ ballsUnion Bs := by
      by_contra h
      rw [connectedComponentIn_eq_empty h] at hv
      exact hv.elim
    have huA : u ∈ A := by
      obtain ⟨B, hB, huB⟩ := mem_ballsUnion_iff.mp huW
      exact ⟨0, fun _ => B, fun _ => hB, huB, huB, fun i => i.elim0⟩
    have hcomp : connectedComponentIn (ballsUnion Bs) u ⊆ A := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hA hC
        disjoint_sdiff_right (fun x hx => ?_) ⟨u, mem_connectedComponentIn huW, huA⟩
      by_cases h : x ∈ A
      · exact Or.inl h
      · exact Or.inr ⟨connectedComponentIn_subset _ _ hx, h⟩
    exact hcomp hv
  · rintro ⟨k, t, ht, h0, hv, hc⟩
    have huW : u ∈ ballsUnion Bs := hsub (ht 0) h0
    have hall (i : Fin (k + 1)) : (t i).ball ⊆ connectedComponentIn (ballsUnion Bs) u := by
      induction i using Fin.induction with
      | zero => exact (hpre _).subset_connectedComponentIn h0 (hsub (ht 0))
      | succ i ih =>
        obtain ⟨w, hw, hw'⟩ := hc i
        rw [connectedComponentIn_eq (ih hw)]
        exact (hpre _).subset_connectedComponentIn hw' (hsub (ht _))
    exact hall _ hv

end IsotropicDrift.Construction

end
