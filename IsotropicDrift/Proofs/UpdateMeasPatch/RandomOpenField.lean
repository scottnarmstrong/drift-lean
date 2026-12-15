/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MeasFields.Field
public import IsotropicDrift.Foundations.MeasFields.OpenFamily
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A field cut off to a random open set is a measurable random field

Let `U ω` be a measurable family of open sets and `Θ ω` a field integrable on `U ω` whose integrals
over every *fixed* bounded Borel set `E` are measurable in `ω` (this is how the Borel clauses of
the kit control their outputs, which are only specified on `U ω`).  Then the cut-off
`1_{U ω} Θ ω` is a measurable random field: its integral over a box is the limit of its integrals
over `Q ∩ V_N(ω)`, where `V_N(ω)` is the union of the first `N` rational boxes contained in `U ω`,
and each of these is a finite case distinction among fixed Borel sets.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace IsotropicDrift.Proofs.UpdateMeasPatch

open IsotropicDrift.Foundations.MeasFields

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- **Cutting a field off to a random open set preserves measurability.** -/
theorem measField_indicator_randomOpen {U : Ω → Set (PDE.Vec d)} (hU : MeasOpenSet U)
    {Θ : Ω → PDE.Vec d → ℝ} (hΘi : ∀ ω, IntegrableOn (Θ ω) (U ω) volume)
    (hΘm : ∀ E : Set (PDE.Vec d), MeasurableSet E → Bornology.IsBounded E →
      Measurable fun ω => ∫ x in E, Θ ω x) :
    MeasField (fun ω => (U ω).indicator (Θ ω)) := by
  classical
  have hUm : ∀ ω, MeasurableSet (U ω) := fun ω => (hU.isOpen ω).measurableSet
  refine measField_of_ratBox (fun ω => ?_) fun a b => ?_
  · exact ((hΘi ω).integrable_indicator (hUm ω)).locallyIntegrable
  -- enumeration of the rational boxes
  obtain ⟨e, he⟩ := exists_surjective_nat ((Fin d → ℚ) × (Fin d → ℚ))
  let bx : ℕ → Set (PDE.Vec d) := fun m => ratBox (e m).1 (e m).2
  -- the finite index set of the first `N` boxes contained in `U ω`
  let IN : ℕ → Ω → Finset ℕ := fun N ω => (Finset.range N).filter fun m => bx m ⊆ U ω
  let V : ℕ → Ω → Set (PDE.Vec d) := fun N ω => ⋃ m ∈ IN N ω, bx m
  have hbxm : ∀ m, MeasurableSet (bx m) := fun m => measurableSet_ratBox _ _
  have hVm : ∀ N ω, MeasurableSet (V N ω) := fun N ω =>
    Finset.measurableSet_biUnion _ fun m _ => hbxm m
  have hVmono : ∀ ω, Monotone fun N => V N ω := by
    intro ω M N hMN x hx
    simp only [V, IN, mem_iUnion, Finset.mem_filter, Finset.mem_range] at hx ⊢
    obtain ⟨m, ⟨hm, hsub⟩, hxm⟩ := hx
    exact ⟨m, ⟨lt_of_lt_of_le hm hMN, hsub⟩, hxm⟩
  have hVU : ∀ ω, ⋃ N, V N ω = U ω := by
    intro ω
    refine Subset.antisymm (iUnion_subset fun N x hx => ?_) (fun x hx => ?_)
    · simp only [V, IN, mem_iUnion, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨m, ⟨_, hsub⟩, hxm⟩ := hx
      exact hsub hxm
    · obtain ⟨a', b', hmem, hsub⟩ := exists_ratBox_mem_subset (hU.isOpen ω) hx
      obtain ⟨m, hm⟩ := he (a', b')
      have hbm : bx m = ratBox a' b' := by simp only [bx, hm]
      refine mem_iUnion.2 ⟨m + 1, ?_⟩
      simp only [V, IN, mem_iUnion, Finset.mem_filter, Finset.mem_range]
      have hxm : x ∈ bx m := by
        rw [hbm]
        exact ⟨fun i => (hmem i).1.le, fun i => (hmem i).2.le⟩
      exact ⟨m, ⟨Nat.lt_succ_self m, by rw [hbm]; exact hsub⟩, hxm⟩
  -- the integrals over `Q ∩ V_N ω` are measurable
  have hfN : ∀ N, Measurable fun ω => ∫ x in ratBox a b ∩ V N ω, Θ ω x := by
    intro N
    have hG : ∀ I : Finset ℕ, Measurable fun ω => ∫ x in ratBox a b ∩ ⋃ m ∈ I, bx m, Θ ω x :=
      fun I => hΘm _ ((measurableSet_ratBox a b).inter
        (Finset.measurableSet_biUnion _ fun m _ => hbxm m))
        ((isCompact_ratBox a b).isBounded.subset inter_subset_left)
    have hev : ∀ I : Finset ℕ, MeasurableSet {ω | IN N ω = I} := by
      intro I
      have h : {ω | IN N ω = I} = ⋂ m, {ω | (m < N ∧ bx m ⊆ U ω) ↔ m ∈ I} := by
        ext ω
        simp only [IN, mem_ofPred_eq, mem_iInter, Finset.ext_iff, Finset.mem_filter,
          Finset.mem_range]
      rw [h]
      refine MeasurableSet.iInter fun m => ?_
      have hbs : MeasurableSet {ω | bx m ⊆ U ω} := hU.measurableSet_ratBox_subset _ _
      by_cases hmN : m < N <;> by_cases hmI : m ∈ I
      · have h' : {ω | (m < N ∧ bx m ⊆ U ω) ↔ m ∈ I} = {ω | bx m ⊆ U ω} := by
          ext ω; simp [hmN, hmI]
        rw [h']; exact hbs
      · have h' : {ω | (m < N ∧ bx m ⊆ U ω) ↔ m ∈ I} = {ω | bx m ⊆ U ω}ᶜ := by
          ext ω; simp [hmN, hmI]
        rw [h']; exact hbs.compl
      · have h' : {ω | (m < N ∧ bx m ⊆ U ω) ↔ m ∈ I} = ∅ := by
          ext ω; simp [hmN, hmI]
        rw [h']; exact MeasurableSet.empty
      · have h' : {ω | (m < N ∧ bx m ⊆ U ω) ↔ m ∈ I} = univ := by
          ext ω; simp [hmN, hmI]
        rw [h']; exact MeasurableSet.univ
    have hsum : (fun ω => ∫ x in ratBox a b ∩ V N ω, Θ ω x) = fun ω =>
        ∑ I ∈ (Finset.range N).powerset, if IN N ω = I then
          ∫ x in ratBox a b ∩ ⋃ m ∈ I, bx m, Θ ω x else 0 := by
      funext ω
      rw [Finset.sum_eq_single_of_mem (IN N ω)
        (Finset.mem_powerset.2 (Finset.filter_subset _ _))]
      · simp only [ite_true, V]
      · intro I _ hI
        exact ite_eq_right_iff.2 fun h => absurd h.symm hI
    rw [hsum]
    exact Finset.measurable_sum _ fun I _ => Measurable.ite (hev I) (hG I) measurable_const
  have hlim : ∀ ω, Tendsto (fun N => ∫ x in ratBox a b ∩ V N ω, Θ ω x) atTop
      (𝓝 (∫ x in ratBox a b, (U ω).indicator (Θ ω) x)) := by
    intro ω
    have h1 := tendsto_setIntegral_of_monotone (μ := volume) (f := Θ ω)
      (s := fun N => ratBox a b ∩ V N ω)
      (fun N => (measurableSet_ratBox a b).inter (hVm N ω))
      (fun M N hMN => inter_subset_inter_right _ (hVmono ω hMN))
      (((hΘi ω).mono_set (by rw [← inter_iUnion, hVU ω]; exact inter_subset_right)))
    rw [← inter_iUnion, hVU ω] at h1
    rw [setIntegral_indicator (hUm ω)]
    exact h1
  exact measurable_of_tendsto_metrizable hfN (tendsto_pi_nhds.2 hlim)

end IsotropicDrift.Proofs.UpdateMeasPatch

end
