/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.H10
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.H1.Mean
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Compact interior bounds for the unit trace

Connectedness propagates the positive branch of the local Harnack dichotomy
in Section 13. Compactness makes the resulting local bounds uniform
on the support of the drift.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Filter Set

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift

variable {d : ℕ} {W : Set (Vec d)}

private theorem not_ae_eq_zero_of_unit_trace (hd : 3 ≤ d) (hW : IsOpen W)
    (hfin : volume W ≠ ⊤) (hvol : volume W ≠ 0) {u : H1Function W}
    (htrace : MemH10 W (fun x => u x - 1)) :
    ¬ (∀ᵐ x ∂volumeOn W, u x = 0) := by
  intro hz
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hfin
  obtain ⟨v, hv⟩ := htrace
  have hval : v.toFun =ᵐ[volumeOn W] (H1Function.const (-1) : H1Function W).toFun := by
    filter_upwards [hz] with x hx
    rw [congrFun hv x]
    change u x - 1 = -1
    rw [hx, zero_sub]
  have hg := grad_ae_eq_of_ae_eq hW v.toH1Function _ hval
  have hn : ‖v.gradMemL2.toHilbertVectorLp‖ = 0 := by
    apply sq_eq_zero_iff.mp
    rw [← setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp v.gradMemL2]
    apply integral_eq_zero_of_ae
    filter_upwards [hg] with x hx
    change v.grad x = 0 at hx
    simp [hx, vecNormSq, vecDot]
  have hfalse : ∀ᵐ _x ∂volumeOn W, False := by
    filter_upwards [hval, ae_eq_zero_of_grad_norm_zero hd v hn] with x hx hy
    have he : (-1 : ℝ) = 0 := hx.symm.trans hy
    exact neg_ne_zero.mpr one_ne_zero he
  have hv0 : volumeOn W (univ : Set (Vec d)) = 0 := by
    simpa only [ae_iff, not_false_eq_true, ofPred_true] using hfalse
  exact hvol (by simpa only [volumeOn, Measure.restrict_apply_univ] using hv0)

private theorem local_range_of_preconnected (hW : IsPreconnected W) {u : Vec d → ℝ}
    (hne : ¬ (∀ᵐ x ∂volumeOn W, u x = 0))
    (hloc : ∀ x ∈ W, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      ((∀ᵐ y ∂volumeOn V, u y = 0) ∨
        ∃ l k : ℝ, 0 < l ∧ ∀ᵐ y ∂volumeOn V, u y ∈ Icc l k)) :
    ∀ x ∈ W, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      ∃ l k : ℝ, 0 < l ∧ ∀ᵐ y ∂volumeOn V, u y ∈ Icc l k := by
  let Z := {V : Set (Vec d) | IsOpen V ∧ V ⊆ W ∧ ∀ᵐ y ∂volumeOn V, u y = 0}
  let P := {V : Set (Vec d) | IsOpen V ∧ V ⊆ W ∧
    ∃ l k : ℝ, 0 < l ∧ ∀ᵐ y ∂volumeOn V, u y ∈ Icc l k}
  have hZ : IsOpen (⋃ V : Z, (V : Set (Vec d))) := isOpen_iUnion fun V => V.2.1
  have hP : IsOpen (⋃ V : P, (V : Set (Vec d))) := isOpen_iUnion fun V => V.2.1
  have hdisj : Disjoint (⋃ V : Z, (V : Set (Vec d))) (⋃ V : P, (V : Set (Vec d))) := by
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨V, hx⟩ := mem_iUnion.mp hx
    obtain ⟨V', hy⟩ := mem_iUnion.mp hy
    let S := V.1 ∩ V'.1
    have hS : IsOpen S := V.2.1.inter V'.2.1
    have hSne : S.Nonempty := ⟨x, hx, hy⟩
    let : NeBot (ae (volumeOn S)) := ae_neBot.mpr fun h =>
      (hS.measure_pos volume hSne).ne' (Measure.restrict_eq_zero.mp h)
    obtain ⟨l, k, hl, hk⟩ := V'.2.2.2
    have hzero : ∀ᵐ y ∂volumeOn S, u y = 0 :=
      ae_mono (Measure.restrict_mono_set volume (inter_subset_left : S ⊆ V.1)) V.2.2.2
    have hpos : ∀ᵐ y ∂volumeOn S, u y ∈ Icc l k :=
      ae_mono (Measure.restrict_mono_set volume (inter_subset_right : S ⊆ V'.1)) hk
    obtain ⟨y, h₀, h₁⟩ := (hzero.and hpos).exists
    exact (not_le_of_gt hl) (h₀ ▸ h₁.1)
  have hcov : W ⊆ (⋃ V : Z, (V : Set (Vec d))) ∪ ⋃ V : P, (V : Set (Vec d)) := by
    intro x hx
    obtain ⟨V, hV, hxV, hVW, hz | hp⟩ := hloc x hx
    · exact Or.inl (mem_iUnion.mpr ⟨⟨V, hV, hVW, hz⟩, hxV⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨V, hV, hVW, hp⟩, hxV⟩)
  rcases hW.subset_or_subset hZ hP hdisj hcov with hAll | hAll
  · exfalso
    apply hne
    obtain ⟨I, hI, hcov⟩ := (HereditarilyLindelofSpace.isLindelof W).elim_countable_subcover
      (fun V : Z => V.1) (fun V => V.2.1) hAll
    exact ae_mono (Measure.restrict_mono_set volume hcov)
      ((ae_restrict_biUnion_iff _ hI _).mpr fun V _ => V.2.2.2)
  · intro x hx
    obtain ⟨V, hxV⟩ := mem_iUnion.mp (hAll hx)
    exact ⟨V.1, V.2.1, hxV, V.2.2.1, V.2.2.2⟩

/-- For a unit-trace function on a connected domain, the alternatives from
the paper give strictly positive uniform bounds on every compact interior set. -/
theorem ae_range_on_compact_of_unit_trace (hd : 3 ≤ d) (hW : IsOpen W)
    (hWconn : IsPreconnected W) (hfin : volume W ≠ ⊤) (hvol : volume W ≠ 0) (u : H1Function W)
    (htrace : MemH10 W (fun x => u x - 1))
    (hloc : ∀ x ∈ W, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
      ((∀ᵐ y ∂volumeOn V, u y = 0) ∨
        ∃ l k : ℝ, 0 < l ∧ ∀ᵐ y ∂volumeOn V, u y ∈ Icc l k))
    {K : Set (Vec d)} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ l k : ℝ, 0 < l ∧ l ≤ 1 ∧ 1 ≤ k ∧ ∀ᵐ x ∂volumeOn K, u x ∈ Icc l k := by
  classical
  have hpos := local_range_of_preconnected hWconn
    (not_ae_eq_zero_of_unit_trace hd hW hfin hvol htrace) hloc
  choose V hV hxV _ l k hl hr using fun x : K => hpos x (hKW x.2)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV _⟩)
  by_cases hne : s.Nonempty
  · let a := min 1 (s.inf' hne l)
    let b := max 1 (s.sup' hne k)
    obtain ⟨x, _, hmin⟩ := Finset.exists_mem_eq_inf' hne l
    refine ⟨a, b, lt_min zero_lt_one (hmin.symm ▸ hl x),
      min_le_left _ _, le_max_left _ _, ?_⟩
    apply ae_mono (Measure.restrict_mono_set volume hs)
    refine (ae_restrict_biUnion_finset_iff V s _).mpr fun x hx => (hr x).mono fun y hy => ?_
    exact ⟨((min_le_right _ _).trans (Finset.inf'_le l hx)).trans hy.1,
      hy.2.trans ((Finset.le_sup' k hx).trans (le_max_right _ _))⟩
  · have hs0 := Finset.not_nonempty_iff_eq_empty.mp hne
    have hK0 : K = ∅ := by simpa only [hs0, Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
      subset_empty_iff] using hs
    exact ⟨1, 1, zero_lt_one, le_rfl, le_rfl, by simp [hK0, volumeOn]⟩

end IsotropicDrift.Foundations.UnitCore
