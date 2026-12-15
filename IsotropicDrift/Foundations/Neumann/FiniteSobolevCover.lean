/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.RoundGradientLp
public import PDEFoundation.Sobolev.Ch4.Local
public import PDEFoundation.Sobolev.W1p.Algebra

/-!
# Patching Sobolev representatives on a finite open cover

For the second-order assertion in the Neumann problem, a cover of the compact closure
combines interior and reflected-boundary estimates. Uniqueness of weak
derivatives makes the coordinate descriptions agree on overlaps.
-/

public section

open MeasureTheory PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {U V : Set (Vec d)} {p : ℝ≥0∞}

private theorem hasWeakGradientOn_congr_ae {f F : Vec d → ℝ} {g G : Vec d → Vec d}
    (h : HasWeakGradientOn U f g) (hf : f =ᵐ[volumeOn U] F) (hg : g =ᵐ[volumeOn U] G) :
    HasWeakGradientOn U F G := by
  intro i φ hφ hφc hφs
  rw [← integral_congr_ae (hf.mono fun x hx => congrArg (· * fderiv ℝ φ x (basisVec i)) hx),
    ← integral_congr_ae (hg.mono fun x hx => congrArg (fun y : Vec d => y i * φ x) hx)]
  exact h i φ hφ hφc hφs

/-- Replace a Sobolev value representative by an almost-everywhere equal
function without changing its weak gradient. -/
def w1pOfAeEq {f : Vec d → ℝ} (u : W1pFunction U p) (hf : u.toFun =ᵐ[volumeOn U] f) :
    W1pFunction U p where
  toFun := f
  grad := u.grad
  memLp := u.memLp.ae_eq hf
  gradMemLp := u.gradMemLp
  hasWeakGradient := hasWeakGradientOn_congr_ae u.hasWeakGradient hf Filter.EventuallyEq.rfl

/-- The replacement has the chosen literal value function. -/
theorem w1pOfAeEq_toFun {f : Vec d → ℝ} (u : W1pFunction U p)
    (hf : u.toFun =ᵐ[volumeOn U] f) : (w1pOfAeEq u hf).toFun = f := by
  simp only [w1pOfAeEq]

private theorem ae_eq_grad_on_inter [Fact (1 ≤ p)] (hU : IsOpen U) (hV : IsOpen V)
    (u : W1pFunction U p) (v : W1pFunction V p) (h : u.toFun = v.toFun) :
    u.grad =ᵐ[volumeOn (U ∩ V)] v.grad := by
  have hO := hU.inter hV
  let u' := u.restrict hO inter_subset_left
  let v' := v.restrict hO inter_subset_right
  have hfun : u'.toFun = v'.toFun := h
  have hAE (i : Fin d) : (fun x => u'.grad x i) =ᵐ[volumeOn (U ∩ V)]
      (fun x => v'.grad x i) := by
    apply HasWeakPartialDerivOn.ae_eq hO
      (locallyIntegrableOn_of_locallyIntegrable_restrict (u'.locallyIntegrable_grad i))
      (locallyIntegrableOn_of_locallyIntegrable_restrict (v'.locallyIntegrable_grad i))
    · exact u'.hasWeakGradient i
    · rw [hfun]
      exact v'.hasWeakGradient i
  filter_upwards [ae_all_iff.mpr hAE] with x hx
  exact funext hx

/-- Two Sobolev representatives of the same function on overlapping open
sets determine a Sobolev representative on their union. -/
theorem memW1p_union [Fact (1 ≤ p)] (hU : IsOpen U) (hV : IsOpen V) {f : Vec d → ℝ}
    (hu : MemW1p U p f) (hv : MemW1p V p f) : MemW1p (U ∪ V) p f := by
  classical
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  let G := U.piecewise u.grad v.grad
  have hGu : G =ᵐ[volumeOn U] u.grad :=
    (ae_restrict_mem hU.measurableSet).mono fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hGv : G =ᵐ[volumeOn V] v.grad := by
    have he := ae_eq_grad_on_inter hU hV u v (hu.trans hv.symm)
    have hh : ∀ᵐ x ∂volumeOn V, x ∈ U → u.grad x = v.grad x := by
      apply (ae_restrict_iff' (μ := volumeOn V) hU.measurableSet).mp
      change ∀ᵐ x ∂(volume.restrict V).restrict U, u.grad x = v.grad x
      rw [Measure.restrict_restrict hU.measurableSet]
      exact he
    filter_upwards [hh] with x hx
    by_cases hxU : x ∈ U
    · exact (piecewise_eq_of_mem _ _ _ hxU).trans (hx hxU)
    · exact piecewise_eq_of_notMem _ _ _ hxU
  have hf : MemLpOn (U ∪ V) p f := memLpOn_union hU.measurableSet hV.measurableSet
    (hu ▸ u.memLp) (hv ▸ v.memLp)
  have hG : GradMemLpOn (U ∪ V) p G := fun i =>
    memLpOn_union hU.measurableSet hV.measurableSet
      ((u.gradMemLp i).ae_eq (hGu.symm.mono fun _ hx => congrFun hx i))
      ((v.gradMemLp i).ae_eq (hGv.symm.mono fun _ hx => congrFun hx i))
  have hlocal : HasWeakGradientOn (U ∪ V) f G := by
    apply PDE.Ch4Infra.hasWeakGradientOn_of_local (hU.union hV)
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (Fact.out : 1 ≤ p)))
      (fun i => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hG i).locallyIntegrable (Fact.out : 1 ≤ p)))
    intro x hx
    rcases hx with hx | hx
    · exact ⟨U, hU, hx, subset_union_left, hasWeakGradientOn_congr_ae u.hasWeakGradient
        (Filter.Eventually.of_forall (congrFun hu)) hGu.symm⟩
    · exact ⟨V, hV, hx, subset_union_right, hasWeakGradientOn_congr_ae v.hasWeakGradient
        (Filter.Eventually.of_forall (congrFun hv)) hGv.symm⟩
  exact ⟨⟨f, G, hf, hG, hlocal⟩, rfl⟩

private theorem memW1p_biUnion_finset [Fact (1 ≤ p)] {ι : Type*} (s : Finset ι)
    (V : ι → Set (Vec d)) (hV : ∀ i, IsOpen (V i)) {f : Vec d → ℝ}
    (hf : ∀ i ∈ s, MemW1p (V i) p f) :
    MemW1p (⋃ i ∈ s, V i) p f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), V i) = ∅ by simp]
    have h0 : f =ᵐ[volumeOn (∅ : Set (Vec d))] (0 : Vec d → ℝ) := by
      rw [volumeOn, Measure.restrict_empty]
      rw [Filter.EventuallyEq, ae_zero]
      exact Filter.eventually_bot
    exact (w1pOfAeEq (0 : W1pFunction ∅ p) h0.symm).memW1p
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact memW1p_union (hV i) (isOpen_biUnion fun j _ => hV j)
      (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Local Sobolev membership on a neighborhood of each point of the compact
closure yields global Sobolev membership on the open bounded domain. -/
theorem memW1p_of_local_on_closure [Fact (1 ≤ p)] (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {f : Vec d → ℝ}
    (h : ∀ x ∈ closure U, ∃ V : Set (Vec d), IsOpen V ∧ x ∈ V ∧ MemW1p (U ∩ V) p f) :
    MemW1p U p f := by
  classical
  choose V hVo hm hsob using fun x : closure U => h x x.2
  obtain ⟨s, hs⟩ := hb.isCompact_closure.elim_finite_subcover V hVo
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hm ⟨x, hx⟩⟩)
  have hsub : U ⊆ ⋃ i ∈ s, U ∩ V i := by
    intro x hx
    obtain ⟨i, hi, hxV⟩ := mem_iUnion₂.mp (hs (subset_closure hx))
    exact mem_iUnion₂.mpr ⟨i, hi, hx, hxV⟩
  obtain ⟨u, hu⟩ := memW1p_biUnion_finset s (fun i => U ∩ V i)
    (fun i => hU.inter (hVo i)) (fun i _ => hsob i)
  exact ⟨u.restrict hU hsub, hu⟩

end IsotropicDrift.Foundations.Neumann
