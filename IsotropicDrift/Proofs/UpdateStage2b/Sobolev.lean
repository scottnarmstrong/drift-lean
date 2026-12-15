/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Foundations.PatchB.Linear
import PDEFoundation.Sobolev.H1.Algebra
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# `H¹₀` on a finite disjoint union of open sets

* `s2b_h10_restrict`: an `H¹₀(S ∪ T)` function with `S`, `T` disjoint open sets restricts to an
  `H¹₀(S)` function with the same values and gradient;
* `s2b_isW10pIn_sum_indicator`: a finite sum of zero extensions of `H¹₀(S_i)` functions,
  `S_i ⊆ U` open, lies in `H¹₀(U)`.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal Topology
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage2b

variable {d : ℕ}

private theorem s2b_indicator_eventuallyEq {S T : Set (Vec d)} (hS : IsOpen S) (hT : IsOpen T)
    (hST : Disjoint S T) {f : Vec d → ℝ} (hf : tsupport f ⊆ S ∪ T) (x : Vec d) :
    (x ∈ S ∧ S.indicator f =ᶠ[𝓝 x] f) ∨
      (x ∉ closure (Function.support (S.indicator f)) ∧ S.indicator f =ᶠ[𝓝 x] fun _ => 0) := by
  by_cases hxS : x ∈ S
  · refine Or.inl ⟨hxS, ?_⟩
    filter_upwards [hS.mem_nhds hxS] with y hy
    exact indicator_of_mem hy f
  have h0 : S.indicator f =ᶠ[𝓝 x] fun _ => 0 := by
    by_cases hxf : x ∈ tsupport f
    · have hxT : x ∈ T := (hf hxf).resolve_left hxS
      filter_upwards [hT.mem_nhds hxT] with y hy
      exact indicator_of_notMem (fun h => disjoint_left.mp hST h hy) f
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxf] with y hy
      by_cases hyS : y ∈ S
      · rw [indicator_of_mem hyS]
        exact hy
      · exact indicator_of_notMem hyS f
  refine Or.inr ⟨?_, h0⟩
  exact notMem_tsupport_iff_eventuallyEq.mpr h0

/-- Restriction of `H¹₀(S ∪ T)` to the clopen piece `S`. -/
theorem s2b_h10_restrict {B S T : Set (Vec d)} (hS : IsOpen S) (hT : IsOpen T)
    (hST : Disjoint S T) (hB : B = S ∪ T) (ψ : H10Function B) :
    ∃ φ : H10Function S, (∀ x, φ.toH1Function.toFun x = ψ.toH1Function.toFun x) ∧
      ∀ x, φ.toH1Function.grad x = ψ.toH1Function.grad x := by
  have hSB : S ⊆ B := hB ▸ subset_union_left
  have hsupp : ∀ n, tsupport (ψ.approx n) ⊆ S ∪ T := fun n => hB ▸ ψ.approx_support_subset n
  set a : ℕ → Vec d → ℝ := fun n => S.indicator (ψ.approx n) with ha
  have hsmooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (a n) := by
    intro n
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    rcases s2b_indicator_eventuallyEq hS hT hST (hsupp n) x with ⟨-, h⟩ | ⟨-, h⟩
    · exact (ψ.approx_smooth n).contDiffAt.congr_of_eventuallyEq h
    · exact contDiffAt_const.congr_of_eventuallyEq h
  have hts : ∀ n, tsupport (a n) ⊆ S ∩ tsupport (ψ.approx n) := by
    intro n x hx
    have h2 : x ∈ tsupport (ψ.approx n) := by
      refine closure_mono (fun y hy => ?_) hx
      have : S.indicator (ψ.approx n) y ≠ 0 := hy
      exact fun h => this (by rw [indicator_apply_eq_zero]; exact fun _ => h)
    refine ⟨?_, h2⟩
    rcases s2b_indicator_eventuallyEq hS hT hST (hsupp n) x with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hx h
  have hcs : ∀ n, HasCompactSupport (a n) := fun n =>
    (ψ.approx_hasCompactSupport n).of_isClosed_subset (isClosed_tsupport _)
      ((hts n).trans inter_subset_right)
  let w : H1Function S := ψ.toH1Function.restrict hS hSB
  have hwf : w.toFun = ψ.toH1Function.toFun := H1Function.restrict_toFun _ hS hSB
  have hwg : w.grad = ψ.toH1Function.grad := H1Function.restrict_grad _ hS hSB
  refine ⟨{ toH1Function := w
            approx := a
            approx_smooth := hsmooth
            approx_hasCompactSupport := hcs
            approx_support_subset := fun n => (hts n).trans inter_subset_left
            tendsto_approx := ?_
            tendsto_approx_grad := fun i => ?_ },
    fun x => congrFun hwf x, fun x => congrFun hwg x⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ψ.tendsto_approx
      (fun _ => zero_le) fun n => ?_
    have e : (fun x => a n x - w.toFun x) =ᵐ[volume.restrict S]
        fun x => ψ.approx n x - ψ.toH1Function.toFun x := by
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      rw [hwf, ha]
      simp only [indicator_of_mem hx]
    rw [eLpNorm_congr_ae e]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hSB le_rfl)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ψ.tendsto_approx_grad i)
      (fun _ => zero_le) fun n => ?_
    have e : (fun x => (fderiv ℝ (a n) x) (basisVec i) - w.grad x i) =ᵐ[volume.restrict S]
        fun x => (fderiv ℝ (ψ.approx n) x) (basisVec i) - ψ.toH1Function.grad x i := by
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
      have h : a n =ᶠ[𝓝 x] ψ.approx n := by
        filter_upwards [hS.mem_nhds hx] with y hy
        exact indicator_of_mem hy _
      rw [hwg, h.fderiv_eq]
    rw [eLpNorm_congr_ae e]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hSB le_rfl)

/-- The zero function of `H¹₀(U)`. -/
theorem s2b_isW10pIn_zero (U : Set (Vec d)) : IsW10pIn 2 U (fun _ => 0) fun _ => 0 := by
  let z : H10Function U :=
    { toH1Function := 0
      approx := fun _ _ => 0
      approx_smooth := fun _ => contDiff_const
      approx_hasCompactSupport := fun _ => HasCompactSupport.zero
      approx_support_subset := fun _ => by
        change tsupport (0 : Vec d → ℝ) ⊆ U
        rw [tsupport_zero]
        exact empty_subset _
      tendsto_approx := by
        have h : (fun x : Vec d => (0 : ℝ) - (0 : H1Function U).toFun x) = fun _ => 0 := by
          funext x
          rw [H1Function.zero_toFun]
          exact sub_zero 0
        simp only [h, eLpNorm_fun_zero]
        exact tendsto_const_nhds
      tendsto_approx_grad := fun i => by
        have h : (fun x : Vec d => (fderiv ℝ (fun _ : Vec d => (0 : ℝ)) x) (basisVec i) -
            (0 : H1Function U).grad x i) = fun _ => 0 := by
          funext x
          rw [H1Function.zero_grad, fderiv_fun_const]
          exact sub_zero 0
        simp only [h, eLpNorm_fun_zero]
        exact tendsto_const_nhds }
  refine ⟨z.toH1Function.toW1pFunction, z.hasSupportedSmoothApproximation, ?_, ?_⟩
  · refine Eventually.of_forall fun x => ?_
    change (0 : H1Function U).toFun x = 0
    rw [H1Function.zero_toFun]
    rfl
  · refine Eventually.of_forall fun x => ?_
    change (0 : H1Function U).grad x = 0
    rw [H1Function.zero_grad]
    rfl

private theorem s2b_isW10pIn_indicator {U S : Set (Vec d)} (hU : IsOpen U) (hS : IsOpen S)
    (hSU : S ⊆ U) {g : Vec d → ℝ} {Dg : Vec d → Vec d} (h : IsW10pIn 2 S g Dg) :
    IsW10pIn 2 U (S.indicator g) (S.indicator Dg) := by
  obtain ⟨w, hw1, hw2⟩ := Foundations.PatchB.exists_h10_of_isW10pIn h
  refine ⟨(w.zeroExtend hU hS hSU).toH1Function.toW1pFunction,
    (w.zeroExtend hU hS hSU).hasSupportedSmoothApproximation, ?_, ?_⟩
  · have h1 : (w.zeroExtend hU hS hSU).toH1Function.toFun = S.indicator w.toFun := rfl
    change (w.zeroExtend hU hS hSU).toH1Function.toFun =ᵐ[volume.restrict U] _
    rw [h1]
    refine ae_restrict_of_ae ?_
    filter_upwards [(ae_restrict_iff' hS.measurableSet).mp hw1] with x hx
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, indicator_of_mem hxS, hx hxS]
    · rw [indicator_of_notMem hxS, indicator_of_notMem hxS]
  · have h1 : (w.zeroExtend hU hS hSU).toH1Function.grad = S.indicator w.grad := rfl
    change (w.zeroExtend hU hS hSU).toH1Function.grad =ᵐ[volume.restrict U] _
    rw [h1]
    refine ae_restrict_of_ae ?_
    filter_upwards [(ae_restrict_iff' hS.measurableSet).mp hw2] with x hx
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, indicator_of_mem hxS, hx hxS]
    · rw [indicator_of_notMem hxS, indicator_of_notMem hxS]

/-- A finite sum of zero extensions of `H¹₀` functions. -/
theorem s2b_isW10pIn_sum_indicator {ι : Type*} (t : Finset ι) {U : Set (Vec d)} (hU : IsOpen U)
    {S : ι → Set (Vec d)} (hS : ∀ i ∈ t, IsOpen (S i)) (hSU : ∀ i ∈ t, S i ⊆ U)
    {g : ι → Vec d → ℝ} {Dg : ι → Vec d → Vec d} (h : ∀ i ∈ t, IsW10pIn 2 (S i) (g i) (Dg i)) :
    IsW10pIn 2 U (fun x => ∑ i ∈ t, (S i).indicator (g i) x)
      (fun x => ∑ i ∈ t, (S i).indicator (Dg i) x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using s2b_isW10pIn_zero U
  | insert a t ha ih =>
    have h1 := s2b_isW10pIn_indicator hU (hS a (Finset.mem_insert_self _ _))
      (hSU a (Finset.mem_insert_self _ _)) (h a (Finset.mem_insert_self _ _))
    have h2 := ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
      (fun i hi => hSU i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := Foundations.PatchB.isW10pIn_comb h1 h2 1
    simpa only [one_mul, one_smul, Finset.sum_insert ha] using h3

end IsotropicDrift.UpdateStage2b

end
