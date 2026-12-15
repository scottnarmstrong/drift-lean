/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Flattening.Cutoff
public import PDEFoundation.Sobolev.H1.Algebra

/-!
# The scalar flattening in Sobolev spaces

The correction at each ball is a compactly supported Sobolev multiplier.
This identifies the weak gradient and gives the zero-boundary and
constancy assertions of Lemma l.flattening(i) in Section 8.
-/

public section

open Function MeasureTheory Set PDE PDE.Ch4Infra
open scoped BigOperators

namespace IsotropicDrift.Foundations.Flattening.SamplingFamily

variable {d : ℕ} {ι : Type*} {Ω : Set (Vec d)} {C₁ : ℝ}
variable [Fintype ι] (A : SamplingFamily d ι Ω C₁)

private noncomputable def chosenLip (i : ι) : ℝ := (A.weight_eucLip i).choose

private theorem chosenLip_spec (i : ι) :
    0 ≤ A.chosenLip i ∧ EucLip (A.chosenLip i) (A.weight i) :=
  (A.weight_eucLip i).choose_spec

/-- The scalar correction on any open set, with the prescribed average
passed as a real parameter. -/
noncomputable def correction {U : Set (Vec d)} (hU : IsOpen U)
    (i : ι) (a : ℝ) (v : H1Function U) : H1Function U :=
  a • lipH1 hU (A.chosenLip_spec i).2 (A.chosenLip_spec i).1 (A.weight_hasCompactSupport i) -
    mulLip hU v (A.chosenLip_spec i).2 (A.chosenLip_spec i).1 (A.weight_abs_le_one i)

@[simp]
theorem correction_apply {U : Set (Vec d)} (hU : IsOpen U)
    (i : ι) (a : ℝ) (v : H1Function U) (x : Vec d) :
    A.correction hU i a v x = A.weight i x * (a - v x) := by
  rw [correction, H1Function.sub_toFun, H1Function.smul_toFun, lipH1_toFun, mulLip_toFun]
  ring

theorem correction_grad {U : Set (Vec d)} (hU : IsOpen U)
    (i : ι) (a : ℝ) (v : H1Function U) (x : Vec d) :
    (A.correction hU i a v).grad x =
      (a - v x) • classicalGradient (A.weight i) x - A.weight i x • v.grad x := by
  rw [correction, H1Function.sub_grad, H1Function.smul_grad, lipH1_grad, mulLip_grad]
  dsimp only
  rw [sub_smul]
  abel

private noncomputable def correctionSum (hΩ : IsOpen Ω) (v : H1Function Ω) : H1Function Ω :=
  ∑ i, A.correction hΩ i (integralAverage (A.ball i) v) v

omit [Fintype ι] in
private theorem sum_apply {U : Set (Vec d)} (S : Finset ι) (v : ι → H1Function U) (x : Vec d) :
    (∑ i ∈ S, v i) x = ∑ i ∈ S, v i x := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    change (v i + ∑ j ∈ S, v j).toFun x = _
    rw [H1Function.add_toFun, ← ih]

omit [Fintype ι] in
private theorem sum_grad {U : Set (Vec d)} (S : Finset ι) (v : ι → H1Function U) (x : Vec d) :
    (∑ i ∈ S, v i).grad x = ∑ i ∈ S, (v i).grad x := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S hi ih => simp only [Finset.sum_insert hi, H1Function.add_grad, ih]

private theorem correctionSum_apply (hΩ : IsOpen Ω) (v : H1Function Ω) (x : Vec d) :
    A.correctionSum hΩ v x = A.flat v x - v x := by
  rw [correctionSum, sum_apply, flat]
  simp only [correction_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h := A.pi_add_sum_weight x
  linear_combination -v x * h

/-- The scalar correction has zero trace in the ambient domain. -/
theorem flat_sub_memH10 (hΩ : IsOpen Ω) (v : H1Function Ω) :
    MemH10 Ω (fun x => A.flat v x - v x) := by
  let K := ⋃ i, tsupport (A.cutoff i)
  have hK : IsCompact K := isCompact_iUnion fun i => A.compact_support i
  have hKΩ : K ⊆ Ω := iUnion_subset fun i => (A.support_subset i).trans (A.ball_subset i)
  have hz (x : Vec d) (_ : x ∈ Ω) (hx : x ∉ K) : (A.correctionSum hΩ v).toFun x = 0 := by
    rw [A.correctionSum_apply, A.flat_eq_of_cutoffs_eq_zero, sub_self]
    intro i
    exact image_eq_zero_of_notMem_tsupport fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨toH10OfCompact hΩ _ hKΩ hK hz, ?_⟩
  funext x
  exact A.correctionSum_apply hΩ v x

/-- The flattened function is represented by the original function plus the
sum of its Sobolev corrections. -/
noncomputable def flatH1 (hΩ : IsOpen Ω) (v : H1Function Ω) : H1Function Ω :=
  v + A.correctionSum hΩ v

theorem flatH1_apply (hΩ : IsOpen Ω) (v : H1Function Ω) (x : Vec d) :
    A.flatH1 hΩ v x = A.flat v x := by
  simp only [flatH1, H1Function.add_toFun, A.correctionSum_apply]
  ring

/-- Product-rule formula for the weak gradient of the flattened function. -/
theorem flatH1_grad (hΩ : IsOpen Ω) (v : H1Function Ω) (x : Vec d) :
    (A.flatH1 hΩ v).grad x = A.pi x • v.grad x +
      ∑ i, (integralAverage (A.ball i) v - v x) • classicalGradient (A.weight i) x := by
  simp only [flatH1, H1Function.add_grad, correctionSum, sum_grad, correction_grad,
    Finset.sum_sub_distrib, ← Finset.sum_smul]
  have h : A.pi x = 1 - ∑ i, A.weight i x := eq_sub_of_add_eq (A.pi_add_sum_weight x)
  rw [h, sub_smul, one_smul]
  abel

end IsotropicDrift.Foundations.Flattening.SamplingFamily
