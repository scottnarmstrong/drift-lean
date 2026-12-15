/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.UnitCore.ConductorSupersolution
import PDEFoundation.Sobolev.H1.ZeroExtension
import PDEFoundation.PDE.DGNM.Bridge

/-!
# Finite sums of conductor potentials

The two barriers in Section 13, are nonnegative multiples of
finite sums of the potentials. Their supersolution property passes to
smaller domains by zero extension of nonnegative tests.
-/

public section

open PDE MeasureTheory Filter Set

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift

private theorem integral_vecDot_indicator_right {d : ℕ} {U V : Set (Vec d)}
    (hU : MeasurableSet U) (hUV : U ⊆ V) (f g : Vec d → Vec d) :
    ∫ x in V, vecDot (f x) (U.indicator g x) = ∫ x in U, vecDot (f x) (g x) := by
  classical
  have hh : (fun x => vecDot (f x) (U.indicator g x)) =
      U.indicator (fun x => vecDot (f x) (g x)) := by
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, DGNM.vecDot_zero_right]
  rw [hh, integral_indicator hU, Measure.restrict_restrict hU, inter_eq_self_of_subset_left hUV]

private theorem h1_sum_toFun {d : ℕ} {W : Set (Vec d)} {ι : Type*}
    (s : Finset ι) (p : ι → H1Function W) (x : Vec d) :
    (∑ i ∈ s, p i).toFun x = ∑ i ∈ s, p i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, H1Function.zero_toFun, Pi.zero_apply]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, H1Function.add_toFun, ih]

private theorem h1_sum_grad {d : ℕ} {W : Set (Vec d)} {ι : Type*}
    (s : Finset ι) (p : ι → H1Function W) (x : Vec d) :
    (∑ i ∈ s, p i).grad x = ∑ i ∈ s, (p i).grad x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, H1Function.zero_grad, Pi.zero_apply]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, H1Function.add_grad, ih]

/-- The weighted finite sum of the conductor potentials is a barrier on
each smaller domain, with at least the common weight on the conductor union
(Section 13). -/
theorem exists_weighted_conductor_barrier {d N : ℕ} {B W : Set (Vec d)}
    (hB : IsOpen B) (hfin : volume B ≠ ⊤) (hW : IsOpen W) (hWB : W ⊆ B)
    {a : CoeffField d} {κ M : ℝ} (hκ : 0 ≤ κ) (ha : IsBoundedCoercive a B κ M)
    (G : Fin N → Set (Vec d)) (hGB : ∀ j, G j ⊆ B) (p : Fin N → H10Function B)
    (hp : ∀ j, ∀ᵐ x ∂volumeOn (G j), p j x = 1)
    (hRange : ∀ j, ∀ᵐ x ∂volumeOn B, p j x ∈ Icc (0 : ℝ) 1)
    (hpEq : ∀ j (v : H10Function B), (∀ᵐ x ∂volumeOn (G j), v x = 0) →
      ∫ x in B, vecDot (matVecMul (a x) ((p j).grad x)) (v.grad x) = 0)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ b : H1Function W,
      (∀ x, b x = L * ∑ j, p j x) ∧
      (∀ᵐ x ∂volumeOn W, 0 ≤ b x) ∧
      (∀ᵐ x ∂volumeOn (⋃ j, G j), L ≤ b x) ∧
      ∀ U : Set (Vec d), IsOpen U → U ⊆ W →
      ∀ φ : H10Function U, (∀ᵐ x ∂volumeOn U, 0 ≤ φ x) →
        0 ≤ ∫ x in U, vecDot (matVecMul (a x) (b.grad x)) (φ.grad x) := by
  classical
  let q (j : Fin N) := (p j).toH1Function.restrict hW hWB
  let b : H1Function W := L • (∑ j, q j)
  have hb (x : Vec d) : b x = L * ∑ j, p j x := by
    change L * (∑ j, q j).toFun x = _
    rw [h1_sum_toFun]
    rfl
  have hbgrad (x : Vec d) : b.grad x = L • ∑ j, (p j).grad x := by
    change L • (∑ j, q j).grad x = _
    rw [h1_sum_grad]
    rfl
  have hRange' : ∀ᵐ x ∂volumeOn B, ∀ j, 0 ≤ p j x :=
    ae_all_iff.mpr fun j => (hRange j).mono fun _ hx => hx.1
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · filter_upwards [ae_mono (Measure.restrict_mono_set volume hWB) hRange'] with x hx
    rw [hb]
    exact mul_nonneg hL (Finset.sum_nonneg fun j _ => hx j)
  · apply (ae_restrict_iUnion_iff _ _).mpr
    intro j
    filter_upwards [hp j, ae_mono (Measure.restrict_mono_set volume (hGB j)) hRange'] with x hx hnon
    rw [hb]
    calc
      L = L * p j x := by rw [hx, mul_one]
      _ ≤ L * ∑ j, p j x :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ j)) hL
  · intro U hU hUW φ hφ
    have hUB := hUW.trans hWB
    let v := φ.zeroExtend hB hU hUB
    have hpos : ∀ᵐ x ∂volumeOn B, 0 ≤ v x := by
      have hv := H10Function.zeroExtend_toFun hB hU hUB φ
      have hpos' := (ae_restrict_iff' hU.measurableSet).mp hφ
      filter_upwards [ae_restrict_of_ae hpos'] with x hx
      rw [hv]
      by_cases hh : x ∈ U
      · rw [indicator_of_mem hh]
        exact hx hh
      · rw [indicator_of_notMem hh]
    have hsup (j : Fin N) : 0 ≤ ∫ x in U, vecDot (matVecMul (a x) ((p j).grad x)) (φ.grad x) := by
      have hh := conductor_supersolution hB hfin (hGB j) hκ ha (p j) (hp j)
        ((hRange j).mono fun _ hx => hx.2) (hpEq j) v hpos
      have hg := H10Function.zeroExtend_grad hB hU hUB φ
      change 0 ≤ ∫ x in B, vecDot (matVecMul (a x) ((p j).grad x)) (v.grad x) at hh
      rw [hg, integral_vecDot_indicator_right hU.measurableSet hUB] at hh
      exact hh
    have hint (j : Fin N) : IntegrableOn
        (fun x => vecDot (matVecMul (a x) ((p j).grad x)) (φ.grad x)) U := by
      have hLp (i : Fin d) := (ha.memVectorL2On_matVecMul (p j).gradMemL2 i).mono_measure
        (Measure.restrict_mono_set volume hUB)
      exact integrableOn_vecDot_of_memVectorL2On hLp φ.gradMemL2
    have he (x : Vec d) : vecDot (matVecMul (a x) (b.grad x)) (φ.grad x) =
        L * ∑ j, vecDot (matVecMul (a x) ((p j).grad x)) (φ.grad x) := by
      rw [hbgrad]
      change vecDot ((a x).mulVec (L • ∑ j, (p j).grad x)) (φ.grad x) = _
      rw [Matrix.mulVec_smul, DGNM.vecDot_smul_left, Matrix.mulVec_sum]
      congr 1
      induction Finset.univ (α := Fin N) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, DGNM.vecDot_zero_left]
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj, DGNM.vecDot_add_left, ← ih]
        rfl
    simp_rw [he]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hint j]
    exact mul_nonneg hL (Finset.sum_nonneg fun j _ => hsup j)

end IsotropicDrift.Foundations.UnitCore
