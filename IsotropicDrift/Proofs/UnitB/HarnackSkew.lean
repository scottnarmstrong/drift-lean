/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Ambient.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# A constant skew matrix does not see the weak equation

For `k ᵀ = -k`, `v ∈ H¹(U)` and a smooth test function `φ`, `∫_U (k ∇v) · ∇φ = 0`
(Section 13).  The proof moves one derivative from `v` to `∇φ` and uses the symmetry of
second derivatives of `φ`.
-/

public section

open MeasureTheory PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `∂_i φ` as a bundled test function. -/
noncomputable def harnack_partialTest {U : Set (Vec d)} (φ : WeakTestFunction U) (i : Fin d) :
    WeakTestFunction U where
  toFun := fun x => φ.partialDeriv i x
  contDiff := by
    have h := φ.contDiff.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by
      simp)
    exact h.clm_apply contDiff_const
  hasCompactSupport := φ.hasCompactSupport.fderiv_apply ℝ (basisVec i)
  tsupport_subset := by
    intro x hx
    apply φ.tsupport_subset
    apply tsupport_fderiv_subset ℝ
    exact closure_mono (fun y hy => by
      change (fderiv ℝ φ.toFun y) (basisVec i) ≠ 0 at hy
      exact fun hzero => hy (by rw [hzero]; exact zero_apply _)) hx

theorem harnack_partialTest_partialDeriv_comm {U : Set (Vec d)} (φ : WeakTestFunction U) (i j : Fin d)
    (x : Vec d) : (harnack_partialTest φ i).partialDeriv j x = (harnack_partialTest φ j).partialDeriv i x := by
  have hc : ContDiffAt ℝ 2 φ.toFun x := (φ.contDiff.of_le (by simp)).contDiffAt
  have hsymm := hc.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ.toFun) x :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have key : ∀ i j, (harnack_partialTest φ i).partialDeriv j x =
      fderiv ℝ (fderiv ℝ φ.toFun) x (basisVec j) (basisVec i) := by
    intro i j
    change fderiv ℝ (fun y => fderiv ℝ φ.toFun y (basisVec i)) x (basisVec j) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hsymm _ _

theorem harnack_skew_pairing_comm {U : Set (Vec d)} (v : H1Function U) (φ : WeakTestFunction U)
    (i j : Fin d) :
    ∫ x in U, v.grad x j * φ.grad x i = ∫ x in U, v.grad x i * φ.grad x j := by
  have key : ∀ i j : Fin d, ∫ x in U, v.grad x j * φ.grad x i =
      -∫ x in U, v x * (harnack_partialTest φ i).partialDeriv j x := by
    intro i j
    have h := v.hasWeakGradient j (harnack_partialTest φ i).toFun (harnack_partialTest φ i).contDiff
      (harnack_partialTest φ i).hasCompactSupport (harnack_partialTest φ i).tsupport_subset
    have h2 : ∫ x in U, v.toFun x * (harnack_partialTest φ i).partialDeriv j x =
        -∫ x in U, v.grad x j * φ.grad x i := h
    linarith
  rw [key, key]
  simp_rw [harnack_partialTest_partialDeriv_comm φ i j]

/-- A constant skew matrix drops out of the weak equation. -/
theorem harnack_skew_flux_zero {U : Set (Vec d)} {k : Mat d} (hk : k.transpose = -k)
    (v : H1Function U) (φ : WeakTestFunction U) :
    IntegrableOn (fun x => vecDot (matVecMul k (v.grad x)) (φ.grad x)) U ∧
      ∫ x in U, vecDot (matVecMul k (v.grad x)) (φ.grad x) = 0 := by
  have hint : ∀ i j : Fin d, IntegrableOn (fun x => v.grad x j * φ.grad x i) U := fun i j =>
    integrableOn_mul_of_memL2On (v.gradMemL2 j) (φ.grad_memVectorL2On i)
  have hexp : (fun x => vecDot (matVecMul k (v.grad x)) (φ.grad x)) =
      fun x => ∑ i, ∑ j, k i j * (v.grad x j * φ.grad x i) := by
    funext x
    simp [vecDot, matVecMul, Finset.sum_mul, mul_assoc]
  have hk' : ∀ i j, k j i = -k i j := fun i j => by
    have := congrFun (congrFun hk i) j
    simpa using this
  rw [hexp]
  have hij : ∀ i j : Fin d,
      Integrable (fun x => k i j * (v.grad x j * φ.grad x i)) (volume.restrict U) :=
    fun i j => (hint i j).const_mul _
  have hi : ∀ i : Fin d,
      Integrable (fun x => ∑ j, k i j * (v.grad x j * φ.grad x i)) (volume.restrict U) :=
    fun i => integrable_finsetSum _ fun j _ => hij i j
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  have hS : ∫ x in U, ∑ i, ∑ j, k i j * (v.grad x j * φ.grad x i) =
      ∑ i, ∑ j, k i j * ∫ x in U, v.grad x j * φ.grad x i := by
    rw [integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hij i j]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  rw [hS]
  set S := ∑ i, ∑ j, k i j * ∫ x in U, v.grad x j * φ.grad x i with hSdef
  have hneg : S = -S := by
    calc S = ∑ j, ∑ i, k i j * ∫ x in U, v.grad x j * φ.grad x i := Finset.sum_comm
      _ = ∑ i, ∑ j, k j i * ∫ x in U, v.grad x i * φ.grad x j := rfl
      _ = ∑ i, ∑ j, -(k i j * ∫ x in U, v.grad x j * φ.grad x i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hk' i j, harnack_skew_pairing_comm v φ j i]
        ring
      _ = -S := by simp [hSdef, Finset.sum_neg_distrib]
  linarith

end IsotropicDrift.Construction

end
