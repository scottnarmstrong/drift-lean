/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UnitMeasurable.PullH10
public import IsotropicDrift.Proofs.UnitMeasurable.PushTest
public import PDEFoundation.Ambient.Matrix

/-!
# Pull-back of the unit-trace problem to the unit ball (Section 13)

A solution `(u, ∇u)` of `∇·(aᵀ∇u + u F) = 0` in `B_s(z)` with `u ∈ 1 + H¹₀` and smooth compactly
supported test functions pulls back, under `y ↦ z + s y`, to the solution `(u ∘ T, s ∇u ∘ T)` of
the same problem on the unit ball with coefficient `a ∘ T` and drift `s F ∘ T`, tested against the
smooth compactly supported functions of the unit ball.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Proofs.UnitMeasurable

variable {d : ℕ}

/-- The scaling of the flux under the pull-back. -/
theorem flux_scale (A : Mat d) (s : ℝ) (D F g : Vec d) (u : ℝ) :
    vecDot (matVecMul A (s • D) + u • (s • F)) g = s * vecDot (matVecMul A D + u • F) g := by
  unfold vecDot matVecMul
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- **Pull-back of the unit-trace problem** (smooth test functions). -/
theorem unit_pull_back (z : Vec d) {s : ℝ} (hs : 0 < s) {a : Vec d → Mat d} {F : Vec d → Vec d}
    {u : Vec d → ℝ} {du : Vec d → Vec d}
    (hsol : (∃ v : H10Function (eBall z s), (∀ x ∈ eBall z s, u x = 1 + v.toH1Function.toFun x) ∧
        ∀ᵐ x ∂(volume.restrict (eBall z s)), du x = v.toH1Function.grad x) ∧
      ∀ φ : WeakTestFunction (eBall z s),
        IntegrableOn (fun x => vecDot (matVecMul (a x).transpose (du x) + u x • F x)
          (fun i => φ.partialDeriv i x)) (eBall z s) ∧
        ∫ x in eBall z s, vecDot (matVecMul (a x).transpose (du x) + u x • F x)
          (fun i => φ.partialDeriv i x) = 0) :
    (∃ w : H10Function (eBall (0 : Vec d) 1),
      (∀ y ∈ eBall (0 : Vec d) 1, u (affMap z s y) = 1 + w.toH1Function.toFun y) ∧
        ∀ᵐ y ∂(volume.restrict (eBall (0 : Vec d) 1)),
          s • du (affMap z s y) = w.toH1Function.grad y) ∧
      ∀ φ : WeakTestFunction (eBall (0 : Vec d) 1),
        IntegrableOn (fun y => vecDot (matVecMul (a (affMap z s y)).transpose
          (s • du (affMap z s y)) + u (affMap z s y) • (s • F (affMap z s y)))
          (fun i => φ.partialDeriv i y)) (eBall (0 : Vec d) 1) ∧
        ∫ y in eBall (0 : Vec d) 1, vecDot (matVecMul (a (affMap z s y)).transpose
          (s • du (affMap z s y)) + u (affMap z s y) • (s • F (affMap z s y)))
          (fun i => φ.partialDeriv i y) = 0 := by
  obtain ⟨⟨v, hv1, hv2⟩, htest⟩ := hsol
  obtain ⟨w, hw1, hw2⟩ := exists_h10_affPull z hs v
  refine ⟨⟨w, fun y hy => ?_, ?_⟩, fun φ => ?_⟩
  · have hmem : affMap z s y ∈ eBall z s := by
      rw [← mem_preimage, affMap_preimage_eBall z hs]
      exact hy
    rw [hw1, hv1 _ hmem]
  · filter_upwards [(ae_affMap_iff z hs).2 hv2] with y hy
    rw [hw2, hy]
  · obtain ⟨hi, he⟩ := htest (pushTest z hs φ)
    have hpt : ∀ y, vecDot (matVecMul (a (affMap z s y)).transpose (s • du (affMap z s y)) +
        u (affMap z s y) • (s • F (affMap z s y))) (fun i => φ.partialDeriv i y) =
        s * vecDot (matVecMul (a (affMap z s y)).transpose (du (affMap z s y)) +
          u (affMap z s y) • F (affMap z s y))
          (fun i => (pushTest z hs φ).partialDeriv i (affMap z s y)) := by
      intro y
      rw [flux_scale]
      simp only [partialDeriv_pushTest]
    simp_rw [hpt]
    refine ⟨((integrableOn_affMap_iff z hs _).2 hi).const_mul s, ?_⟩
    rw [integral_const_mul, integral_affMap z hs (fun x => vecDot (matVecMul (a x).transpose
      (du x) + u x • F x) (fun i => (pushTest z hs φ).partialDeriv i x)), he, mul_zero, mul_zero]

end IsotropicDrift.Proofs.UnitMeasurable

end
