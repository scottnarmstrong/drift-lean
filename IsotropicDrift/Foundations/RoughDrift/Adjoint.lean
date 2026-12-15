/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Defs
import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.H1.Mean

/-!
# Well-posedness of the adjoint equation with unit trace

The adjoint clause of Lemma `l.rough`(i): there is a unique `v ∈ 1 + H¹₀(U)` with
`∇·(cᵀ∇v + v e) = 0`.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations

open RoughDrift

variable {d : ℕ}

private theorem vecDot_flux_split (A : PDE.Mat d) (p q r : PDE.Vec d) (s : ℝ) :
    PDE.vecDot (PDE.matVecMul A p + s • q) r =
      PDE.vecDot (PDE.matVecMul A p) r + PDE.vecDot q r * s := by
  simp only [PDE.vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Adjoint well-posedness** (Lemma `l.rough`(i)). -/
theorem existsUnique_adjointSol {U : Set (PDE.Vec d)} (hd : 3 ≤ d) {c : PDE.Vec d → PDE.Mat d}
    {e : PDE.Vec d → PDE.Vec d}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hc : AEStronglyMeasurable c (volume.restrict U)) {M κ : ℝ} (hκ : 0 < κ)
    (hM : ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
      PDE.vecEuclideanNorm (PDE.matVecMul (c x) ξ) ≤ M * PDE.vecEuclideanNorm ξ)
    (hell : ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
      κ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (c x) ξ))
    (he : ∀ i : Fin d, MemLp (fun x => e x i) (2 * d : ℕ) (volume.restrict U)) :
    let Sol : PDE.H1Function U → Prop := fun v =>
      (∃ w : PDE.H10Function U, (∀ᵐ x ∂volume.restrict U, v.toFun x - 1 = w.toFun x) ∧
        ∀ᵐ x ∂volume.restrict U, v.grad x = w.grad x) ∧
      ∀ φ : PDE.H10Function U,
        IntegrableOn (fun x => PDE.vecDot
          (PDE.matVecMul (c x).transpose (v.grad x) + v.toFun x • e x) (φ.grad x)) U ∧
        ∫ x in U, PDE.vecDot
          (PDE.matVecMul (c x).transpose (v.grad x) + v.toFun x • e x) (φ.grad x) = 0
    (∃ v, Sol v) ∧ ∀ v v', Sol v → Sol v' → v.toFun =ᵐ[volume.restrict U] v'.toFun := by
  intro Sol
  have ha := isBoundedCoercive_of hc hM hell
  have hb := memDriftLpOn_of_components he
  have : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  constructor
  · obtain ⟨u, ⟨w, hw⟩, hu⟩ := exists_weakAdjointSol hd hU hUb hκ ha hb (H1Function.const 1)
      (memLp_const 1)
    have hval : ∀ x, u.toFun x - 1 = w.toH1Function.toFun x := fun x => by
      rw [hw]
      exact add_sub_cancel_left (1 : ℝ) (w.toH1Function.toFun x)
    have hgrad : ∀ x, u.grad x = w.toH1Function.grad x := fun x => by
      rw [hw]
      exact zero_add (w.toH1Function.grad x)
    refine ⟨u, ⟨w, Filter.Eventually.of_forall hval, Filter.Eventually.of_forall hgrad⟩,
      fun φ => ?_⟩
    obtain ⟨i₁, i₂, heq⟩ := hu φ
    simp only [vecDot_flux_split]
    exact ⟨i₁.add i₂, (integral_add i₁ i₂).trans heq⟩
  · intro v v' hv hv'
    obtain ⟨⟨w, hw, -⟩, hvφ⟩ := hv
    obtain ⟨⟨w', hw', -⟩, hv'φ⟩ := hv'
    have hae : (v - v').toFun =ᵐ[volumeOn U] (h10Sub w w').toH1Function.toFun := by
      filter_upwards [hw, hw'] with x hx hx'
      change v.toFun x - v'.toFun x = w.toH1Function.toFun x - w'.toH1Function.toFun x
      rw [← hx, ← hx']
      ring
    let z := ofMemH10 hU (v - v') (memH10_of_ae_eq hU (v - v') _ hae)
    have hz : IsWeakAdjointSol c e U z.toH1Function := by
      intro φ
      have hzmem := memLp_h10_testExponent hd hU hUb z
      have i₁ : IntegrableOn (fun x => PDE.vecDot
          (PDE.matVecMul (c x).transpose (z.toH1Function.grad x)) (φ.grad x)) U :=
        integrableOn_vecDot_of_memVectorL2On
          (memVectorL2On_matVecMul_transpose ha z.toH1Function.gradMemL2) φ.gradMemL2
      have i₂ : IntegrableOn
          (fun x => PDE.vecDot (e x) (φ.grad x) * z.toH1Function.toFun x) U :=
        integrableOn_drift_mul hd hb φ.gradMemL2 hzmem
      refine ⟨i₁, i₂, ?_⟩
      have hsub : (fun x => PDE.vecDot (PDE.matVecMul (c x).transpose (z.toH1Function.grad x) +
            z.toH1Function.toFun x • e x) (φ.grad x)) =
          fun x => PDE.vecDot (PDE.matVecMul (c x).transpose (v.grad x) +
              v.toFun x • e x) (φ.grad x) -
            PDE.vecDot (PDE.matVecMul (c x).transpose (v'.grad x) +
              v'.toFun x • e x) (φ.grad x) := by
        funext x
        change PDE.vecDot ((c x).transpose.mulVec (v.grad x - v'.grad x) +
            (v.toFun x - v'.toFun x) • e x) (φ.grad x) =
          PDE.vecDot ((c x).transpose.mulVec (v.grad x) + v.toFun x • e x) (φ.grad x) -
            PDE.vecDot ((c x).transpose.mulVec (v'.grad x) + v'.toFun x • e x) (φ.grad x)
        rw [Matrix.mulVec_sub]
        simp only [PDE.vecDot, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [← integral_add i₁ i₂]
      simp only [← vecDot_flux_split]
      rw [hsub, integral_sub (hvφ φ).1 (hv'φ φ).1, (hvφ φ).2, (hv'φ φ).2, sub_zero]
    have h0 := ae_eq_zero_of_weakAdjointSol_h10 hd hU hUb hκ ha hb z hz
    filter_upwards [h0] with x hx
    exact sub_eq_zero.mp hx

end IsotropicDrift.Foundations
