/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import PDEFoundation.Sobolev.Ch4.Compact
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.Ch4.LipschitzProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Boundary-strip splitting in the Poisson duality test

The paper, Section 15.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {U E : Set (Vec d)}

private theorem dot_smul_sub (σ : ℝ) (a b v : Vec d) :
    vecDot (σ • a - b) v = σ * vecDot a v - vecDot b v := by
  change (σ • a - b) ⬝ᵥ v = _
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rfl

private theorem gradient_eq_zero_of_nonnegative {ξ : Vec d → ℝ}
    (hξ : ∀ x, 0 ≤ ξ x) {x : Vec d} (hx : ξ x = 0) :
    classicalGradient ξ x = 0 := by
  have h : IsLocalMin ξ x := Filter.Eventually.of_forall fun y => hx ▸ hξ y
  have hderiv := h.fderiv_eq_zero
  funext i
  change fderiv ℝ ξ x (basisVec i) = 0
  rw [hderiv]
  rfl

/-- The three-test identity e.end.identity, Section 15.
On the comparison cube take E to be the inner cube and ξ to be the printed distance ramp. -/
theorem poisson_cutoff_duality_identity (hU : IsOpen U) (hE : MeasurableSet E)
    (hEU : E ⊆ U) {K : Set (Vec d)} (hK : IsCompact K) (hKU : K ⊆ U)
    {ξ : Vec d → ℝ} {L σ : ℝ} (hL : 0 ≤ L) (hξ : EucLip L ξ)
    (hξrange : ∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1)
    (hξE : ∀ x ∈ U, x ∉ E → ξ x = 0) (hξK : ∀ x ∈ U, x ∉ K → ξ x = 0)
    {h F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict U))
    {qhat : Vec d → Vec d} (hqhat : MemVectorL2On U qhat)
    {Vflat w : H1Function U} (φ : H10Function U)
    (hPoisson : ∀ t : H10Function U,
      σ * (∫ x in U, vecDot (φ.grad x) (t.grad x)) = ∫ x in U, h x * t x)
    (hw : ∀ t : H10Function U,
      σ * (∫ x in U, vecDot (w.grad x) (t.grad x)) = ∫ x in U, F x * t x)
    (hQ : ∀ t : H10Function U, (∫ x in U, vecDot (qhat x) (t.grad x)) = ∫ x in U, F x * t x)
    (hTrace : ∃ t : H10Function U,
      t.toFun =ᵐ[volume.restrict U] (fun x => Vflat.toFun x - w.toFun x) ∧
      t.grad =ᵐ[volume.restrict U] (fun x => Vflat.grad x - w.grad x)) :
    let Dξφ := fun x => ξ x • φ.grad x + φ.toFun x • classicalGradient ξ x
    let Drest := fun x => (1 - ξ x) • φ.grad x - φ.toFun x • classicalGradient ξ x
    (∫ x in U, (Vflat.toFun x - w.toFun x) * h x) =
      (∫ x in E, vecDot (σ • Vflat.grad x - qhat x) (Dξφ x)) +
      σ * (∫ x in U, vecDot (Vflat.grad x) (Drest x)) -
      ∫ x in U, (1 - ξ x) * F x * φ.toFun x := by
  classical
  intro Dξφ Drest
  let v := mulLip hU φ.toH1Function hξ hL (fun x => (abs_of_nonneg (hξrange x).1).trans_le (hξrange x).2)
  let φin := toH10OfCompact hU v hKU hK (fun x hx hnx => by
    change ξ x * φ.toFun x = 0
    rw [hξK x hx hnx, zero_mul])
  obtain ⟨t, ht, hDt⟩ := hTrace
  have htest : (∫ x in U, (Vflat.toFun x - w.toFun x) * h x) =
      σ * (∫ x in U, vecDot (Vflat.grad x) (φ.grad x)) -
        σ * (∫ x in U, vecDot (w.grad x) (φ.grad x)) := by
    have hEq := hPoisson t
    have hval : (∫ x in U, h x * t x) = ∫ x in U, (Vflat.toFun x - w.toFun x) * h x := by
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      rw [hx]
      exact mul_comm _ _
    have hDot : (∫ x in U, vecDot (φ.grad x) (t.grad x)) =
        ∫ x in U, vecDot (Vflat.grad x) (φ.grad x) - vecDot (w.grad x) (φ.grad x) := by
      apply integral_congr_ae
      filter_upwards [hDt] with x hx
      rw [hx]
      change φ.grad x ⬝ᵥ (Vflat.grad x - w.grad x) = _
      rw [dotProduct_sub, dotProduct_comm (φ.grad x) (Vflat.grad x),
        dotProduct_comm (φ.grad x) (w.grad x)]
      rfl
    rw [hval, hDot, integral_sub
      (integrableOn_vecDot_of_memVectorL2On Vflat.gradMemL2 φ.toH1Function.gradMemL2)
      (integrableOn_vecDot_of_memVectorL2On w.gradMemL2 φ.toH1Function.gradMemL2),
      mul_sub] at hEq
    exact hEq.symm
  let φout := h10Sub φ φin
  have hout : φout.grad = Drest := by
    funext x i
    change φ.grad x i - (ξ x * φ.grad x i + φ.toFun x * classicalGradient ξ x i) =
      (1 - ξ x) * φ.grad x i - φ.toFun x * classicalGradient ξ x i
    ring
  have hsplit : (∫ x in U, vecDot (Vflat.grad x) (φ.grad x)) =
      (∫ x in U, vecDot (Vflat.grad x) (φin.grad x)) +
        ∫ x in U, vecDot (Vflat.grad x) (φout.grad x) := by
    rw [← integral_add
      (integrableOn_vecDot_of_memVectorL2On Vflat.gradMemL2 φin.toH1Function.gradMemL2)
      (integrableOn_vecDot_of_memVectorL2On Vflat.gradMemL2 φout.toH1Function.gradMemL2)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change Vflat.grad x ⬝ᵥ φ.grad x = Vflat.grad x ⬝ᵥ φin.grad x +
        Vflat.grad x ⬝ᵥ (φ.grad x - φin.grad x)
      rw [dotProduct_sub, add_sub_cancel]
  have hJ : (∫ x in E, vecDot (σ • Vflat.grad x - qhat x) (Dξφ x)) =
      σ * (∫ x in U, vecDot (Vflat.grad x) (φin.grad x)) -
        ∫ x in U, vecDot (qhat x) (φin.grad x) := by
    have heq : (fun x => E.indicator (fun y => vecDot (σ • Vflat.grad y - qhat y) (Dξφ y)) x) =ᵐ[
        volume.restrict U] fun x => vecDot (σ • Vflat.grad x - qhat x) (φin.grad x) := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      by_cases hm : x ∈ E
      · rw [indicator_of_mem hm]
        rfl
      · have hzero := hξE x hx hm
        rw [indicator_of_notMem hm]
        change 0 = vecDot _ (Dξφ x)
        simp only [Dξφ, hzero, gradient_eq_zero_of_nonnegative (fun y => (hξrange y).1) hzero,
          zero_smul, smul_zero, add_zero, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [← inter_eq_right.mpr hEU, ← setIntegral_indicator hE, integral_congr_ae heq]
    simp_rw [dot_smul_sub]
    rw [integral_sub, integral_const_mul]
    · exact (integrableOn_vecDot_of_memVectorL2On Vflat.gradMemL2
        φin.toH1Function.gradMemL2).const_mul _
    · exact integrableOn_vecDot_of_memVectorL2On hqhat φin.toH1Function.gradMemL2
  have hFsplit : (∫ x in U, F x * φ x) =
      (∫ x in U, F x * φin x) + ∫ x in U, (1 - ξ x) * F x * φ.toFun x := by
    have hr : IntegrableOn (fun x => (1 - ξ x) * F x * φ.toFun x) U := by
      apply (integrableOn_mul_of_memL2On hF φout.toH1Function.memL2).congr
      exact Filter.Eventually.of_forall fun x => by
        change F x * (φ.toFun x - ξ x * φ.toFun x) = _
        ring
    rw [← integral_add (integrableOn_mul_of_memL2On hF φin.toH1Function.memL2) hr]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change F x * φ.toFun x = F x * (ξ x * φ.toFun x) + (1 - ξ x) * F x * φ.toFun x
      ring
  rw [htest, hsplit, hw φ, hFsplit, hJ, hQ φin, ← hout]
  ring

end IsotropicDrift.Foundations.DirichletCore
