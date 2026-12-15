/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Defs
public import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Sobolev.H1.VectorL2Bounds

/-!
# The Poisson pairing identity

Splitting the Poisson test by the boundary cutoff and using the solenoidal
current gives the three integrals of Section 11.
-/

public section

open MeasureTheory Filter Set PDE

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {U R S B : Set (Vec d)}

private theorem integral_of_vanishes_off {f : Vec d → ℝ} (hf : IntegrableOn f U)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hz : f =ᵐ[volume.restrict (U \ A)] 0) :
    (∫ x in U, f x) = ∫ x in A, f x := by
  rw [← integral_inter_add_sdiff hA hf, inter_eq_right.mpr hAU, integral_congr_ae hz,
    Pi.zero_def, integral_zero, add_zero]

/-- Identity in Section 11, written with the product tests already
constructed. Terms containing the cutoff test's gradient are restricted
to its depth region and to the points off the retained grid. -/
theorem constitutive_poisson_pairing_identity
    (hUm : MeasurableSet U) (hRm : MeasurableSet R) (hRU : R ⊆ U)
    (hSm : MeasurableSet S) (hSU : S ⊆ U)
    (hBm : MeasurableSet B)
    (hcover : ∀ᵐ x ∂volume.restrict (U \ R), x ∈ S)
    {q : Vec d → Vec d} (hq : MemVectorL2On U q)
    (hq₀ : ∀ ψ : H10Function U, ∫ x in U, vecDot (q x) (ψ.grad x) = 0)
    (W Vbar : H1Function U) (htr : SameTrace W Vbar)
    (hbar : ∀ ψ : H10Function U, ∫ x in U, vecDot (Vbar.grad x) (ψ.grad x) = 0)
    {σ : ℝ} {η : Vec d → ℝ}
    (φ φ₁ φ₂ : H10Function U)
    (hφ : ∀ ψ : H10Function U,
      σ * (∫ x in U, vecDot (φ.grad x) (ψ.grad x)) = ∫ x in U, η x * ψ.toFun x)
    (hφ₁₂ : ∀ x, φ₁.grad x + φ₂.grad x = φ.grad x)
    (hφ₁R : ∀ x ∈ R, φ₁.grad x = φ.grad x)
    (hφ₁B : ∀ x ∈ U \ B, φ₁.grad x = 0)
    (hφ₂S : ∀ x ∈ U \ S, φ₂.grad x = 0) :
    let g := fun x => q x - σ • W.grad x
    (∫ x in U, (W.toFun x - Vbar.toFun x) * η x) =
      -(∫ x in R, vecDot (g x) (φ.grad x)) -
      (∫ x in (U \ R) ∩ B ∩ S, vecDot (g x) (φ₁.grad x)) +
      σ * (∫ x in S, vecDot (W.grad x) (φ₂.grad x)) := by
  intro g
  have hg : MemVectorL2On U g := fun i => (hq i).sub ((W.gradMemL2 i).const_mul σ)
  obtain ⟨ψ, hψ, hψg⟩ := htr
  have hψL : (∫ x in U, (W.toFun x - Vbar.toFun x) * η x) = ∫ x in U, η x * ψ.toFun x := by
    apply integral_congr_ae
    filter_upwards [hψ] with x hx
    rw [hx, mul_comm]
  have hψR : (∫ x in U, vecDot (φ.grad x) (ψ.grad x)) =
      (∫ x in U, vecDot (W.grad x) (φ.grad x)) - ∫ x in U, vecDot (Vbar.grad x) (φ.grad x) := by
    rw [← integral_sub (integrableOn_vecDot_of_memVectorL2On W.gradMemL2 φ.gradMemL2)
      (integrableOn_vecDot_of_memVectorL2On Vbar.gradMemL2 φ.gradMemL2)]
    apply integral_congr_ae
    filter_upwards [hψg] with x hx
    rw [← hx, vecDot_comm (φ.grad x)]
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hψL, ← hφ ψ, hψR, hbar φ, sub_zero]
  have hsplit : (∫ x in U, vecDot (W.grad x) (φ.grad x)) =
      (∫ x in U, vecDot (W.grad x) (φ₁.grad x)) +
      ∫ x in U, vecDot (W.grad x) (φ₂.grad x) := by
    rw [← integral_add (integrableOn_vecDot_of_memVectorL2On W.gradMemL2 φ₁.gradMemL2)
      (integrableOn_vecDot_of_memVectorL2On W.gradMemL2 φ₂.gradMemL2)]
    congr 1
    funext x
    change W.grad x ⬝ᵥ φ.grad x = W.grad x ⬝ᵥ φ₁.grad x + W.grad x ⬝ᵥ φ₂.grad x
    rw [← dotProduct_add, hφ₁₂]
  have hres : (∫ x in U, vecDot (g x) (φ₁.grad x)) =
      -(σ * ∫ x in U, vecDot (W.grad x) (φ₁.grad x)) := by
    have e : (fun x => vecDot (g x) (φ₁.grad x)) = fun x =>
        vecDot (q x) (φ₁.grad x) - σ * vecDot (W.grad x) (φ₁.grad x) := by
      funext x
      change ((q x - σ • W.grad x) ⬝ᵥ φ₁.grad x) = _
      rw [sub_dotProduct, smul_dotProduct]
      rfl
    rw [e, integral_sub (integrableOn_vecDot_of_memVectorL2On hq φ₁.gradMemL2)
      ((integrableOn_vecDot_of_memVectorL2On W.gradMemL2 φ₁.gradMemL2).const_mul σ),
      integral_const_mul, hq₀ φ₁, zero_sub]
  have hV₂ : (∫ x in U, vecDot (W.grad x) (φ₂.grad x)) =
      ∫ x in S, vecDot (W.grad x) (φ₂.grad x) := by
    apply integral_of_vanishes_off (integrableOn_vecDot_of_memVectorL2On W.gradMemL2 φ₂.gradMemL2) hSm hSU
    filter_upwards [ae_restrict_mem (hUm.diff hSm)] with x hx
    rw [hφ₂S x hx]
    exact dotProduct_zero _
  have hR₁ : (∫ x in R, vecDot (g x) (φ₁.grad x)) = ∫ x in R, vecDot (g x) (φ.grad x) := by
    apply setIntegral_congr_fun hRm
    intro x hx
    exact congrArg (vecDot (g x)) (hφ₁R x hx)
  have hS₁ : (∫ x in U \ R, vecDot (g x) (φ₁.grad x)) =
      ∫ x in (U \ R) ∩ B ∩ S, vecDot (g x) (φ₁.grad x) := by
    let D := U \ R
    have hDU : D ⊆ U := sdiff_subset
    have hi := (integrableOn_vecDot_of_memVectorL2On hg φ₁.gradMemL2).mono_set hDU
    rw [← integral_inter_add_sdiff hBm hi]
    have hzero : (∫ x in D \ B, vecDot (g x) (φ₁.grad x)) = 0 := by
      refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards [ae_restrict_mem (hUm.diff hRm |>.diff hBm)] with x hx
      rw [hφ₁B x ⟨hx.1.1, hx.2⟩]
      exact dotProduct_zero _
    rw [hzero, add_zero]
    rw [← integral_inter_add_sdiff hSm (hi.mono_set inter_subset_left)]
    have hempty : volume ((D ∩ B) \ S) = 0 := by
      have hh := ae_iff.mp hcover
      change (volume.restrict D) Sᶜ = 0 at hh
      rw [Measure.restrict_apply hSm.compl] at hh
      have hsub : (D ∩ B) \ S ⊆ Sᶜ ∩ D := fun _ hx => ⟨hx.2, hx.1.1⟩
      exact measure_mono_null hsub hh
    rw [setIntegral_measure_zero _ hempty, add_zero]
  have hcut : (∫ x in U, vecDot (g x) (φ₁.grad x)) =
      (∫ x in R, vecDot (g x) (φ.grad x)) +
      ∫ x in (U \ R) ∩ B ∩ S, vecDot (g x) (φ₁.grad x) := by
    rw [← integral_inter_add_sdiff hRm (integrableOn_vecDot_of_memVectorL2On hg φ₁.gradMemL2),
      inter_eq_right.mpr hRU, hR₁, hS₁]
  rw [hsplit, mul_add, hV₂]
  linarith only [hres, hcut]

end IsotropicDrift.Foundations.ConstitutiveCore
