/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.DistributionWeyl
public import IsotropicDrift.Foundations.Neumann.LocalGradientLp
import PDEFoundation.PDE.HarmonicBochner

/-!
# Differentiation of the Poisson equation

The scalar Poisson equation in the Neumann problem differentiates to a flux equation.
The integration-by-parts proof generalizes EllipticRegularityLean's
`integral_mul_laplacian_eq_zero_of_weakHarmonic`.
-/

@[expose] public section

open MeasureTheory PDE Set

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

private theorem integrableOn_mul_of_memL2On_of_continuous_hasCompactSupport
    {U : Set (Vec d)} {u g : Vec d → ℝ}
    (hu : MemL2On U u) (hg : Continuous g) (hgc : HasCompactSupport g) :
    IntegrableOn (fun x => u x * g x) U := by
  apply integrableOn_mul_of_memL2On hu
  exact (hg.memLp_of_hasCompactSupport (μ := volume) (p := 2) hgc).restrict U

/-- Integration by parts for the scalar Laplacian pairing. -/
theorem integral_mul_laplacian_eq_neg_grad_pair
    {U : Set (Vec d)} (h : H1Function U)
    (ψ : Vec d → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hsupp : tsupport ψ ⊆ U) :
    (∫ x in U, h.toFun x * euclideanCoordLaplacian ψ x) =
      -(∫ x in U, vecDot (h.grad x) (classicalGradient ψ x)) := by
  have hdψ : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) (euclideanCoordDeriv i ψ) :=
    fun i => contDiff_euclideanCoordDeriv hψ i
  have hdψc : ∀ i : Fin d, HasCompactSupport (euclideanCoordDeriv i ψ) :=
    fun i => hasCompactSupport_euclideanCoordDeriv hψc i
  have hdψs : ∀ i : Fin d, tsupport (euclideanCoordDeriv i ψ) ⊆ U :=
    fun i => (tsupport_euclideanCoordDeriv_subset_tsupport i ψ).trans hsupp
  have hddψ : ∀ i : Fin d, Continuous (euclideanCoordSecondDeriv i i ψ) := by
    intro i
    exact ((contDiff_euclideanCoordDeriv (hdψ i) i).continuous)
  have hddψc : ∀ i : Fin d, HasCompactSupport (euclideanCoordSecondDeriv i i ψ) :=
    fun i => hasCompactSupport_euclideanCoordDeriv (hdψc i) i
  have hintL : ∀ i : Fin d,
      IntegrableOn (fun x => h.toFun x * euclideanCoordSecondDeriv i i ψ x) U volume :=
    fun i => integrableOn_mul_of_memL2On_of_continuous_hasCompactSupport
      h.memL2 (hddψ i) (hddψc i)
  have hintR : ∀ i : Fin d,
      IntegrableOn (fun x => h.grad x i * euclideanCoordDeriv i ψ x) U volume :=
    fun i => integrableOn_mul_of_memL2On_of_continuous_hasCompactSupport
      (h.grad_memL2 i) (hdψ i).continuous (hdψc i)
  have key : ∀ i : Fin d,
      ∫ x in U, h.toFun x * euclideanCoordSecondDeriv i i ψ x ∂volume =
        -∫ x in U, h.grad x i * euclideanCoordDeriv i ψ x ∂volume := fun i =>
    h.hasWeakGradient i (euclideanCoordDeriv i ψ) (hdψ i) (hdψc i) (hdψs i)
  have hsplitL :
      ∫ x in U, h.toFun x * euclideanCoordLaplacian ψ x ∂volume =
        ∑ i : Fin d, ∫ x in U, h.toFun x * euclideanCoordSecondDeriv i i ψ x ∂volume := by
    have hpt : ∀ x : Vec d, h.toFun x * euclideanCoordLaplacian ψ x =
        ∑ i : Fin d, h.toFun x * euclideanCoordSecondDeriv i i ψ x := by
      intro x
      rw [euclideanCoordLaplacian, Finset.mul_sum]
    simp only [hpt]
    exact integral_finsetSum Finset.univ fun i _ => hintL i
  have hsplitR :
      ∫ x in U, vecDot (h.grad x) (classicalGradient ψ x) ∂volume =
        ∑ i : Fin d, ∫ x in U, h.grad x i * euclideanCoordDeriv i ψ x ∂volume := by
    have hpt : ∀ x : Vec d, vecDot (h.grad x) (classicalGradient ψ x) =
        ∑ i : Fin d, h.grad x i * euclideanCoordDeriv i ψ x := fun _ => rfl
    simp only [hpt]
    exact integral_finsetSum Finset.univ fun i _ => hintR i
  calc ∫ x in U, h.toFun x * euclideanCoordLaplacian ψ x ∂volume
      = ∑ i : Fin d, ∫ x in U, h.toFun x * euclideanCoordSecondDeriv i i ψ x ∂volume :=
        hsplitL
    _ = ∑ i : Fin d, -∫ x in U, h.grad x i * euclideanCoordDeriv i ψ x ∂volume :=
        Finset.sum_congr rfl fun i _ => key i
    _ = -∑ i : Fin d, ∫ x in U, h.grad x i * euclideanCoordDeriv i ψ x ∂volume :=
        Finset.sum_neg_distrib _
    _ = -∫ x in U, vecDot (h.grad x) (classicalGradient ψ x) ∂volume := by rw [hsplitR]

/-- Compact smooth tests express the interior scalar Poisson equation. -/
def IsWeakPoissonOn {U : Set (Vec d)} (u : H1Function U) (g : Vec d → ℝ) : Prop :=
  ∀ φ : WeakTestFunction U,
    (∫ x in U, vecDot (u.grad x) (classicalGradient φ.toFun x)) =
      ∫ x in U, g x * φ.toFun x

private theorem tsupport_coordLaplacian_subset {φ : Vec d → ℝ} :
    tsupport (euclideanCoordLaplacian φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra hx'
  apply hx
  unfold euclideanCoordLaplacian
  apply Finset.sum_eq_zero
  intro j _
  exact image_eq_zero_of_notMem_tsupport fun hj =>
    hx' ((tsupport_euclideanCoordDeriv_subset_tsupport j φ)
      ((tsupport_euclideanCoordDeriv_subset_tsupport j (euclideanCoordDeriv j φ)) hj))

private theorem deriv_coordLaplacian {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (i : Fin d) (x : Vec d) :
    euclideanCoordDeriv i (euclideanCoordLaplacian φ) x =
      euclideanCoordLaplacian (euclideanCoordDeriv i φ) x := by
  have hD (j : Fin d) := ((contDiff_euclideanCoordSecondDeriv hφ j j).differentiable
    (by simp) x).hasFDerivAt
  have hS := HasFDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => hD j
  have hf : (∑ j : Fin d, euclideanCoordSecondDeriv j j φ) = euclideanCoordLaplacian φ := by
    funext y
    simp only [Finset.sum_apply, euclideanCoordLaplacian]
  rw [hf] at hS
  rw [euclideanCoordDeriv, hS.fderiv, sum_apply, euclideanCoordLaplacian]
  exact Finset.sum_congr rfl fun j _ => (euclideanCoordThirdDeriv_diag_right_comm hφ i j x).symm

/-- Solving a flux equation for `-g eᵢ` subtracts the distributional
Laplacian of the `i`th derivative of a scalar Poisson solution. -/
theorem IsWeakPoissonOn.sub_flux_isDistributionallyHarmonicOn
    {U : Set (Vec d)} {u v : H1Function U} {g : Vec d → ℝ}
    (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hu : IsWeakPoissonOn u g) (i : Fin d)
    (hv : IsWeakSolution v 0 (fun x => (-g x) • basisVec i)) :
    IsDistributionallyHarmonicOn U (fun x => u.grad x i - v.toFun x) := by
  intro φ
  let ψ : WeakTestFunction U :=
    ⟨euclideanCoordDeriv i φ.toFun, contDiff_euclideanCoordDeriv φ.contDiff i,
      hasCompactSupport_euclideanCoordDeriv φ.hasCompactSupport i,
      (tsupport_euclideanCoordDeriv_subset_tsupport i _).trans φ.tsupport_subset⟩
  let L := euclideanCoordLaplacian φ.toFun
  have hLc : ContDiff ℝ (⊤ : ℕ∞) L := by
    unfold L euclideanCoordLaplacian
    exact ContDiff.sum (fun j _ => contDiff_euclideanCoordSecondDeriv φ.contDiff j j)
  have hLs : tsupport L ⊆ tsupport φ.toFun := tsupport_coordLaplacian_subset
  have hLcomp : HasCompactSupport L :=
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport L) hLs
  have hdi := u.hasWeakGradient i L hLc hLcomp (hLs.trans φ.tsupport_subset)
  have hComm : (fun x => (fderiv ℝ L x) (basisVec i)) = euclideanCoordLaplacian ψ.toFun :=
    funext (deriv_coordLaplacian φ.contDiff i)
  have hU := integral_mul_laplacian_eq_neg_grad_pair u ψ.toFun ψ.contDiff
    ψ.hasCompactSupport ψ.tsupport_subset
  rw [← hComm] at hU
  rw [hU, hu ψ, neg_inj] at hdi
  have hL₂ := (hLc.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hLcomp).restrict U
  have hInt1 := integrableOn_mul_of_memL2On (u.grad_memL2 i) hL₂
  have hInt2 := integrableOn_mul_of_memL2On v.memL2 hL₂
  have hV := integral_mul_laplacian_eq_neg_grad_pair v φ.toFun φ.contDiff
    φ.hasCompactSupport φ.tsupport_subset
  have hTest := ((hv.to_identity_divergence_form ho hb) φ).2
  have hF (x : Vec d) :
      vecDot ((-(fun y => (-g y) • basisVec i)) x) (classicalGradient φ.toFun x) =
        g x * ψ.toFun x := by
    have hneg : (-(fun y => (-g y) • basisVec i)) x = g x • basisVec i := by
      simp only [Pi.neg_apply, neg_smul, neg_neg]
    rw [hneg]
    rw [show vecDot (g x • basisVec i) (classicalGradient φ.toFun x) =
        g x * vecDot (basisVec i) (classicalGradient φ.toFun x) by
          simp only [vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]]
    rw [vecDot_basisVec_left]
    rfl
  have hTest' : (∫ x in U, vecDot (v.grad x) (classicalGradient φ.toFun x)) =
      -(∫ x in U, g x * ψ.toFun x) := by
    have hOne (x : Vec d) : matVecMul (1 : Mat d) (v.grad x) = v.grad x :=
      Matrix.one_mulVec _
    change (∫ x in U, vecDot (matVecMul 1 (v.grad x)) (classicalGradient φ.toFun x)) =
      (∫ x in U, (0 : Vec d → ℝ) x * φ.toFun x) -
        (∫ x in U, vecDot ((-(fun y => (-g y) • basisVec i)) x) (classicalGradient φ.toFun x)) at hTest
    simpa only [hOne, Pi.zero_apply,
      zero_mul, integral_zero, zero_sub, hF] using hTest
  change (∫ x in U, (u.grad x i - v.toFun x) * L x) = 0
  simp only [sub_mul]
  rw [integral_sub hInt1 hInt2, ← hdi, hV]
  rw [hTest', neg_neg, sub_self]

end IsotropicDrift.Foundations.Neumann
