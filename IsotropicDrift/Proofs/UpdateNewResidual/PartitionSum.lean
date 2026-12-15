/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.GeomTopo.LatticeShells
import IsotropicDrift.Foundations.UpdatePartition.LatticeCurrent
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The weak gradients of a partition of unity sum to zero (Section 11)

For a locally finite partition of unity `Σ_z η_z = 1` of Euclidean-Lipschitz functions with
supports in the balls `B_{1.02 S}(z)`, `S ≥ 1`, the weak gradients (bounded) satisfy
`Σ_z ∇η_z = 0` a.e. This gives `Σ_z φ_z ∇η_z = Σ_z (φ_z - φ_{z₀}) ∇η_z` and
`Σ_z ∇η_z · 𝐪_z = Σ_z ∇η_z · (𝐪_z - 𝐪_{z₀})`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra Foundations

variable {d : ℕ}

/-- **The gradients of a partition of unity sum to zero** (Section 11). -/
theorem newres_sum_deta_eq_zero {S : ℝ} (hS : 1 ≤ S) (η : (Fin d → ℤ) → Vec d → ℝ)
    (hη1 : ∀ y, ∑ᶠ z, η z y = 1)
    (hsupp : ∀ z, tsupport (η z) ⊆ eBall (latticePoint z) (1.02 * S))
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ z, EucLip L (η z))
    (D : (Fin d → ℤ) → Vec d → Vec d)
    (hD : ∀ z, VecMemLp ⊤ univ (D z) ∧ HasWeakGradientOn univ (η z) (D z)) :
    ∀ᵐ y ∂volume, ∑ᶠ z, D z y = 0 := by
  classical
  have hae : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ z, D z y = (fun j => fderiv ℝ (η z) y (basisVec j)) ∧
      DifferentiableAt ℝ (η z) y := by
    rw [ae_all_iff]
    intro z
    filter_upwards [weak_gradient_ae_eq_fderiv_of_eucLip hL (hlip z) (hD z).1 (hD z).2,
      (hlip z).ae_differentiableAt hL] with y h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hae] with y hy
  let T := latticeBall (fun i => ⌊y i⌋) ⌈4 * S⌉₊
  have hnbhd : eBall y S ∈ nhds y := by
    refine IsOpen.mem_nhds (isOpen_lt (continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const)) continuous_const) ?_
    show vecEuclideanNorm (y - y) < S
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    linarith only [hS]
  have hT : ∀ y' ∈ eBall y S, ∀ z, z ∉ T → η z y' = 0 := by
    intro y' hy' z hz
    refine image_eq_zero_of_notMem_tsupport fun hm => hz ?_
    exact lattice_mem_box_of_overlap hS hy' (hsupp z hm)
  -- the derivatives of the weights off `T` vanish at `y`
  have hoff : ∀ z, z ∉ T → fderiv ℝ (η z) y = 0 := by
    intro z hz
    have : (η z) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
      filter_upwards [hnbhd] with y' hy'
      exact hT y' hy' z hz
    rw [this.fderiv_eq]
    simp
  -- the finite sum equals `1` near `y`
  have hsum : (fun y' => ∑ z ∈ T, η z y') =ᶠ[nhds y] fun _ => (1 : ℝ) := by
    filter_upwards [hnbhd] with y' hy'
    rw [← hη1 y', finsum_eq_sum_of_support_subset (s := T)]
    intro z hz
    by_contra hzT
    exact hz (hT y' hy' z hzT)
  have hderiv : (∑ z ∈ T, fderiv ℝ (η z) y) = 0 := by
    have h1 : HasFDerivAt (fun y' => ∑ z ∈ T, η z y') (∑ z ∈ T, fderiv ℝ (η z) y) y :=
      HasFDerivAt.fun_sum fun z _ => (hy z).2.hasFDerivAt
    have h2 : HasFDerivAt (fun y' => ∑ z ∈ T, η z y') (0 : Vec d →L[ℝ] ℝ) y :=
      (hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hsum
    exact h1.unique h2
  have hsupp' : Function.support (fun z => D z y) ⊆ ↑T := by
    intro z hz
    by_contra hzT
    refine hz ?_
    show D z y = 0
    rw [(hy z).1]
    funext j
    simp only [hoff z hzT, zero_apply, Pi.zero_apply]
  rw [finsum_eq_sum_of_support_subset _ hsupp']
  funext j
  simp only [Finset.sum_apply, Pi.zero_apply]
  have := congrArg (fun A : Vec d →L[ℝ] ℝ => A (basisVec j)) hderiv
  simp only [sum_apply, zero_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [(hy z).1]

end IsotropicDrift.Construction

end
