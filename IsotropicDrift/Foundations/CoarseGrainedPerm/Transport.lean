/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrained.Defs
public import IsotropicDrift.Foundations.CoarseGrainedPerm.BlockConj
public import IsotropicDrift.Foundations.CoarseGrainedPerm.OrthoEquiv
import IsotropicDrift.Foundations.CoarseGrainedPerm.H10Transport
import IsotropicDrift.Foundations.CoarseGrainedPerm.LinearAverage
import IsotropicDrift.Foundations.Scaling.Affine

/-!
# Orthogonal transport of the admissible fields

For orthogonal `R`, `φ ↦ φ(R ·)` and `g ↦ Rᵗ g(R ·)` carry the admissible fields of
`(U, c)` onto those of `(Rᵗ U, Rᵗ c(R ·) R)`, with the same averaged energies for the loads
`(R p, R q)` and `(p, q)` respectively.
-/

@[expose] public section

open MeasureTheory Matrix PDE IsotropicDrift.Foundations.Scaling

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (Vec d)} {R : Matrix (Fin d) (Fin d) ℝ}

private theorem image_symm_image (hR : Rᵀ * R = 1) (U : Set (Vec d)) :
    (orthoEquiv R hR).symm '' (orthoEquiv R hR '' U) = U :=
  (orthoEquiv R hR).symm.toEquiv.image_symm_image U |>.trans rfl

private theorem grad_transport (hR : Rᵀ * R = 1) (φ : H10Function U) (y : Vec d) :
    (h10CompLinearEquiv (orthoEquiv R hR) φ).grad y = Rᵀ *ᵥ φ.grad (R *ᵥ y) := by
  funext i
  rw [h10CompLinearEquiv_grad]
  change vecDot (φ.grad (R *ᵥ y)) (R *ᵥ basisVec i) = _
  rw [← vecDot_mulVec_transpose, vecDot_basisVec_right]

private theorem grad_transport_back (hR : Rᵀ * R = 1) (ψ : H1Function (orthoEquiv R hR '' U))
    (y : Vec d) :
    (castH1 (image_symm_image hR U) (ψ.compLinearEquiv (orthoEquiv R hR).symm)).grad (R *ᵥ y) =
      R *ᵥ ψ.grad y := by
  funext i
  rw [castH1_grad, H1Function.compLinearEquiv_grad_apply]
  have h1 : (orthoEquiv R hR) (R *ᵥ y) = y := by
    simp [Matrix.mulVec_mulVec, hR]
  rw [ContinuousLinearEquiv.symm_symm, h1, orthoEquiv_apply,
    vecDot_mulVec_transpose', vecDot_basisVec_right]

private theorem isSolenoidalZero_transport (hR : Rᵀ * R = 1) {g : Vec d → Vec d}
    (hg : IsSolenoidalZero U g) :
    IsSolenoidalZero (orthoEquiv R hR '' U) (fun y => Rᵀ *ᵥ g (R *ᵥ y)) := by
  set e := orthoEquiv R hR with he
  refine ⟨fun i => ?_, fun ψ => ?_⟩
  · have h : ∀ j, MemLp (fun y => g (R *ᵥ y) j) 2 (volume.restrict (e '' U)) := fun j =>
      H1Function.memL2On_comp_symm e (f := fun x => g x j) (hg.1 j)
    have := memLp_finsetSum' (Finset.univ : Finset (Fin d)) (p := 2)
      (f := fun j y => Rᵀ i j * g (R *ᵥ y) j) (fun j _ => (h j).const_mul (Rᵀ i j))
    convert this using 1
    funext y
    simp [Matrix.mulVec, dotProduct]
  · set ψ0 : H1Function U := castH1 (image_symm_image hR U) (ψ.compLinearEquiv e.symm) with hψ0
    have hpt : ∀ y, vecDot (Rᵀ *ᵥ g (R *ᵥ y)) (ψ.grad y) =
        vecDot (g (R *ᵥ y)) (ψ0.grad (R *ᵥ y)) := fun y => by
      rw [hψ0, grad_transport_back hR ψ y, vecDot_mulVec_transpose]
    have h := setIntegral_comp_linearEquiv e U (fun y => vecDot (g (e.symm y)) (ψ0.grad (e.symm y)))
    have h0 : ∫ x in U, vecDot (g x) (ψ0.grad x) = 0 := hg.2 ψ0
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h
    rw [h0] at h
    have hk : (|(LinearMap.det e.toLinearMap)⁻¹| : ℝ) ≠ 0 :=
      abs_ne_zero.2 (inv_ne_zero (isUnit_iff_ne_zero.mp e.toLinearEquiv.isUnit_det'))
    have := (smul_eq_zero.1 h.symm).resolve_left hk
    simp_rw [hpt]
    exact this

private theorem elim_transport (hR : Rᵀ * R = 1) (p q a b : Vec d) :
    Sum.elim (p + Rᵀ *ᵥ a) (q + Rᵀ *ᵥ b) = diagBlock Rᵀ *ᵥ Sum.elim (R *ᵥ p + a) (R *ᵥ q + b) := by
  have h : ∀ x : Vec d, Rᵀ *ᵥ (R *ᵥ x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  simp [diagBlock, Matrix.fromBlocks_mulVec, Matrix.mulVec_add, h]

private theorem dot_transport {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x z : ι → ℝ) :
    (Mᵀ *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (M *ᵥ z) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private theorem quad_transport (hR : Rᵀ * R = 1) (c : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d ⊕ Fin d → ℝ) :
    (diagBlock Rᵀ *ᵥ v) ⬝ᵥ (blockMatrix (Rᵀ * c * R) *ᵥ (diagBlock Rᵀ *ᵥ v)) =
      v ⬝ᵥ (blockMatrix c *ᵥ v) := by
  have hD : diagBlock R * diagBlock Rᵀ = 1 := by
    simpa [diagBlock_transpose] using diagBlock_mul_transpose_self hR
  have key : blockMatrix (Rᵀ * c * R) *ᵥ (diagBlock Rᵀ *ᵥ v) =
      diagBlock Rᵀ *ᵥ (blockMatrix c *ᵥ v) := by
    rw [blockMatrix_conj hR, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc (diagBlock Rᵀ * blockMatrix c), hD, Matrix.mul_one]
  rw [key, ← diagBlock_transpose R, dot_transport, diagBlock_transpose, Matrix.mulVec_mulVec, hD,
    Matrix.one_mulVec]

private theorem energy_transport (hR : Rᵀ * R = 1) {c : Vec d → Matrix (Fin d) (Fin d) ℝ}
    (φ : H10Function U) (g : Vec d → Vec d) (p q : Vec d) :
    ⨍ x in U, (1 / 2 : ℝ) * dotProduct (Sum.elim (R *ᵥ p + φ.grad x) (R *ᵥ q + g x))
        (Matrix.mulVec (blockMatrix (c x)) (Sum.elim (R *ᵥ p + φ.grad x) (R *ᵥ q + g x))) =
      ⨍ y in orthoEquiv R hR '' U, (1 / 2 : ℝ) *
        dotProduct (Sum.elim (p + (h10CompLinearEquiv (orthoEquiv R hR) φ).grad y)
          (q + Rᵀ *ᵥ g (R *ᵥ y)))
          (Matrix.mulVec (blockMatrix (Rᵀ * c (R *ᵥ y) * R))
            (Sum.elim (p + (h10CompLinearEquiv (orthoEquiv R hR) φ).grad y)
              (q + Rᵀ *ᵥ g (R *ᵥ y)))) := by
  rw [← setAverage_comp_linearEquiv_symm (orthoEquiv R hR) U]
  congr 1
  funext y
  simp only [orthoEquiv_symm_apply, grad_transport hR, elim_transport hR, quad_transport hR]

theorem cgEnergies_subset_orth (hR : Rᵀ * R = 1) {c : Vec d → Matrix (Fin d) (Fin d) ℝ}
    (p q : Vec d) :
    cgEnergies U c (R *ᵥ p) (R *ᵥ q) ⊆
      cgEnergies ((fun x => Rᵀ *ᵥ x) '' U) (fun x => Rᵀ * c (R *ᵥ x) * R) p q := by
  rintro _ ⟨φ, g, hg, rfl⟩
  exact ⟨h10CompLinearEquiv (orthoEquiv R hR) φ, fun y => Rᵀ *ᵥ g (R *ᵥ y),
    isSolenoidalZero_transport hR hg, energy_transport hR φ g p q⟩

/-- The set of energies is transported exactly: loads `(R p, R q)` on `(U, c)` correspond to
loads `(p, q)` on `(Rᵗ U, Rᵗ c(R ·) R)`. -/
theorem cgEnergies_orth (hR : Rᵀ * R = 1) {c : Vec d → Matrix (Fin d) (Fin d) ℝ} (p q : Vec d) :
    cgEnergies ((fun x => Rᵀ *ᵥ x) '' U) (fun x => Rᵀ * c (R *ᵥ x) * R) p q =
      cgEnergies U c (R *ᵥ p) (R *ᵥ q) := by
  refine Set.Subset.antisymm ?_ (cgEnergies_subset_orth hR p q)
  have hR' : (Rᵀ)ᵀ * Rᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 hR
  have h := cgEnergies_subset_orth (U := (fun x => Rᵀ *ᵥ x) '' U) hR'
    (c := fun x => Rᵀ * c (R *ᵥ x) * R) (R *ᵥ p) (R *ᵥ q)
  have hp : ∀ x : Vec d, Rᵀ *ᵥ (R *ᵥ x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have hp' : ∀ x : Vec d, R *ᵥ (Rᵀ *ᵥ x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.1 hR, Matrix.one_mulVec]
  have hset : (fun x => (Rᵀ)ᵀ *ᵥ x) '' ((fun x => Rᵀ *ᵥ x) '' U) = U := by
    rw [Set.image_image]
    simp [Matrix.transpose_transpose, hp']
  have hc : (fun x => (Rᵀ)ᵀ * (Rᵀ * c (R *ᵥ (Rᵀ *ᵥ x)) * R) * Rᵀ) = c := by
    funext x
    simp only [Matrix.transpose_transpose, hp' x]
    have h1 : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
    calc R * (Rᵀ * c (x) * R) * Rᵀ = (R * Rᵀ) * c x * (R * Rᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = c x := by rw [h1]; simp
  simp only [hp] at h
  rw [hset, hc] at h
  exact h

end IsotropicDrift.Foundations
