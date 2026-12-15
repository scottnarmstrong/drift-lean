/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import Homogenization.Geometry.SignedPermutation

/-!
# The realization space is invariant under signed permutations (Section 6)

`ω^R = (Rᵗ a(R·) R, Rᵗ b₀(R·), …)` lies in the realization space when `ω` does.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem existsrun_perm_normSq {R : PDE.Mat d} (hR : Rᵀ * R = 1) (ξ : PDE.Vec d) :
    PDE.vecNormSq (R *ᵥ ξ) = PDE.vecNormSq ξ := by
  change (R *ᵥ ξ) ⬝ᵥ (R *ᵥ ξ) = ξ ⬝ᵥ ξ
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

private theorem existsrun_perm_quad (R M : PDE.Mat d) (ξ : PDE.Vec d) :
    ξ ⬝ᵥ ((Rᵀ * M * R) *ᵥ ξ) = (R *ᵥ ξ) ⬝ᵥ (M *ᵥ (R *ᵥ ξ)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm]

private theorem existsrun_perm_inv {R : PDE.Mat d} (hR : Rᵀ * R = 1) (M : PDE.Mat d) :
    (Rᵀ * M * R)⁻¹ = Rᵀ * M⁻¹ * R := by
  have h' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hR,
    Matrix.inv_eq_left_inv h', Matrix.mul_assoc]

/-- A signed permutation of a realization of the realization space lies in the realization
space. -/
theorem existsrun_inRealizationSpace_perm {Lam : ℝ} {ω : Realization d}
    (hω : InRealizationSpace Lam ω) {R : PDE.Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) :
    InRealizationSpace Lam (ω.perm R) := by
  have hRR : Rᵀ * R = 1 := hR.transpose_mul_self
  have hmp : MeasurePreserving (fun x : PDE.Vec d => R *ᵥ x) volume volume :=
    Homogenization.measurePreserving_matVecMul_signedPermutation hR
  refine ⟨?_, ?_, fun m K hK i => ?_⟩
  · have hc : Continuous fun M : PDE.Mat d => Rᵀ * M * R :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact hc.comp_aestronglyMeasurable (hω.1.comp_measurePreserving hmp)
  · filter_upwards [hmp.quasiMeasurePreserving.ae hω.2.1] with x hx
    intro ξ
    have h := hx (R *ᵥ ξ)
    rw [existsrun_perm_normSq hRR] at h
    change PDE.vecNormSq ξ ≤ ξ ⬝ᵥ ((Rᵀ * ω.a (R *ᵥ x) * R) *ᵥ ξ) ∧
      Lam⁻¹ * PDE.vecNormSq ξ ≤ ξ ⬝ᵥ ((Rᵀ * ω.a (R *ᵥ x) * R)⁻¹ *ᵥ ξ)
    rw [existsrun_perm_inv hRR, existsrun_perm_quad, existsrun_perm_quad]
    exact h
  · let e := Homogenization.signedPermutationHomeomorph R hR
    have himg : IsCompact ((fun x : PDE.Vec d => R *ᵥ x) '' K) :=
      hK.image (continuous_const.matrix_mulVec continuous_id)
    have hpre : (fun x : PDE.Vec d => R *ᵥ x) ⁻¹' ((fun x : PDE.Vec d => R *ᵥ x) '' K) = K :=
      Set.preimage_image_eq _ (show Function.Injective fun x : PDE.Vec d => R *ᵥ x from
        fun x y h => by
          have := congrArg (fun v => Rᵀ *ᵥ v) h
          simpa only [Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec] using this)
    have hres := hmp.restrict_preimage (s := (fun x : PDE.Vec d => R *ᵥ x) '' K)
      himg.measurableSet
    rw [hpre] at hres
    have hsum : MemLp (fun x => ∑ j, Rᵀ i j * ω.b m (R *ᵥ x) j) (2 * d : ℕ)
        (volume.restrict K) :=
      memLp_finsetSum _ fun j _ =>
        ((hω.2.2 m _ himg j).comp_measurePreserving hres).const_mul (Rᵀ i j)
    exact hsum

end IsotropicDrift.Construction

end
