/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Foundations.CoarseGrainedPerm.OrthoEquiv
import PDEFoundation.Sobolev.W1p.LinearChange
import IsotropicDrift.Proofs.UpdateLinear.Closure
import IsotropicDrift.Proofs.RecordsEquivariant.FieldShift

/-!
# Weak gradients and signed permutations (`p.records`(v), Section 13)

For a signed permutation `R`, the weak gradient of `f ∘ R` is `Rᵗ (∇f) ∘ R`.
-/

public section

open MeasureTheory Set PDE
open scoped Matrix ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem hasWeakGradientOn_permField {R : Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (h : HasWeakGradientOn Set.univ f Df) (hf : LocallyIntegrable f volume)
    (hDf : ∀ j, LocallyIntegrable (fun x => Df x j) volume) :
    HasWeakGradientOn Set.univ (fun x => f (matVecMul R x))
      (fun x => matVecMul R.transpose (Df (matVecMul R x))) := by
  let e := Foundations.orthoEquiv R hR.transpose_mul_self
  have h1 := h.comp_linearEquiv_symm (by simpa [volumeOn] using hf)
    (fun j => by simpa [volumeOn] using hDf j) e
  have himg : e '' (Set.univ : Set (Vec d)) = Set.univ :=
    Set.image_univ_of_surjective e.surjective
  rw [himg] at h1
  have hs : ∀ x, e.symm x = matVecMul R x := fun x => rfl
  have ht : ∀ v : Vec d, transposeAction e.symm v = matVecMul R.transpose v := by
    intro v
    funext i
    rw [transposeAction_apply, hs]
    change vecDot v (R *ᵥ basisVec i) = (Rᵀ *ᵥ v) i
    rw [← Foundations.vecDot_mulVec_transpose, Foundations.vecDot_basisVec_right]
  simpa only [hs, ht] using h1

/-- Finite sums of weak gradients on `ℝ^d`. -/
theorem hasWeakGradientOn_finset_sum {ι : Type*} (s : Finset ι) (u : ι → Vec d → ℝ)
    (Du : ι → Vec d → Vec d) (h : ∀ i ∈ s, HasWeakGradientOn Set.univ (u i) (Du i))
    (hu : ∀ i ∈ s, LocallyIntegrable (u i) volume)
    (hD : ∀ i ∈ s, ∀ j, LocallyIntegrable (fun x => Du i x j) volume) :
    HasWeakGradientOn Set.univ (fun x => ∑ i ∈ s, u i x) (fun x => ∑ i ∈ s, Du i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasWeakGradientOn.zero_univ (d := d)
  | insert a s ha ih =>
    have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      (fun i hi => hu i (Finset.mem_insert_of_mem hi))
      (fun i hi => hD i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    refine HasWeakGradientOn.add_univ (h a (Finset.mem_insert_self _ _)) ih'
      (hu a (Finset.mem_insert_self _ _))
      (locallyIntegrable_finsetSum _ fun i hi => hu i (Finset.mem_insert_of_mem hi))
      (hD a (Finset.mem_insert_self _ _)) fun j => ?_
    have := locallyIntegrable_finsetSum s fun i hi => hD i (Finset.mem_insert_of_mem hi) j
    simpa using this

/-- A signed permutation preserves `L^q` of every bounded set. -/
theorem memLp_comp_perm_bounded {R : Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    {f : Vec d → ℝ} {q : ℝ≥0∞}
    (hf : ∀ K : Set (Vec d), Bornology.IsBounded K → MemLp f q (volume.restrict K)) :
    ∀ K : Set (Vec d), Bornology.IsBounded K →
      MemLp (fun x => f (matVecMul R x)) q (volume.restrict K) := by
  intro K hK
  let e := Homogenization.signedPermutationHomeomorph R hR
  have hbd : Bornology.IsBounded (e '' K) := by
    exact (LinearMap.toContinuousLinearMap (Matrix.toLin' R)).lipschitzWith.isBounded_image hK
  have hmp := (Homogenization.measurePreserving_matVecMul_signedPermutation hR).restrict_image_emb
    e.measurableEmbedding K
  exact (hf (e '' K) hbd).comp_measurePreserving hmp

/-- The components of `Rᵗ g(R ·)` are locally integrable when those of `g` are `L^q` on bounded
sets, `1 ≤ q`. -/
theorem locallyIntegrable_permGradient {R : Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) {g : Vec d → Vec d} {q : ℝ≥0∞}
    (hq : 1 ≤ q)
    (hg : ∀ K : Set (Vec d), Bornology.IsBounded K → ∀ m, MemLp (fun x => g x m) q (volume.restrict K))
    (j : Fin d) :
    LocallyIntegrable (fun x => matVecMul R.transpose (g (matVecMul R x)) j) volume := by
  refine locallyIntegrable_of_memLp_bounded hq fun K hK => ?_
  have hsum : (fun x => matVecMul R.transpose (g (matVecMul R x)) j) =
      fun x => ∑ m, R.transpose j m * g (matVecMul R x) m := rfl
  rw [hsum]
  refine memLp_finsetSum (Finset.univ) fun m _ => ?_
  exact (memLp_comp_perm_bounded hR (f := fun x => g x m) (fun K hK => hg K hK m) K hK).const_mul _

end IsotropicDrift.Construction

end
