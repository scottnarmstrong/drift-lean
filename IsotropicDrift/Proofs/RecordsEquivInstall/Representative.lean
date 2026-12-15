/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.FieldPerm
public import IsotropicDrift.Proofs.RecordsEquivariant.FieldShift
public import IsotropicDrift.Construction.Representative
import IsotropicDrift.Proofs.UpdateLinear.Closure

/-!
# Continuous representatives under translations and signed permutations (`p.records`(v), Section 13)

`FieldPair.shift z` and `FieldPair.perm R` of a representative are representatives: the values are
continuous, the translated (resp. permuted) gradients are weak gradients, and they are in `L^{2d}`
of every bounded set.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem FieldPair.IsRepresentative.shift {F : FieldPair d} (hF : F.IsRepresentative)
    (z : Fin d → ℤ) : (F.shift z).IsRepresentative := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  have hc : Continuous fun x : Vec d => x + latticePoint z := continuous_id.add continuous_const
  refine ⟨h1.comp hc, h2.comp hc, hasWeakGradientOn_shiftField h3 z,
    fun i j => hasWeakGradientOn_shiftField (h4 i j) z, fun K hK => ⟨fun i => ?_, fun i j k => ?_⟩⟩
  · exact memLp_shiftField_bounded z (f := fun x => F.drho x i) (fun K hK => (h5 K hK).1 i) K hK
  · exact memLp_shiftField_bounded z (f := fun x => F.dh i j x k)
      (fun K hK => (h5 K hK).2 i j k) K hK

theorem recinst_memLp_permGradient {R : Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    {g : Vec d → Vec d} {q : ℝ≥0∞}
    (hg : ∀ K : Set (Vec d), Bornology.IsBounded K → ∀ m, MemLp (fun x => g x m) q (volume.restrict K))
    (j : Fin d) :
    ∀ K : Set (Vec d), Bornology.IsBounded K →
      MemLp (fun x => matVecMul R.transpose (g (matVecMul R x)) j) q (volume.restrict K) := by
  intro K hK
  have hsum : (fun x => matVecMul R.transpose (g (matVecMul R x)) j) =
      fun x => ∑ m, R.transpose j m * g (matVecMul R x) m := rfl
  rw [hsum]
  refine memLp_finsetSum (Finset.univ) fun m _ => ?_
  exact (memLp_comp_perm_bounded hR (f := fun x => g x m) (fun K hK => hg K hK m) K hK).const_mul _

theorem FieldPair.IsRepresentative.perm (hd : 1 ≤ d) {R : Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R) {F : FieldPair d}
    (hF : F.IsRepresentative) : (F.perm R).IsRepresentative := by
  have hq : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : 1 ≤ 2 * d)
  have hloc (g : Vec d → ℝ) (hg : ∀ K : Set (Vec d), Bornology.IsBounded K →
      MemLp g ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict K)) : LocallyIntegrable g volume :=
    locallyIntegrable_of_memLp_bounded hq hg
  have hcm : Continuous fun x : Vec d => matVecMul R x :=
    Homogenization.continuous_matVecMul_signedPerm R
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  have hcont (k l : Fin d) : Continuous (fun x => F.h x k l) :=
    (continuous_apply l).comp ((continuous_apply k).comp h2)
  have hgrad (i j k l m : Fin d) (t : ℝ) : LocallyIntegrable
      (fun x => ((t • matVecMul R.transpose (F.dh k l (matVecMul R x))) m)) volume := by
    have := (locallyIntegrable_permGradient hR hq (g := F.dh k l)
      (fun K hK m' => (h5 K hK).2 k l m') m).smul t
    exact this
  refine ⟨?_, ?_, ?_, fun i j => ?_, fun K hK => ⟨fun i => ?_, fun i j k => ?_⟩⟩
  · exact h1.comp hcm
  · exact continuous_matrix fun i j => by
      change Continuous fun x => (R.transpose * F.h (matVecMul R x) * R) i j
      have : ∀ x, (R.transpose * F.h (matVecMul R x) * R) i j =
          ∑ k, ∑ l, (R k i * R l j) * F.h (matVecMul R x) k l := fun x => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [this]
      exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
        continuous_const.mul ((hcont k l).comp hcm)
  · exact hasWeakGradientOn_permField hR h3 h1.locallyIntegrable
      fun j => hloc _ fun K hK => (h5 K hK).1 j
  · have hent (M : Mat d) :
        (R.transpose * M * R) i j = ∑ k, ∑ l, (R k i * R l j) * M k l := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hterm (k l : Fin d) : HasWeakGradientOn Set.univ
        (fun x => (R k i * R l j) * F.h (matVecMul R x) k l)
        (fun x => (R k i * R l j) • matVecMul R.transpose (F.dh k l (matVecMul R x))) :=
      HasWeakGradientOn.smul_univ _ (hasWeakGradientOn_permField hR (h4 k l)
        (hcont k l).locallyIntegrable
        fun m => hloc _ fun K hK => (h5 K hK).2 k l m)
    have hinner (k : Fin d) : HasWeakGradientOn Set.univ
        (fun x => ∑ l, (R k i * R l j) * F.h (matVecMul R x) k l)
        (fun x => ∑ l, (R k i * R l j) • matVecMul R.transpose (F.dh k l (matVecMul R x))) :=
      hasWeakGradientOn_finset_sum Finset.univ _ _ (fun l _ => hterm k l)
        (fun l _ => (continuous_const.mul ((hcont k l).comp hcm)).locallyIntegrable)
        (fun l _ m => hgrad i j k l m _)
    have hfull : HasWeakGradientOn Set.univ
        (fun x => ∑ k, ∑ l, (R k i * R l j) * F.h (matVecMul R x) k l)
        (fun x => ∑ k, ∑ l, (R k i * R l j) •
          matVecMul R.transpose (F.dh k l (matVecMul R x))) :=
      hasWeakGradientOn_finset_sum Finset.univ _ _ (fun k _ => hinner k)
        (fun k _ => (continuous_finsetSum _ fun l _ =>
          continuous_const.mul ((hcont k l).comp hcm)).locallyIntegrable)
        (fun k _ m => by
          have := locallyIntegrable_finsetSum (μ := volume) (Finset.univ : Finset (Fin d))
            (f := fun l x => ((R k i * R l j) • matVecMul R.transpose (F.dh k l (matVecMul R x))) m)
            fun l _ => hgrad i j k l m _
          simpa [Finset.sum_apply] using this)
    have : (fun x => (F.perm R).h x i j) =
        fun x => ∑ k, ∑ l, (R k i * R l j) * F.h (matVecMul R x) k l := by
      funext x
      exact hent _
    rw [this]
    exact hfull
  · exact recinst_memLp_permGradient hR (fun K hK m => (h5 K hK).1 m) i K hK
  · have hsum : (fun x => (F.perm R).dh i j x k) = fun x => ∑ k', ∑ l',
        (R k' i * R l' j) * matVecMul R.transpose (F.dh k' l' (matVecMul R x)) k := by
      funext x
      simp only [FieldPair.perm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    refine memLp_finsetSum Finset.univ fun k' _ => memLp_finsetSum Finset.univ fun l' _ => ?_
    exact (recinst_memLp_permGradient hR (fun K hK m => (h5 K hK).2 k' l' m) k K hK).const_mul _

end IsotropicDrift.Construction

end
