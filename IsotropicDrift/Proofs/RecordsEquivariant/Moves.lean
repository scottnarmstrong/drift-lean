/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivariant.Outputs
public import IsotropicDrift.Proofs.Fill.FillIsometry

/-!
# The two motions of `p.records`(v): lattice translations and signed permutations (Section 13)

The translation `x ↦ x - z` (the state seen in `ω(· + z)`) and the signed permutation `x ↦ Rᵗ x`
(the state seen in `ω^R`) are motions, with the lattice maps of the good events.
-/

@[expose] public section

open MeasureTheory Set
open Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem signed_coord_moves {R : PDE.Mat d} {π : Equiv.Perm (Fin d)} {s : Fin d → ℝ}
    (hR : ∀ i j, R i j = if i = π j then s j else 0) (x : PDE.Vec d) (i : Fin d) :
    (R *ᵥ x) (π i) = s i * x i := by
  classical
  rw [mulVec, dotProduct, Finset.sum_eq_single i]
  · rw [hR, ite_eq_left rfl]
  · intro j _ hji
    rw [hR, ite_eq_right (fun h => hji (π.injective h.symm)), zero_mul]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

private theorem signed_mem_cube {R : PDE.Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    (x y : PDE.Vec d) (r : ℝ) : R *ᵥ y ∈ cube (R *ᵥ x) r ↔ y ∈ cube x r := by
  obtain ⟨π, s, hs, hπ⟩ := hR
  simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo]
  refine (π.surjective.forall (p := fun i =>
    (R *ᵥ x) i - r / 2 < (R *ᵥ y) i ∧ (R *ᵥ y) i < (R *ᵥ x) i + r / 2)).trans ?_
  apply forall_congr'
  intro i
  rw [signed_coord_moves hπ x i, signed_coord_moves hπ y i]
  rcases hs i with h | h
  · rw [h, one_mul, one_mul]
  · rw [h, neg_one_mul, neg_one_mul]
    exact ⟨fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩,
      fun h => ⟨by linarith only [h.2], by linarith only [h.1]⟩⟩

/-- A signed permutation maps a lattice point to a lattice point. -/
theorem signed_lattice_point {R : PDE.Mat d} (hR : Homogenization.IsSignedPermutationMatrix R)
    (z : Fin d → ℤ) : ∃ z' : Fin d → ℤ, latticePoint z' = R *ᵥ latticePoint z := by
  classical
  obtain ⟨π, s, hs, hπ⟩ := hR
  refine ⟨fun i => if s (π.symm i) = 1 then z (π.symm i) else -z (π.symm i), ?_⟩
  ext i
  obtain ⟨j, rfl⟩ := π.surjective i
  rw [signed_coord_moves hπ (latticePoint z) j]
  change ((if s (π.symm (π j)) = 1 then z (π.symm (π j))
    else -z (π.symm (π j)) : ℤ) : ℝ) = s j * (z j : ℝ)
  rw [π.symm_apply_apply]
  rcases hs j with h | h
  · simp only [h, ite_true, one_mul]
  · simp only [h, neg_one_mul]
    norm_num

namespace Motion

/-- The translation `x ↦ x - z`: the state seen in `ω(· + z)` (Section 6). -/
noncomputable def shift (z : Fin d → ℤ) : Motion d where
  e := Homeomorph.addRight (-latticePoint z)
  dist_eq x y := by
    change PDE.vecEuclideanNorm (x + -latticePoint z - (y + -latticePoint z)) = _
    rw [add_sub_add_right_eq_sub]
  cube_image x r := by
    ext y
    obtain ⟨y, rfl⟩ := (Homeomorph.addRight (-latticePoint z)).surjective y
    rw [(Homeomorph.addRight (-latticePoint z)).injective.mem_set_image]
    simp only [cube, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ioo,
      Homeomorph.coe_addRight, Pi.add_apply, Pi.neg_apply]
    exact forall_congr' fun i => ⟨fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩,
      fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩⟩
  measurePreserving := measurePreserving_add_right volume (-latticePoint z)

theorem shift_apply (z : Fin d → ℤ) (x : PDE.Vec d) : (shift z).e x = x + -latticePoint z := rfl

/-- The signed permutation `x ↦ Rᵗ x`: the state seen in `ω^R` (Section 6). -/
noncomputable def perm (R : PDE.Mat d) (hR : Homogenization.IsSignedPermutationMatrix R) :
    Motion d where
  e := Homogenization.signedPermutationHomeomorph R.transpose hR.transpose
  dist_eq x y := by
    have hn := fillAction_norm (O := R.transpose) hR.transpose (x - y)
    change PDE.vecEuclideanNorm (PDE.matVecMul R.transpose x - PDE.matVecMul R.transpose y) = _
    rw [show PDE.matVecMul R.transpose x - PDE.matVecMul R.transpose y =
      PDE.matVecMul R.transpose (x - y) from ((Matrix.toLin' R.transpose).map_sub _ _).symm]
    exact hn
  cube_image x r := by
    ext y
    obtain ⟨y, rfl⟩ := (Homogenization.signedPermutationHomeomorph R.transpose hR.transpose).surjective y
    rw [(Homogenization.signedPermutationHomeomorph R.transpose hR.transpose).injective.mem_set_image]
    exact (signed_mem_cube hR.transpose x y r).symm
  measurePreserving := Homogenization.measurePreserving_matVecMul_signedPermutation hR.transpose

end Motion

theorem latticePoint_injective_moves :
    Function.Injective (latticePoint : (Fin d → ℤ) → PDE.Vec d) := fun _ _ h =>
  funext fun i => Int.cast_injective (α := ℝ) (congrFun h i)

theorem latticeMap_shift (z : Fin d → ℤ) :
    LatticeMap (Motion.shift z) (fun y => y - z) where
  surj y := ⟨y + z, by simp⟩
  point y := by
    funext i
    simp [Motion.shift_apply, latticePoint, sub_eq_add_neg]

/-- The integer vector of `Rᵗ` of a lattice point. -/
noncomputable def permLattice (R : PDE.Mat d) (hR : Homogenization.IsSignedPermutationMatrix R)
    (y : Fin d → ℤ) : Fin d → ℤ :=
  Classical.choose (signed_lattice_point hR.transpose y)

theorem latticeMap_perm (R : PDE.Mat d) (hR : Homogenization.IsSignedPermutationMatrix R) :
    LatticeMap (Motion.perm R hR) (permLattice R hR) where
  surj y' := by
    obtain ⟨w, hw⟩ := signed_lattice_point hR y'
    refine ⟨w, latticePoint_injective_moves ?_⟩
    rw [show latticePoint (permLattice R hR w) = R.transpose *ᵥ latticePoint w from
      Classical.choose_spec (signed_lattice_point hR.transpose w), hw, Matrix.mulVec_mulVec,
      show Rᵀ * R = 1 from hR.transpose_mul_self, Matrix.one_mulVec]
  point y := Classical.choose_spec (signed_lattice_point hR.transpose y)

end IsotropicDrift.Construction

end
