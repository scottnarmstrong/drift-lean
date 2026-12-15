/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.ContrPremisesA.GluedRep
public import IsotropicDrift.Foundations.ContractionClaim.ChildGrid
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Signed permutations act on the glued stage coefficient

`p.contraction.step`, Step 3(a) (Section 10): a signed permutation maps the child
grid of a centred cube to itself, and moves the glued stage coefficient by the conjugation
`c ↦ Oᵀ c(O ·) O`, as the stage coefficient of each child is covariant.
-/

public section

open MeasureTheory Set Matrix

namespace IsotropicDrift.Construction

open Foundations.ContractionClaim

variable {d : ℕ}

private theorem permChild_mulVec_apply {O : PDE.Mat d} {σ : Equiv.Perm (Fin d)} {s : Fin d → ℝ}
    (hσ : ∀ i j, O i j = if i = σ j then s j else 0) (x : PDE.Vec d) (k : Fin d) :
    (O *ᵥ x) k = s (σ.symm k) * x (σ.symm k) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (σ.symm k)]
  · rw [hσ]
    simp
  · intro j _ hj
    rw [hσ]
    have hne : k ≠ σ j := fun h => hj (σ.symm_apply_eq.mpr h).symm
    simp [hne]
  · simp

/-- A signed permutation maps the centers of the child grid to centers of the child grid. -/
theorem exists_child_of_signedPerm {O : PDE.Mat d}
    (hO : Homogenization.IsSignedPermutationMatrix O) (R : ℝ) (q : ℕ)
    (i : Fin d → Fin (2 * q + 1)) :
    ∃ i' : Fin d → Fin (2 * q + 1), O *ᵥ childCenter 0 R q i = childCenter 0 R q i' := by
  obtain ⟨σ, s, hs, hσ⟩ := hO
  refine ⟨fun k => if s (σ.symm k) = 1 then i (σ.symm k) else
    ⟨2 * q - (i (σ.symm k) : ℕ), by have := (i (σ.symm k)).isLt; omega⟩, ?_⟩
  ext k
  rw [permChild_mulVec_apply hσ, childCenter_apply, childCenter_apply]
  have hlt := (i (σ.symm k)).isLt
  rcases hs (σ.symm k) with h | h
  · simp only [h, Pi.zero_apply]
    split_ifs with hc
    · ring
    · exact absurd trivial hc
  · simp only [h, Pi.zero_apply]
    split_ifs with hc
    · norm_num at hc
    · have : ((2 * q - (i (σ.symm k) : ℕ) : ℕ) : ℝ) = 2 * (q : ℝ) - (i (σ.symm k) : ℕ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      simp only [this]
      ring

private theorem permGlued_mem_iff {O : PDE.Mat d}
    (hO : Homogenization.IsSignedPermutationMatrix O) (x y : PDE.Vec d) (R : ℝ) :
    O *ᵥ x ∈ cube (O *ᵥ y) R ↔ x ∈ cube y R := by
  have h1 := tileCov_image_cube (O := Oᵀ) hO.transpose y R
  have h2 := tileCov_image_cube hO (O *ᵥ y) R
  have hRR : Oᵀ * O = 1 := hO.transpose_mul_self
  rw [Matrix.transpose_transpose] at h1
  constructor
  · intro h
    have : Oᵀ *ᵥ (O *ᵥ x) ∈ cube (Oᵀ *ᵥ (O *ᵥ y)) R := by
      rw [← h2]
      exact ⟨_, h, rfl⟩
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRR,
      Matrix.one_mulVec, Matrix.one_mulVec] at this
  · intro h
    rw [← h1]
    exact ⟨x, h, rfl⟩

/-- A signed permutation moves the glued stage coefficient of the children of a centred cube by
the conjugation. -/
theorem gluedTileCoeff_perm {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hInd : InductionHypothesis p kit P X run n) {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) {O : PDE.Mat d}
    (hO : Homogenization.IsSignedPermutationMatrix O) {R : ℝ} (hR : 0 < R) (q : ℕ) :
    gluedTileCoeff p run n (childCenter 0 R q) R (ω.perm O) =
      fun x => Oᵀ * gluedTileCoeff p run n (childCenter 0 R q) R ω (O *ᵥ x) * O := by
  classical
  have hdisj := (child_grid_tiles (0 : PDE.Vec d) hR q).2.1
  have hRR : Oᵀ * O = 1 := hO.transpose_mul_self
  have hmem (x : PDE.Vec d) (i : Fin d → Fin (2 * q + 1)) (j : Fin d → Fin (2 * q + 1))
      (hij : O *ᵥ childCenter 0 R q i = childCenter 0 R q j) :
      x ∈ cube (childCenter 0 R q i) R ↔ O *ᵥ x ∈ cube (childCenter 0 R q j) R := by
    rw [← hij, permGlued_mem_iff hO]
  funext x
  unfold gluedTileCoeff
  by_cases hx : ∃ i, x ∈ cube (childCenter 0 R q i) R
  · obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := exists_child_of_signedPerm hO R q i
    have hOx : O *ᵥ x ∈ cube (childCenter 0 R q j) R := (hmem x i j hj).mp hi
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hOx]
      have hz : childCenter 0 R q i = Oᵀ *ᵥ childCenter 0 R q j := by
        rw [← hj, Matrix.mulVec_mulVec, hRR, Matrix.one_mulVec]
      rw [hz]
      exact congrFun (tileCoeff_perm hInd hω hO (childCenter 0 R q j) R) x
    · intro k _ hk
      rw [Set.indicator_of_notMem]
      intro hk'
      exact Set.disjoint_left.mp (hdisj hk) hk' hOx
    · exact fun h => (h (Finset.mem_univ _)).elim
    · intro k _ hk
      rw [Set.indicator_of_notMem]
      intro hk'
      exact Set.disjoint_left.mp (hdisj hk) hk' hi
    · exact fun h => (h (Finset.mem_univ _)).elim
  · simp only [not_exists] at hx
    have h0 : ∀ i, (cube (childCenter 0 R q i) R).indicator
        (tileCoeff p run n (childCenter 0 R q i) R (ω.perm O)) x = 0 := fun i =>
      Set.indicator_of_notMem (hx i) _
    have h1 : ∀ j, (cube (childCenter 0 R q j) R).indicator
        (tileCoeff p run n (childCenter 0 R q j) R ω) (O *ᵥ x) = 0 := fun j => by
      refine Set.indicator_of_notMem (fun hj => ?_) _
      obtain ⟨i, hi⟩ := exists_child_of_signedPerm (O := Oᵀ) hO.transpose R q j
      have hOO : O * Oᵀ = 1 := hO.mul_transpose_self
      have hzj : childCenter 0 R q j = O *ᵥ childCenter 0 R q i := by
        rw [← hi, Matrix.mulVec_mulVec, hOO, Matrix.one_mulVec]
      rw [hzj] at hj
      exact hx i ((permGlued_mem_iff hO x _ R).mp hj)
    simp only [h0, h1, Finset.sum_const_zero, Matrix.mul_zero, Matrix.zero_mul]

end IsotropicDrift.Construction

end
