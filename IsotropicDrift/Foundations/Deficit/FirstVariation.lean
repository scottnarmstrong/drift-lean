/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.Potentials
import IsotropicDrift.Foundations.CoarseGrainedMore.Linearity
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# First variation of the doubled energy

For the two identities in Section 10, differentiate the minimizing energy along an arbitrary admissible variation, including
one that changes the load.
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}

private theorem linear_coefficient_eq_zero {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a * (t * t) + b * t + 0) : b = 0 := by
  have hd := discrim_le_zero h
  simp only [discrim, mul_zero, sub_zero, pow_two] at hd
  exact mul_self_eq_zero.mp (le_antisymm hd (mul_self_nonneg b))

/-- The first variation equals the pairing of the change in load with the coarse-grained
matrix applied to the minimizing load. In particular, a zero-load variation is orthogonal. -/
theorem coarseGrained_firstVariation (hUb : Bornology.IsBounded U)
    (h : EllipticOn U c μ M) {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hA : IsCoarseGrained U c A) (p q r s : PDE.Vec d)
    (φ ψ : PDE.H10Function U) {g k : PDE.Vec d → PDE.Vec d}
    (hg : IsSolenoidalZero U g) (hk : IsSolenoidalZero U k)
    (hmin : (1 / 2 : ℝ) * (Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim p q)) =
      ⨍ x in U, (1 / 2 : ℝ) *
        (Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
          (blockMatrix (c x) *ᵥ Sum.elim (p + φ.toH1Function.grad x) (q + g x)))) :
    (⨍ x in U, Sum.elim (p + φ.toH1Function.grad x) (q + g x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (r + ψ.toH1Function.grad x) (s + k x))) =
      Sum.elim p q ⬝ᵥ (A *ᵥ Sum.elim r s) := by
  let P := Sum.elim p q
  let R := Sum.elim r s
  let X := fun x => Sum.elim (p + φ.toH1Function.grad x) (q + g x)
  let Z := fun x => Sum.elim (r + ψ.toH1Function.grad x) (s + k x)
  let J := fun (F G : PDE.Vec d → Fin d ⊕ Fin d → ℝ) =>
    (volume.real U)⁻¹ * ∫ x in U, F x ⬝ᵥ (blockMatrix (c x) *ᵥ G x)
  have hXX : P ⬝ᵥ (A *ᵥ P) = J X X := by
    rw [setAverage_eq, integral_const_mul, smul_eq_mul] at hmin
    change 1 / 2 * (P ⬝ᵥ (A *ᵥ P)) = _ at hmin
    dsimp only [J, X]
    linarith only [hmin]
  have hpoly : ∀ t : ℝ, 0 ≤ (J Z Z - R ⬝ᵥ (A *ᵥ R)) * (t * t) +
      (2 * (J X Z - P ⬝ᵥ (A *ᵥ R))) * t + 0 := by
    intro t
    obtain ⟨η, hη⟩ := exists_admissible_combo φ ψ t
    have htrial := (hA.2 (p + t • r) (q + t • s)).2
      ⟨η, _, hg.add_smul hk t, rfl⟩
    have hE := integral_combo_admissible hUb h p q r s φ ψ η hg hk t hη
      (g := fun x => g x + t • k x) (fun _ => rfl)
    rw [elim_load_combo p q r s, quad_combo hA.1, setAverage_eq, integral_const_mul,
      smul_eq_mul, hE] at htrial
    change 1 / 2 * ((P ⬝ᵥ (A *ᵥ P)) + 2 * t * (P ⬝ᵥ (A *ᵥ R)) +
      t ^ 2 * (R ⬝ᵥ (A *ᵥ R))) ≤
      (volume.real U)⁻¹ * (1 / 2 * ((∫ x in U, X x ⬝ᵥ (blockMatrix (c x) *ᵥ X x)) +
        2 * t * (∫ x in U, X x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x)) +
        t ^ 2 * (∫ x in U, Z x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x)))) at htrial
    have hrw : (volume.real U)⁻¹ * (1 / 2 * ((∫ x in U,
          X x ⬝ᵥ (blockMatrix (c x) *ᵥ X x)) +
        2 * t * (∫ x in U, X x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x)) +
        t ^ 2 * (∫ x in U, Z x ⬝ᵥ (blockMatrix (c x) *ᵥ Z x)))) =
        1 / 2 * (J X X + 2 * t * J X Z + t ^ 2 * J Z Z) := by
      dsimp only [J]
      ring
    rw [hrw, hXX] at htrial
    linarith only [htrial]
  have hderiv := linear_coefficient_eq_zero hpoly
  rw [setAverage_eq, smul_eq_mul]
  change J X Z = P ⬝ᵥ (A *ᵥ R)
  linarith only [hderiv]

end IsotropicDrift.Foundations

end
