/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.CoarseGrainedMore.Linearity
import IsotropicDrift.Foundations.CoarseGrainedMeas.Minimizer
import IsotropicDrift.Foundations.Deficit.FirstVariation

/-! # Linearity of the minimizing doubled field on bounded open sets -/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Foundations

variable {d : ℕ} {U : Set (PDE.Vec d)} {c : PDE.Vec d → PDE.Mat d} {μ M : ℝ}

/-- Section 6. The minimizing doubled field is linear in the load
on any nonempty bounded open domain. -/
theorem minimizer_linear_ae_of_bounded_open (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hne : U.Nonempty) (h : EllipticOn U c μ M)
    {A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} (hA : IsCoarseGrained U c A)
    (p₁ q₁ p₂ q₂ : PDE.Vec d) (t : ℝ) (φ₁ φ₂ φ : PDE.H10Function U)
    {g₁ g₂ g : PDE.Vec d → PDE.Vec d} (hg₁ : IsSolenoidalZero U g₁)
    (hg₂ : IsSolenoidalZero U g₂) (hg : IsSolenoidalZero U g)
    (he₁ : (1 / 2 : ℝ) * (Sum.elim p₁ q₁ ⬝ᵥ (A *ᵥ Sum.elim p₁ q₁)) =
      ⨍ x in U, (1 / 2 : ℝ) * (Sum.elim (p₁ + φ₁.toH1Function.grad x) (q₁ + g₁ x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₁ + φ₁.toH1Function.grad x) (q₁ + g₁ x))))
    (he₂ : (1 / 2 : ℝ) * (Sum.elim p₂ q₂ ⬝ᵥ (A *ᵥ Sum.elim p₂ q₂)) =
      ⨍ x in U, (1 / 2 : ℝ) * (Sum.elim (p₂ + φ₂.toH1Function.grad x) (q₂ + g₂ x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₂ + φ₂.toH1Function.grad x) (q₂ + g₂ x))))
    (he : (1 / 2 : ℝ) * (Sum.elim (p₁ + t • p₂) (q₁ + t • q₂) ⬝ᵥ
        (A *ᵥ Sum.elim (p₁ + t • p₂) (q₁ + t • q₂))) =
      ⨍ x in U, (1 / 2 : ℝ) * (Sum.elim (p₁ + t • p₂ + φ.toH1Function.grad x) (q₁ + t • q₂ + g x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₁ + t • p₂ + φ.toH1Function.grad x)
          (q₁ + t • q₂ + g x)))) :
    (∀ᵐ x ∂volume.restrict U, φ.toH1Function.grad x = φ₁.toH1Function.grad x +
      t • φ₂.toH1Function.grad x) ∧ ∀ᵐ x ∂volume.restrict U, g x = g₁ x + t • g₂ x := by
  obtain ⟨ψ, hψ⟩ := exists_admissible_combo φ₁ φ₂ t
  let j := fun x => g₁ x + t • g₂ x
  have hj : IsSolenoidalZero U j := hg₁.add_smul hg₂ t
  let P₁ := Sum.elim p₁ q₁
  let P₂ := Sum.elim p₂ q₂
  let X₁ := fun x => Sum.elim (p₁ + φ₁.grad x) (q₁ + g₁ x)
  let X₂ := fun x => Sum.elim (p₂ + φ₂.grad x) (q₂ + g₂ x)
  let I (X Y : PDE.Vec d → Fin d ⊕ Fin d → ℝ) :=
    ∫ x in U, X x ⬝ᵥ (blockMatrix (c x) *ᵥ Y x)
  let V := (volume.real U)⁻¹
  have h₁ : P₁ ⬝ᵥ (A *ᵥ P₁) = V * I X₁ X₁ := by
    rw [setAverage_eq, integral_const_mul, smul_eq_mul] at he₁
    dsimp only [P₁, V, I, X₁]
    linear_combination 2 * he₁
  have h₂ : P₂ ⬝ᵥ (A *ᵥ P₂) = V * I X₂ X₂ := by
    rw [setAverage_eq, integral_const_mul, smul_eq_mul] at he₂
    dsimp only [P₂, V, I, X₂]
    linear_combination 2 * he₂
  have h₁₂ : V * I X₁ X₂ = P₁ ⬝ᵥ (A *ᵥ P₂) := by
    have hf := coarseGrained_firstVariation hUb h hA p₁ q₁ p₂ q₂ φ₁ φ₂ hg₁ hg₂ he₁
    rwa [setAverage_eq, smul_eq_mul] at hf
  have hE := integral_combo_admissible hUb h p₁ q₁ p₂ q₂ φ₁ φ₂ ψ hg₁ hg₂ t hψ
    (g := j) (fun _ => rfl)
  have hminψ : (⨍ x in U, (1 / 2 : ℝ) *
      (Sum.elim (p₁ + t • p₂ + ψ.grad x) (q₁ + t • q₂ + j x) ⬝ᵥ
        (blockMatrix (c x) *ᵥ Sum.elim (p₁ + t • p₂ + ψ.grad x) (q₁ + t • q₂ + j x)))) =
      (1 / 2 : ℝ) * (Sum.elim (p₁ + t • p₂) (q₁ + t • q₂) ⬝ᵥ
        (A *ᵥ Sum.elim (p₁ + t • p₂) (q₁ + t • q₂))) := by
    rw [setAverage_eq, integral_const_mul, smul_eq_mul, hE, elim_load_combo, quad_combo hA.1]
    change V * (1 / 2 * (I X₁ X₁ + 2 * t * I X₁ X₂ + t ^ 2 * I X₂ X₂)) =
      1 / 2 * (P₁ ⬝ᵥ (A *ᵥ P₁) + 2 * t * (P₁ ⬝ᵥ (A *ᵥ P₂)) +
        t ^ 2 * (P₂ ⬝ᵥ (A *ᵥ P₂)))
    rw [h₁, h₂, ← h₁₂]
    ring
  obtain ⟨e₁, e₂⟩ := minimizer_unique_ae_of_bounded_open hU hUb hne h
    (p₁ + t • p₂) (q₁ + t • q₂) φ ψ hg hj
    (fun e hmem => by rw [← he]; exact (hA.2 _ _).2 hmem)
    (fun e hmem => by rw [hminψ]; exact (hA.2 _ _).2 hmem)
  exact ⟨by simpa only [hψ] using e₁, e₂⟩

end IsotropicDrift.Foundations
