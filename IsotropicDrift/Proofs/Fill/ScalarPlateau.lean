/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.ScalarComposition

/-!
# Constancy after scalar updates

A generation creates plateaus on its own inner balls. Later cutoffs
are constant there, which preserves the plateaus under all later
interpolations.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The scalar composition is constant on each plateau whose generation
has been processed. -/
theorem fillScalarThrough_constant
    (I : Finset (Label d)) (ξ : Label d → Vec d → ℝ)
    (mean : Label d → (Vec d → ℝ) → ℝ) (B C : Label d → Set (Vec d))
    (hCB : ∀ β ∈ I, C β ⊆ B β)
    (hdisj : ∀ β ∈ I, ∀ γ ∈ I, β ≠ γ → β.generation = γ.generation → Disjoint (B β) (B γ))
    (h₀ : ∀ β ∈ I, ∀ x ∉ B β, ξ β x = 0)
    (h₁ : ∀ β ∈ I, ∀ x ∈ C β, ξ β x = 1)
    (hlater : ∀ β ∈ I, ∀ γ ∈ I, β.generation < γ.generation →
      ∀ x ∈ C β, ∀ y ∈ C β, ξ γ x = ξ γ y)
    (w : Vec d → ℝ) (j : ℕ) {β : Label d} (hβ : β ∈ I) (hj : β.generation < j) :
    ∀ x ∈ C β, ∀ y ∈ C β, fillScalarThrough I ξ mean j w x = fillScalarThrough I ξ mean j w y := by
  let step := fun (γ : Label d) (z : Vec d → ℝ) => fillScalarStep (ξ γ) (mean γ z) z
  change ∀ x ∈ C β, ∀ y ∈ C β, fillThrough I step j w x = fillThrough I step j w y
  have hstep (γ : Label d) (hγ : γ ∈ I) (z : Vec d → ℝ) (x : Vec d) (hx : x ∉ B γ) :
      step γ z x = z x := fillScalarStep_eq_of_cutoff_eq_zero (h₀ γ hγ x hx)
  induction j with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ j ih =>
    intro x hx y hy
    simp only [fillThrough]
    let u := fillThrough I step j w
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hlt
    · subst j
      rw [fillGeneration_eq_step_on_sample I step B hstep hdisj u β hβ (hCB β hβ hx),
        fillGeneration_eq_step_on_sample I step B hstep hdisj u β hβ (hCB β hβ hy)]
      change fillScalarStep (ξ β) (mean β u) u x = fillScalarStep (ξ β) (mean β u) u y
      rw [fillScalarStep_eq_of_cutoff_eq_one (h₁ β hβ x hx),
        fillScalarStep_eq_of_cutoff_eq_one (h₁ β hβ y hy)]
    · have hu : u x = u y := ih hlt x hx y hy
      change fillGeneration I step j u x = fillGeneration I step j u y
      simp only [fillGeneration, hu]
      congr 1
      apply Finset.sum_congr rfl
      intro γ hγ
      obtain ⟨hγI, hγj⟩ := Finset.mem_filter.mp hγ
      have hcut := hlater β hβ γ hγI (hlt.trans_eq hγj.symm) x hx y hy
      simp only [step, fillScalarStep, hu, hcut]

end IsotropicDrift.Construction

end
