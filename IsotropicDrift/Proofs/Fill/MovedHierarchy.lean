/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.CutoffCovariance

/-!
# Admissibility of moved finite subfamilies

The generation and radius marks stay fixed, and the density test
transports because a signed permutation takes axis-aligned cubes to
axis-aligned cubes of the same side.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {O : Mat d}
variable (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)

private theorem fillAction_coord {σ : Equiv.Perm (Fin d)} {sgn : Fin d → ℝ}
    (hM : ∀ i j, O i j = if i = σ j then sgn j else 0)
    (x : Vec d) (i : Fin d) :
    fillAction hO z x (σ i) = sgn i * x i + latticePoint z (σ i) := by
  rw [fillAction_apply]
  change (∑ j : Fin d, O (σ i) j * x j) + latticePoint z (σ i) = _
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [hM, ite_eq_left rfl]
  · intro j _ hj
    rw [hM, ite_eq_right (fun h => hj (σ.injective h).symm), zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Membership of an axis-aligned open cube is preserved by moving its center. -/
theorem fillAction_mem_cube_iff (x y : Vec d) (R : ℝ) :
    fillAction hO z x ∈ cube (fillAction hO z y) R ↔ x ∈ cube y R := by
  have h := hO
  obtain ⟨σ, s, hSign, hMatrix⟩ := h
  have he (i : Fin d) :
      fillAction hO z x (σ i) ∈ Ioo (fillAction hO z y (σ i) - R / 2)
        (fillAction hO z y (σ i) + R / 2) ↔ x i ∈ Ioo (y i - R / 2) (y i + R / 2) := by
    rw [fillAction_coord hO z hMatrix, fillAction_coord hO z hMatrix]
    rcases hSign i with hs | hs
    · simp only [hs, one_mul, mem_Ioo]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
    · simp only [hs, neg_mul, one_mul, mem_Ioo]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith only [h₂], by linarith only [h₁]⟩
  simp only [cube, mem_pi, mem_univ, true_implies]
  exact ⟨fun h i => (he i).mp (h (σ i)), fun h j => by
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact (he i).mpr (h i)⟩

include hO in
/-- The signed-permutation and lattice action preserves admissibility of
every finite subset of the original hierarchy. -/
theorem fillAction_admissible_finite {K : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters K α} {n : ℕ} {H I : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (hIH : I ⊆ H) (hI : I.Finite) :
    IsAdmissibleHierarchy S n (Label.act O z '' I) := by
  let e := fillAction hO z
  have hc (β : Label d) : (Label.act O z β).center = e β.center :=
    (fillAction_apply hO z β.center).symm
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact hH.1.1 β (hIH hβ)
  · intro B _
    exact (hI.image _).subset fun _ h => h.1
  · rintro _ ⟨β, hβ, rfl⟩ _ ⟨γ, hγ, rfl⟩ hne hgen
    have hh := hH.2.1 β (hIH hβ) γ (hIH hγ) (fun h => hne (congrArg _ h)) hgen
    rw [hc, hc, fillAction_distance]
    exact hh
  · rintro _ ⟨β, hβ, rfl⟩
    exact hH.2.2.1 β (hIH hβ)
  · intro k y
    obtain ⟨w, rfl⟩ := e.surjective y
    have hset : {β ∈ Label.act O z '' I | β.generation = k ∧ β.center ∈ cube (e w) (S.r k)} =
        Label.act O z '' {β ∈ I | β.generation = k ∧ β.center ∈ cube w (S.r k)} := by
      ext β
      constructor
      · rintro ⟨⟨γ, hγ, rfl⟩, hg, hy⟩
        rw [hc] at hy
        exact ⟨γ, ⟨hγ, hg, (fillAction_mem_cube_iff hO z γ.center w (S.r k)).mp hy⟩, rfl⟩
      · rintro ⟨γ, ⟨hγ, hg, hy⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hγ, hg, ?_⟩
        rw [hc]
        exact (fillAction_mem_cube_iff hO z γ.center w (S.r k)).mpr hy
    rw [hset, (fillAction_label_injective hO z).encard_image]
    have hsub : {β ∈ I | β.generation = k ∧ β.center ∈ cube w (S.r k)} ⊆
        {β ∈ H | β.generation = k ∧ β.center ∈ cube w (S.r k)} :=
      fun _ h => ⟨hIH h.1, h.2⟩
    exact (encard_le_encard hsub).trans (hH.2.2.2 k w)

end IsotropicDrift.Construction

end
