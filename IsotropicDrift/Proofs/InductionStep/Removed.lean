/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.Enlargement
import IsotropicDrift.Proofs.Density.Context
import IsotropicDrift.Proofs.Enlargement.ConstructionTheorems
import IsotropicDrift.Proofs.Enlargement.Phase
import IsotropicDrift.Proofs.GeometryLinks.Links

/-!
# The removed sets `𝒰_n ⊆ 𝒲_4 ⊆ 𝒰_{n+1}` (Section 5, `p.enlargement`)

Off `𝒰_{n+1} ⊇ 𝒲_4 ⊇ 𝒰_n`, where `𝒲_4` is computed from `ℋ_n`; the phases `𝒲_1, …, 𝒲_5` do not
read the labels of generation `n + 1`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem upTo_union_new {n : ℕ} {H₀ new : Set (Label d)} (hnew : ∀ β ∈ new, n < β.generation) :
    upTo (H₀ ∪ new) n = upTo H₀ n := by
  ext β
  constructor
  · rintro ⟨h | h, hg⟩
    · exact ⟨h, hg⟩
    · exact absurd (hnew β h) (by omega)
  · rintro ⟨h, hg⟩
    exact ⟨Or.inl h, hg⟩

private theorem enlargementPhases_four_indep (n : ℕ) (H H' : Set (Label d)) (W : Set (LBall d)) :
    enlargementPhases n H W 4 = enlargementPhases n H' W 4 := by
  simp [enlargementPhases]

/-- `𝒰_n ⊆ 𝒲_4 ⊆ 𝒰_{n+1}` for `ℋ_{n+1} = ℋ_n ∪ (labels of generation above n)`. -/
theorem forConstructionsK_removed_chain (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p _ _ _ _ _ =>
      ∀ (n : ℕ) (H₀ new : Set (Label d)), (∀ β ∈ new, n < β.generation) →
        IsAdmissibleHierarchy p.S (n + 1) (H₀ ∪ new) →
        removedSet p n H₀ ⊆ dilatedSet p n H₀ 4 ∧
          dilatedSet p n H₀ 4 ⊆ removedSet p (n + 1) (H₀ ∪ new) :=
  forConstructionsK_of_hierarchyScales (enlargement_chain hd) _ (by
    intro p hQ n H₀ new hnew hadm
    obtain ⟨-, hchain, h0, h7⟩ := hQ n _ hadm
    have hrem : removedBalls (H₀ ∪ new) n = removedBalls H₀ n := by
      rw [removedBalls_upTo (H₀ ∪ new) n, removedBalls_upTo H₀ n, upTo_union_new hnew]
    have hW4 : wBalls n (H₀ ∪ new) 4 = wBalls n H₀ 4 := by
      simp only [wBalls, hrem]
      exact enlargementPhases_four_indep _ _ _ _
    have hchain' : ∀ (a b : ℕ) (hb : b < 8), a ≤ b → ∀ ha : a < 8,
        wSet n (H₀ ∪ new) ⟨a, ha⟩ ⊆ wSet n (H₀ ∪ new) ⟨b, hb⟩ := by
      intro a b hb hab
      induction b, hab using Nat.le_induction with
      | base => intro ha; exact subset_rfl
      | succ b hab ih =>
        intro ha
        exact (ih (by omega) ha).trans (hchain ⟨b, by omega⟩)
    have hW4' : wSet n (H₀ ∪ new) 4 = dilatedSet p n H₀ 4 := by
      rw [dilatedSet_eq_wSet, wSet, wSet, hW4]
    refine ⟨?_, ?_⟩
    · have h00 : removedSet p n H₀ = wSet n (H₀ ∪ new) 0 := by
        rw [h0, removedSet, hrem]
      rw [h00, ← hW4']
      exact hchain' 0 4 (by omega) (by omega) (by omega)
    · have h77 : wSet n (H₀ ∪ new) 7 = removedSet p (n + 1) (H₀ ∪ new) := by
        rw [h7]; rfl
      rw [← hW4', ← h77]
      exact hchain' 4 7 (by omega) (by omega) (by omega))

end IsotropicDrift.Construction

end
