/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.RemovalGeometry

/-! # The processed balls under relabelling and point maps

The processed balls of Section 8 depend only on the geometry: an injective
point map which carries balls to balls, together with a renaming of the finite
index set, preserves them. -/

public section

open PDE Set IsotropicDrift.Foundations.Clearing

namespace IsotropicDrift.Construction

variable {d : ℕ} {ι ι' : Type*}

/-- The propagated supports move with the balls. -/
theorem removalSupport_relabel {T : Vec d → Vec d} (hinj : Function.Injective T)
    (hball : ∀ (p : Vec d) (r : ℝ), T '' euclideanClosedBall p r = euclideanClosedBall (T p) r)
    (e : ι' ≃ ι) (p : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ) (p' : ι' → Vec d) (ρ' : ι' → ℝ)
    (j' : ι' → ℕ) (hp : ∀ i, p' i = T (p (e i))) (hρ : ∀ i, ρ' i = ρ (e i))
    (hj : ∀ i, j' i = j (e i)) (k : ℕ) (S : Set (Vec d)) (n : ℕ) :
    removalSupport p' ρ' j' k (T '' S) n = T '' removalSupport p ρ j k S n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hD (i : ι') : euclideanClosedBall (p' i) (2 * ρ' i) =
        T '' euclideanClosedBall (p (e i)) (2 * ρ (e i)) := by
      rw [hball, hp, hρ]
    rw [removalSupport, removalSupport]
    rw [ih, image_union, image_iUnion]
    refine congrArg _ (Set.ext fun y => ?_)
    simp only [mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨i, ⟨hg, hm⟩, hy⟩
      rw [hD, ← image_inter hinj, image_nonempty] at hm
      exact ⟨e i, ⟨(hj i).symm.trans hg, hm⟩, hD i ▸ hy⟩
    · rintro ⟨i, ⟨hg, hm⟩, hy⟩
      refine ⟨e.symm i, ⟨?_, ?_⟩, ?_⟩
      · rw [hj, e.apply_symm_apply, hg]
      · rw [hD, ← image_inter hinj, image_nonempty, e.apply_symm_apply]
        exact hm
      · rwa [hD, e.apply_symm_apply]

/-- The processed labels are preserved by a relabelling and a point map. -/
theorem mem_removalProcessed_relabel {T : Vec d → Vec d} (hinj : Function.Injective T)
    (hball : ∀ (p : Vec d) (r : ℝ), T '' euclideanClosedBall p r = euclideanClosedBall (T p) r)
    (e : ι' ≃ ι) (p : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ) (p' : ι' → Vec d) (ρ' : ι' → ℝ)
    (j' : ι' → ℕ) (hp : ∀ i, p' i = T (p (e i))) (hρ : ∀ i, ρ' i = ρ (e i))
    (hj : ∀ i, j' i = j (e i)) (k : ℕ) (S : Set (Vec d)) (i : ι') :
    i ∈ removalProcessed p' ρ' j' k (T '' S) ↔ e i ∈ removalProcessed p ρ j k S := by
  have hD : euclideanClosedBall (p' i) (2 * ρ' i) =
      T '' euclideanClosedBall (p (e i)) (2 * ρ (e i)) := by
    rw [hball, hp, hρ]
  change (9 ≤ j' i ∧ j' i < k ∧ (j' i = k - (k - (j' i + 1) + 1) ∧
      (euclideanClosedBall (p' i) (2 * ρ' i) ∩
        removalSupport p' ρ' j' k (T '' S) (k - (j' i + 1))).Nonempty)) ↔
    (9 ≤ j (e i) ∧ j (e i) < k ∧ (j (e i) = k - (k - (j (e i) + 1) + 1) ∧
      (euclideanClosedBall (p (e i)) (2 * ρ (e i)) ∩
        removalSupport p ρ j k S (k - (j (e i) + 1))).Nonempty))
  rw [removalSupport_relabel hinj hball e p ρ j p' ρ' j' hp hρ hj, hD, ← image_inter hinj,
    image_nonempty, hj]

end IsotropicDrift.Construction
