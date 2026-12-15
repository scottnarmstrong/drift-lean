/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Label
public import IsotropicDrift.Frozen.Defs.Cube
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Counting labels in a box

If every cube of side `T` contains at most `M` centers of labels of a generation, then the
`T`-multiples boxes `{c : |c_i - x_i| ≤ a T}` contain at most `(4a + 1)^d M` of them: the box is
covered by the `(4a+1)^d` cubes of side `T` centered at `x + (T/2) k`, `|k_i| ≤ 2a`
(Section 13, (e) and the proof of `(iv)`).
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The encardinality of a finite union is at most the sum. -/
theorem instAsm_encard_biUnion_le {ι α : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).encard ≤ ∑ i ∈ s, (f i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

/-- The grid center of the cube indexed by `κ`. -/
noncomputable def instAsmGridPoint (x : PDE.Vec d) (T : ℝ) (a : ℕ) (κ : Fin d → Fin (4 * a + 1)) :
    PDE.Vec d :=
  fun i => x i + (T / 2) * (((κ i : ℕ) : ℝ) - 2 * a)

private theorem instAsm_exists_grid {x z : PDE.Vec d} {T : ℝ} (hT : 0 < T) (a : ℕ)
    (hz : ∀ i, |z i - x i| ≤ a * T) :
    ∃ κ : Fin d → Fin (4 * a + 1), z ∈ cube (instAsmGridPoint x T a κ) T := by
  have hT2 : 0 < T / 2 := by positivity
  have key (i : Fin d) : ∃ k : Fin (4 * a + 1),
      |z i - (x i + (T / 2) * (((k : ℕ) : ℝ) - 2 * a))| ≤ T / 4 := by
    set t : ℝ := (z i - x i) / (T / 2) with ht
    have hab := abs_le.mp (hz i)
    have ht1 : -(2 * a : ℝ) ≤ t := by
      rw [ht, le_div_iff₀ hT2]
      nlinarith only [hab.1]
    have ht2 : t ≤ 2 * a := by
      rw [ht, div_le_iff₀ hT2]
      nlinarith only [hab.2]
    set m : ℤ := ⌊t + 1 / 2⌋ with hm
    have hm1 : (m : ℝ) ≤ t + 1 / 2 := Int.floor_le _
    have hm2 : t + 1 / 2 < m + 1 := Int.lt_floor_add_one _
    have hmlo : -(2 * (a : ℤ)) ≤ m := by
      refine Int.le_floor.mpr ?_
      push_cast
      linarith only [ht1]
    have hmhi : m ≤ 2 * (a : ℤ) := by
      have : (m : ℝ) < 2 * a + 1 := by linarith only [hm1, ht2]
      have h' : m < 2 * (a : ℤ) + 1 := by exact_mod_cast this
      omega
    refine ⟨⟨(m + 2 * a).toNat, by omega⟩, ?_⟩
    have hk : (((m + 2 * a).toNat : ℕ) : ℝ) = (m : ℝ) + 2 * a := by
      have : (((m + 2 * a).toNat : ℕ) : ℤ) = m + 2 * a := Int.toNat_of_nonneg (by omega)
      have h2 : ((((m + 2 * a).toNat : ℕ) : ℤ) : ℝ) = ((m + 2 * a : ℤ) : ℝ) := by rw [this]
      push_cast at h2
      exact h2
    simp only [hk]
    have e : z i - (x i + (T / 2) * ((m : ℝ) + 2 * a - 2 * a)) = (T / 2) * (t - m) := by
      rw [ht]
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos hT2]
    have hb : |t - m| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hm1], by linarith only [hm2]⟩
    nlinarith only [hb, hT2]
  choose κ hκ using key
  refine ⟨κ, ?_⟩
  intro i _
  have h := abs_le.mp (hκ i)
  refine ⟨?_, ?_⟩
  · change _ - T / 2 < z i
    simp only [instAsmGridPoint]
    linarith only [h.1, hT]
  · change z i < _ + T / 2
    simp only [instAsmGridPoint]
    linarith only [h.2, hT]

/-- At most `(4a+1)^d M` labels of a generation have their centers in the box of half-side `a T`. -/
theorem instAsm_encard_box (H : Set (Label d)) (k M : ℕ) {T : ℝ} (hT : 0 < T)
    (hcnt : ∀ y, {β ∈ H | β.generation = k ∧ β.center ∈ cube y T}.encard ≤ M)
    (x : PDE.Vec d) (a : ℕ) :
    {β ∈ H | β.generation = k ∧ ∀ i, |β.center i - x i| ≤ a * T}.encard ≤
      (((4 * a + 1) ^ d * M : ℕ) : ℕ∞) := by
  classical
  have hsub : {β ∈ H | β.generation = k ∧ ∀ i, |β.center i - x i| ≤ a * T} ⊆
      ⋃ κ ∈ (Finset.univ : Finset (Fin d → Fin (4 * a + 1))),
        {β ∈ H | β.generation = k ∧ β.center ∈ cube (instAsmGridPoint x T a κ) T} := by
    rintro β ⟨hβ, hk, hb⟩
    obtain ⟨κ, hκ⟩ := instAsm_exists_grid hT a hb
    exact mem_iUnion₂.mpr ⟨κ, Finset.mem_univ _, hβ, hk, hκ⟩
  refine (Set.encard_le_encard hsub).trans ((instAsm_encard_biUnion_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (M : ℕ∞) fun κ _ => hcnt _).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by rw [mul_comm])

end IsotropicDrift.Construction

end
