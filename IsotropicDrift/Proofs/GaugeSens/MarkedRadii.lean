/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Construction.HierarchyFacts
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Radius bounds for the marked closure

The total radius over earlier generations is controlled by the radius of a
later label, using separation across generations.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d n : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
  {H : Set (Label d)}

theorem expandedRadius_le_stage_of_mem (hH : IsAdmissibleHierarchy S n H)
    {β : Label d} (hβ : β ∈ H) :
    cRad d * β.radius ≤ gammaStar S * S.r n :=
  (label_radius_le_stage_mul S hH hβ).trans
    (mul_le_mul_of_nonneg_left ((stage_radius_strictMono S).monotone (hH.1.1 β hβ).2.2)
      (gammaStar_pos S).le)

private theorem expandedRadii_bddAbove (hH : IsAdmissibleHierarchy S n H) (k : ℕ) :
    BddAbove ((fun β : Label d => cRad d * β.radius) '' {β ∈ H | β.generation = k}) := by
  refine ⟨gammaStar S * S.r n, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  exact expandedRadius_le_stage_of_mem hH hβ.1

theorem expandedRadius_le_markedMaxRadius (hH : IsAdmissibleHierarchy S n H)
    {β : Label d} (hβ : β ∈ H) :
    cRad d * β.radius ≤ markedMaxRadius H β.generation :=
  le_csSup (expandedRadii_bddAbove hH _) ⟨β, ⟨hβ, rfl⟩, rfl⟩

private theorem markedMaxRadius_eq_zero_of_empty {k : ℕ}
    (h : ¬ ∃ β ∈ H, (β : Label d).generation = k) : markedMaxRadius H k = 0 := by
  have he : {β ∈ H | (β : Label d).generation = k} = ∅ := by
    exact Set.eq_empty_iff_forall_notMem.mpr fun β hβ => h ⟨β, hβ.1, hβ.2⟩
  rw [markedMaxRadius, he, image_empty, Real.sSup_empty]

theorem markedMaxRadius_nonneg (hH : IsAdmissibleHierarchy S n H) (k : ℕ) :
    0 ≤ markedMaxRadius H k := by
  by_cases hk : ∃ β ∈ H, (β : Label d).generation = k
  · obtain ⟨β, hβ, rfl⟩ := hk
    exact (mul_pos (cRad_pos d) (hH.1.1 β hβ).1).le.trans
      (expandedRadius_le_markedMaxRadius hH hβ)
  · rw [markedMaxRadius_eq_zero_of_empty hk]

/-- Summing the generation maxima below a label costs at most twice the
cross-generation radius ratio times its radius. -/
theorem sum_markedMaxRadius_le (hH : IsAdmissibleHierarchy S n H)
    {g : ℝ} (hg : 0 ≤ g) (hg₂ : g ≤ 1 / 2)
    (hsep : ∀ a ∈ H, ∀ b ∈ H, (a : Label d).generation < b.generation →
      cRad d * a.radius ≤ g * (cRad d * b.radius))
    (k : ℕ) {β : Label d} (hβ : β ∈ H) (hk : k ≤ β.generation) :
    ∑ j ∈ Finset.Ico 9 k, markedMaxRadius H j ≤ 2 * g * (cRad d * β.radius) := by
  have hnonneg (b : Label d) (hb : b ∈ H) : 0 ≤ 2 * g * (cRad d * b.radius) :=
    mul_nonneg (mul_nonneg (by norm_num) hg) (mul_pos (cRad_pos d) (hH.1.1 b hb).1).le
  induction k generalizing β with
  | zero => simpa using hnonneg β hβ
  | succ k ih =>
    by_cases h9 : 9 ≤ k
    · rw [Finset.sum_Ico_succ_top h9]
      by_cases hgen : ∃ a ∈ H, (a : Label d).generation = k
      · obtain ⟨a, ha, hak⟩ := hgen
        have hamax := expandedRadius_le_markedMaxRadius hH ha
        rw [hak] at hamax
        have hmax : markedMaxRadius H k ≤ g * (cRad d * β.radius) := by
          unfold markedMaxRadius
          refine csSup_le ⟨cRad d * a.radius, ⟨a, ⟨ha, hak⟩, rfl⟩⟩ ?_
          rintro _ ⟨b, hb, rfl⟩
          exact hsep b hb.1 β hβ (hb.2.trans_lt (Nat.lt_of_succ_le hk))
        calc
          _ ≤ 2 * g * markedMaxRadius H k + markedMaxRadius H k :=
            add_le_add ((ih ha hak.ge).trans
              (mul_le_mul_of_nonneg_left hamax (mul_nonneg (by norm_num) hg))) le_rfl
          _ ≤ 2 * markedMaxRadius H k := by
            have hh := mul_le_mul_of_nonneg_right hg₂ (markedMaxRadius_nonneg hH k)
            linarith only [hh]
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hmax (by norm_num)
      · rw [markedMaxRadius_eq_zero_of_empty hgen, add_zero]
        exact ih hβ (Nat.le_of_succ_le hk)
    · rw [Finset.Ico_eq_empty_of_le (show k + 1 ≤ 9 by omega), Finset.sum_empty]
      exact hnonneg β hβ

end IsotropicDrift.Construction

end
