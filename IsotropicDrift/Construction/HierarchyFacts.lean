/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import Mathlib.Order.Lattice.Nat
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Consequences of admissibility: Lemma `l.hierarchy` (Section 7), definitions
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ## Consequences of admissibility: Lemma `l.hierarchy` (Section 7) -/

/-- The condition `r_{j-1}^{2.1τ} r_{j-9} ≤ 10 C_rad s`, used for `j ≥ 9` (Section 7). -/
def KMaxCondition {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (s : ℝ)
    (j : ℕ) : Prop :=
  ((3 : ℝ) ^ S.mShifted (j + 1)) ^ (2.1 * K.tau α) * S.r (j - 9) ≤ 10 * cRad d * s

/-- `k = k_max(s)`: the largest `j ≥ 9` satisfying the condition, or `8` if there is none
(Section 7). -/
def IsKMax {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (s : ℝ) (k : ℕ) :
    Prop :=
  (9 ≤ k ∧ KMaxCondition S s k ∧ ∀ j, 9 ≤ j → KMaxCondition S s j → j ≤ k) ∨
    (k = 8 ∧ ∀ j, 9 ≤ j → ¬ KMaxCondition S s j)

/-- `v_k`: the fraction of `B_s(y)` covered by `⋃_{k_β = k} B_{6 C_attach r̂_β}(x_β)` (Section 7). -/
noncomputable def coveredFraction (H : Set (Label d)) (y : PDE.Vec d) (s : ℝ) (k : ℕ) : ℝ≥0∞ :=
  volume (eBall y s ∩ ⋃ β ∈ {β ∈ H | β.generation = k},
      eBall β.center (6 * cAttach d * (cRad d * β.radius))) / volume (eBall y s)


private theorem centeredList_isRescaledList (H : Set (Label d)) (A : ℝ) (hA : 1 ≤ A)
    (hH : ∀ β ∈ H, 0 ≤ β.radius) :
    IsRescaledList H A ((fun β : Label d => (⟨β, β.center, A * β.radius⟩ : LBall d)) '' H) := by
  constructor
  · rintro _ ⟨β, _, rfl⟩ _ ⟨β', _, rfl⟩ h
    change β = β' at h
    rw [h]
  · rintro _ ⟨β, hβ, rfl⟩
    have hmul : β.radius ≤ A * β.radius := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (hH β hβ)
    refine ⟨hβ, hmul, le_rfl, ?_⟩
    change PDE.vecEuclideanNorm (β.center - β.center) ≤ A * β.radius
    rw [sub_self, (PDE.vecEuclideanNorm_eq_zero_iff).mpr rfl]
    exact (hH β hβ).trans hmul

/-- The nominal list for the old obstacle has rescaling factor `1` (Section 7). -/
theorem nominalList_isRescaledList {n : ℕ} {H : Set (Label d)} (hH : IsHierarchy n H) :
    IsRescaledList H 1 (nominalList H) := by
  simpa only [nominalList, one_mul] using
    centeredList_isRescaledList H 1 le_rfl (fun β hβ => (hH.1 β hβ).1.le)

/-- The list used to build the holes has rescaling factor `1.2 C_rad` (Section 7). -/
theorem holeList_isRescaledList {n : ℕ} {H : Set (Label d)} (hH : IsHierarchy n H) :
    IsRescaledList H (1.2 * cRad d) (holeList H) := by
  have hpow : 0 ≤ (12 : ℝ) ^ d := pow_nonneg (by norm_num) _
  have hA : 1 ≤ 1.2 * cRad d := by
    unfold cRad
    linarith only [hpow]
  simpa only [holeList, mul_assoc] using
    centeredList_isRescaledList H (1.2 * cRad d) hA (fun β hβ => (hH.1 β hβ).1.le)

end IsotropicDrift.Construction

end
