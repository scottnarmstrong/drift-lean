/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
public import IsotropicDrift.Frozen.Defs.EBall
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ball counting (Section 14, `N_ball ≤ C m`)

A set of points of a sup-ball of radius `ϱ` that are pairwise `ε`-separated in the Euclidean norm
has at most `(2ϱ√d/ε + 1)^d` elements. Every finite separated set in a bounded set has bounded
cardinality, so a *maximal* separated subset of a compact set exists, and the Euclidean balls of
radius `ε` about its points cover the set.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Packing bound.** `ε`-separated points (Euclidean) in a sup-ball of radius `ϱ`. -/
theorem packing_card_le (hd : 0 < d) (S : Finset (Vec d)) {c : Vec d} {ϱ ε : ℝ} (hε : 0 < ε)
    (hϱ : 0 ≤ ϱ) (hS : ∀ x ∈ S, ‖x - c‖ ≤ ϱ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ vecEuclideanNorm (x - y)) :
    (S.card : ℝ) ≤ (2 * ϱ * Real.sqrt d / ε + 1) ^ d := by
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  set r : ℝ := ε / (2 * Real.sqrt d) with hr
  have hr0 : 0 < r := by positivity
  have hdisj : (S : Set (Vec d)).PairwiseDisjoint fun x => Metric.ball x r := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun z hzx hzy => ?_
    have h1 : ‖x - y‖ < 2 * r := by
      calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
        _ < r + r := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          exact add_lt_add (by rw [dist_comm]; exact hzx) hzy
        _ = 2 * r := by ring
    have h2 := vecEuclideanNorm_le_sqrt_natCast_mul_norm (x - y)
    have h3 := hsep x hx y hy hxy
    have h4 : Real.sqrt d * ‖x - y‖ < Real.sqrt d * (2 * r) := mul_lt_mul_of_pos_left h1 hsq
    have h5 : Real.sqrt d * (2 * r) = ε := by rw [hr]; field_simp
    linarith only [h2, h3, h4, h5]
  have hmeas : ∀ x ∈ S, MeasurableSet (Metric.ball x r) := fun x _ => measurableSet_ball
  have hsub : (⋃ x ∈ S, Metric.ball x r) ⊆ Metric.ball c (ϱ + r) := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
    rw [Metric.mem_ball, dist_eq_norm] at hzx ⊢
    have := hS x hx
    calc ‖z - c‖ = ‖(z - x) + (x - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - x‖ + ‖x - c‖ := norm_add_le _ _
      _ < r + ϱ := by linarith only [hzx, this]
      _ = ϱ + r := by ring
  have hvol : ∑ x ∈ S, volume (Metric.ball x r) ≤ volume (Metric.ball c (ϱ + r)) := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact measure_mono hsub
  simp only [Real.volume_pi_ball _ hr0, Finset.sum_const, nsmul_eq_mul,
    Real.volume_pi_ball c (by positivity : 0 < ϱ + r), Fintype.card_fin] at hvol
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
  have h2r : 0 < (2 * r) ^ d := by positivity
  have : (S.card : ℝ) ≤ ((2 * (ϱ + r)) ^ d) / (2 * r) ^ d := by
    rw [le_div_iff₀ h2r]; exact hvol
  refine this.trans_eq ?_
  rw [← div_pow]
  congr 1
  rw [hr]; field_simp

/-- **Maximal separated subsets.** A bounded set `P` has a finite subset `S` whose points are
pairwise `ε`-separated (Euclidean) and whose Euclidean `ε`-balls cover `P`. -/
theorem exists_separated_cover (hd : 0 < d) (P : Set (Vec d)) (hP : Bornology.IsBounded P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Vec d), (S : Set (Vec d)) ⊆ P ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ vecEuclideanNorm (x - y)) ∧
      P ⊆ ⋃ x ∈ S, IsotropicDrift.eBall x ε := by
  classical
  obtain ⟨ϱ, hϱ⟩ := hP.exists_norm_le
  have hϱ0 : ∀ x ∈ P, ‖x - 0‖ ≤ max ϱ 0 := fun x hx => by
    rw [sub_zero]; exact (hϱ x hx).trans (le_max_left _ _)
  let F : Set (Finset (Vec d)) := {S | (S : Set (Vec d)) ⊆ P ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ vecEuclideanNorm (x - y)}
  let A : Set ℕ := {n | ∃ S ∈ F, S.card = n}
  have hAne : A.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have hAbd : BddAbove A := by
    refine ⟨⌈(2 * max ϱ 0 * Real.sqrt d / ε + 1) ^ d⌉₊, ?_⟩
    rintro n ⟨S, hS, rfl⟩
    exact Nat.cast_le.mp ((packing_card_le hd S hε (le_max_right _ _)
      (fun x hx => hϱ0 x (hS.1 hx)) hS.2).trans (Nat.le_ceil _))
  obtain ⟨S, hSF, hScard⟩ := Nat.sSup_mem hAne hAbd
  refine ⟨S, hSF.1, hSF.2, fun y hy => ?_⟩
  by_contra hcov
  have hnot : ∀ x ∈ S, ε ≤ vecEuclideanNorm (y - x) := by
    intro x hx
    by_contra hlt
    exact hcov (mem_iUnion₂.mpr ⟨x, hx, not_le.mp hlt⟩)
  have hyS : y ∉ S := fun h => by
    have := hnot y h
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at this
    linarith only [this, hε]
  have hF' : insert y S ∈ F := by
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset hy hSF.1
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with h1 | h1 <;> rcases Finset.mem_insert.mp hb with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · rw [h1]; exact hnot b h2
      · rw [h2, vecEuclideanNorm_sub_comm]; exact hnot a h1
      · exact hSF.2 a h1 b h2 hab
  have hle := le_csSup hAbd ⟨insert y S, hF', rfl⟩
  rw [Finset.card_insert_of_notMem hyS, hScard] at hle
  omega

end IsotropicDrift.Construction

end
