/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Radius and face-strip bounds

The paper, Section 11.
-/

public section

open Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}
  {U Q : Set (Vec d)}

/-- Every label of an admissible hierarchy contributes a positive expanded radius. -/
theorem expanded_radius_pos (hH : IsAdmissibleHierarchy p.S N H) {β : Label d} (hβ : β ∈ H) :
    0 < cRad d * β.radius := by
  have hr := (hH.1.1 β hβ).1
  unfold cRad
  positivity

private theorem expanded_radius_bddAbove (hH : IsAdmissibleHierarchy p.S N H) :
    BddAbove {r : ℝ | ∃ β ∈ H, r = cRad d * β.radius} := by
  let R (n : ℕ) := p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n
  have hpos (n : ℕ) : 0 ≤ R n := by
    unfold R ScaleParameters.r
    positivity
  refine ⟨∑ n ∈ Finset.range (N + 1), R n, ?_⟩
  rintro r ⟨β, hβ, rfl⟩
  have hgen := (hH.1.1 β hβ).2.2
  exact (hH.2.2.1 β hβ).2.trans
    (Finset.single_le_sum (fun n _ => hpos n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hgen)))

/-- Every ten-radius ball meeting `U` has expanded radius at most `u_*`
(Section 11). -/
theorem expanded_radius_le_uStar (hH : IsAdmissibleHierarchy p.S N H) {β : Label d}
    (hβ : β ∈ H) (hmeet : (eBall β.center (10 * (cRad d * β.radius)) ∩ U).Nonempty) :
    cRad d * β.radius ≤ uStar H U := by
  unfold uStar
  apply le_csSup
  · apply (expanded_radius_bddAbove hH).mono
    rintro r ⟨γ, hγ, hr, _⟩
    exact ⟨γ, hγ, hr⟩
  · exact ⟨β, hβ, rfl, hmeet⟩

/-- The maximal radius `u_*` is nonnegative, including the empty-family convention. -/
theorem uStar_nonneg (hH : IsAdmissibleHierarchy p.S N H) : 0 ≤ uStar H U := by
  classical
  by_cases h : ∃ β ∈ H, (eBall β.center (10 * (cRad d * β.radius)) ∩ U).Nonempty
  · obtain ⟨β, hβ, hm⟩ := h
    exact (expanded_radius_pos hH hβ).le.trans (expanded_radius_le_uStar hH hβ hm)
  · have hempty :
        {r : ℝ | ∃ β ∈ H, r = cRad d * β.radius ∧
          (eBall β.center (10 * r) ∩ U).Nonempty} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro r ⟨β, hβ, rfl, hm⟩
      exact h ⟨β, hβ, hm⟩
    unfold uStar
    rw [hempty, Real.sSup_empty]

/-- All labels with ten-radius balls meeting a bounded set form a finite subfamily. -/
theorem finite_labels_meeting_ten (hH : IsAdmissibleHierarchy p.S N H)
    (hU : Bornology.IsBounded U) :
    {β ∈ H | (eBall β.center (10 * (cRad d * β.radius)) ∩ U).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := expanded_radius_bddAbove hH
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hU
  refine (hH.1.2 (Metric.closedBall 0 (M + 10 * R)) Metric.isBounded_closedBall).subset ?_
  rintro β ⟨hβ, x, hxB, hxU⟩
  refine ⟨hβ, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hBx : vecEuclideanNorm (x - β.center) < 10 * (cRad d * β.radius) := hxB
  have hb : cRad d * β.radius ≤ R := hR ⟨β, hβ, rfl⟩
  have hd : ‖β.center - x‖ ≤ vecEuclideanNorm (x - β.center) := by
    rw [← vecEuclideanNorm_sub_comm]
    exact norm_le_vecEuclideanNorm _
  calc
    ‖β.center‖ ≤ ‖β.center - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (β.center - x) x
    _ ≤ M + 10 * R := by linarith only [hd, hBx, hb, hM x hxU]

/-- In a retained cube the coefficient differs from the input only within the strip of
width `(R_sep + 4) u_*` (Section 11).
The strip condition uses the supremum-norm distance to the cube faces. -/
theorem faceModified_eq_of_away_from_frontier (hH : IsAdmissibleHierarchy p.S N H)
    {σ : ℝ} {c : Vec d → Mat d} {x : Vec d} (hQU : Q ⊆ U)
    (hx : ∀ b ∈ frontier Q, (p.K.rSep + 4) * uStar H U ≤ dist x b) :
    faceModified p.K H Q σ c x = c x := by
  classical
  unfold faceModified
  apply ite_eq_right
  intro h
  exfalso
  obtain ⟨β, hβ, h⟩ := mem_iUnion₂.mp h
  obtain ⟨hdet, hxQ, hxB⟩ := mem_iUnion.mp h
  obtain ⟨b, hbBall, hbF⟩ := hdet
  have hr := expanded_radius_pos hH hβ
  have hβr := (hH.1.1 β hβ).1
  have hrad : 1 ≤ cRad d := by
    have hnonneg : 0 ≤ (12 : ℝ) ^ d := by positivity
    unfold cRad
    linarith only [hnonneg]
  have hsep : 0 ≤ p.K.rSep := (mul_nonneg (by norm_num) (zero_le_one.trans hrad)).trans p.K.rSep_ge
  have hB : vecEuclideanNorm (x - β.center) < 4 * (cRad d * β.radius) := hxB
  have hball : vecEuclideanNorm (b - β.center) < p.K.rSep * β.radius := hbBall
  have hmeet : (eBall β.center (10 * (cRad d * β.radius)) ∩ U).Nonempty :=
    ⟨x, hB.trans (by linarith only [hr]), hQU hxQ⟩
  have hu := expanded_radius_le_uStar hH hβ hmeet
  have hdist : dist x b < (p.K.rSep + 4) * uStar H U := by
    rw [dist_eq_norm]
    have ht := vecEuclideanNorm_add_le (x - β.center) (β.center - b)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm β.center b] at ht
    have hr' : β.radius ≤ cRad d * β.radius := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hrad hβr.le
    calc
      ‖x - b‖ ≤ vecEuclideanNorm (x - β.center) + vecEuclideanNorm (b - β.center) :=
        (norm_le_vecEuclideanNorm _).trans ht
      _ < 4 * (cRad d * β.radius) + p.K.rSep * β.radius := add_lt_add hB hball
      _ ≤ (p.K.rSep + 4) * (cRad d * β.radius) := by
        rw [add_mul, add_comm (p.K.rSep * _)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hr' hsep) _
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by linarith only [hsep])
  exact (not_lt_of_ge (hx b hbF)) hdist

end IsotropicDrift.Foundations.ConstitutiveCore
