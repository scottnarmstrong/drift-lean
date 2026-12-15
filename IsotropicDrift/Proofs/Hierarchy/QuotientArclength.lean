/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Hierarchy.QuotientChordBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Arclength coordinates of the paid-link route

The arclength between any two chord entrances bounds their Euclidean
distance, so one arclength bin of width r can be read in a round
window of radius proportional to r (Section 7 of an earlier version).
-/

@[expose] public section

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ} {ι : Type*} {F : ι → LBall d}

/-- The chord entrances
with their arclength coordinates along the polygon (Section 7 of an earlier version). -/
noncomputable def timedChords (x : Vec d) (t : ℝ) :
    List (FreeChord F) → List (FreeChord F × ℝ)
  | [] => []
  | c :: cs =>
    let s := t + vecEuclideanNorm (x - c.entry)
    (c, s) :: timedChords c.exit (s + c.length) cs

/-- The ordered list of
chords is recovered by forgetting their arclength coordinates. -/
theorem map_fst_timedChords (x : Vec d) (t : ℝ) (cs : List (FreeChord F)) :
    (timedChords x t cs).map Prod.fst = cs := by
  induction cs generalizing x t with
  | nil => rfl
  | cons c cs ih => simp only [timedChords, List.map_cons, ih]

private theorem norm_sub_le (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  rw [← sub_add_sub_cancel x y z]
  exact vecEuclideanNorm_add_le _ _

/-- A chord entrance is
reached at a time at least its displacement from the route start, and
at most the total arclength (Section 7 of an earlier version). -/
theorem timedChords_dist_le_and_time_le (x y : Vec d) (t : ℝ) (cs : List (FreeChord F))
    {a : FreeChord F × ℝ} (ha : a ∈ timedChords x t cs) :
    vecEuclideanNorm (x - a.1.entry) ≤ a.2 - t ∧
      a.2 ≤ t + chordRouteLength x y cs := by
  induction cs generalizing x t with
  | nil => cases ha
  | cons c cs ih =>
    let s := t + vecEuclideanNorm (x - c.entry)
    have hL : chordRouteLength x y (c :: cs) =
        vecEuclideanNorm (x - c.entry) + c.length + chordRouteLength c.exit y cs := by
      simp only [chordRouteLength, chordRouteCost, List.map_cons, List.sum_cons]
      ring
    have hnonneg : 0 ≤ chordRouteLength c.exit y cs :=
      (vecEuclideanNorm_nonneg _).trans (norm_sub_le_chordRouteLength c.exit y cs)
    change a ∈ (c, s) :: timedChords c.exit (s + c.length) cs at ha
    rcases List.mem_cons.mp ha with he | he
    · rcases he with rfl
      have h := vecEuclideanNorm_nonneg (c.entry - c.exit)
      change 0 ≤ c.length at h
      unfold s
      rw [hL]
      constructor <;> linarith only [h, hnonneg]
    · have htail := ih c.exit (s + c.length) he
      have h₁ := norm_sub_le x c.entry a.1.entry
      have h₂ := norm_sub_le c.entry c.exit a.1.entry
      change _ ≤ c.length + _ at h₂
      unfold s at htail
      rw [hL]
      constructor
      · linarith only [h₁, h₂, htail.1]
      · linarith only [htail.2]

/-- Along the ordered
timestamp list, chord entrance displacements are bounded by the
time between them (Section 7 of an earlier version). -/
theorem timedChords_pairwise_dist_le (x y : Vec d) (t : ℝ) (cs : List (FreeChord F)) :
    (timedChords x t cs).Pairwise (fun a b =>
      vecEuclideanNorm (a.1.entry - b.1.entry) ≤ b.2 - a.2) := by
  induction cs generalizing x t with
  | nil => exact List.Pairwise.nil
  | cons c cs ih =>
    let s := t + vecEuclideanNorm (x - c.entry)
    change ((c, s) :: timedChords c.exit (s + c.length) cs).Pairwise _
    refine List.pairwise_cons.mpr ⟨?_, ih c.exit (s + c.length)⟩
    intro b hb
    have hh := (timedChords_dist_le_and_time_le c.exit y (s + c.length) cs hb).1
    have htri := norm_sub_le c.entry c.exit b.1.entry
    change _ ≤ c.length + _ at htri
    change vecEuclideanNorm (c.entry - b.1.entry) ≤ b.2 - s
    linarith only [hh, htri]

private theorem List.rel_or_swap_of_pairwise {α : Type*} {l : List α} {Q : α → α → Prop}
    (h : l.Pairwise Q) {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    a = b ∨ Q a b ∨ Q b a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hxa | ha
    · rcases List.mem_cons.mp hb with hxb | hb
      · exact Or.inl (hxa.trans hxb.symm)
      · exact Or.inr (Or.inl (hxa.symm ▸ hx b hb))
    · rcases List.mem_cons.mp hb with hxb | hb
      · exact Or.inr (Or.inr (hxb.symm ▸ hx a ha))
      · exact ih hs ha hb

/-- Any two entrances
in the same arclength bin of width r are less than r apart
(Section 3 of an earlier version). -/
theorem norm_sub_lt_of_same_chord_bin (x y : Vec d) (cs : List (FreeChord F))
    {r : ℝ} (hr : 0 < r) {a b : FreeChord F × ℝ}
    (ha : a ∈ timedChords x 0 cs) (hb : b ∈ timedChords x 0 cs)
    (hbin : ⌊a.2 / r⌋₊ = ⌊b.2 / r⌋₊) :
    vecEuclideanNorm (a.1.entry - b.1.entry) < r := by
  have ha₀ : 0 ≤ a.2 := by
    have h := (timedChords_dist_le_and_time_le x y 0 cs ha).1
    linarith only [h, vecEuclideanNorm_nonneg (x - a.1.entry)]
  have hb₀ : 0 ≤ b.2 := by
    have h := (timedChords_dist_le_and_time_le x y 0 cs hb).1
    linarith only [h, vecEuclideanNorm_nonneg (x - b.1.entry)]
  have ha' := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg ha₀ hr.le))
  have hb' := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hb₀ hr.le))
  have ha'' := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (a.2 / r))
  have hb'' := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (b.2 / r))
  rw [hbin] at ha' ha''
  rcases List.rel_or_swap_of_pairwise (timedChords_pairwise_dist_le x y 0 cs) ha hb with rfl | h | h
  · rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hr
  · linarith only [h, ha', hb'']
  · rw [vecEuclideanNorm_sub_comm]
    linarith only [h, hb', ha'']

end IsotropicDrift.Construction

end
