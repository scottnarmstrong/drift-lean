/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Hierarchy.QuotientBasic

/-! # Free chords in quotient paths

A route can be shortened to paid links between free chords, with each
collapsed label used at most once (Section 7 of an earlier version).
-/

@[expose] public section

namespace IsotropicDrift.Construction

open PDE Set

variable {d : ℕ} {ι : Type*} {F : ι → LBall d}

/-- A free chord with its
supporting collapsed ball and its entry and exit (Section 7 of an earlier version). -/
structure FreeChord (F : ι → LBall d) where
  label : ι
  entry : Vec d
  exit : Vec d
  entry_mem : entry ∈ closedEBall (F label).center (F label).radius
  exit_mem : exit ∈ closedEBall (F label).center (F label).radius

/-- The cost of the straight
paid links connecting an ordered list of free chords (Section 7 of an earlier version). -/
noncomputable def chordRouteCost (x y : Vec d) : List (FreeChord F) → ℝ
  | [] => vecEuclideanNorm (x - y)
  | c :: cs => vecEuclideanNorm (x - c.entry) + chordRouteCost c.exit y cs

private theorem norm_sub_le (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  rw [← sub_add_sub_cancel x y z]
  exact vecEuclideanNorm_add_le _ _

private theorem chordRouteCost_le_add (x a y : Vec d) (cs : List (FreeChord F)) :
    chordRouteCost x y cs ≤ vecEuclideanNorm (x - a) + chordRouteCost a y cs := by
  cases cs with
  | nil => exact norm_sub_le x a y
  | cons c cs =>
    change vecEuclideanNorm (x - c.entry) + chordRouteCost c.exit y cs ≤
      vecEuclideanNorm (x - a) +
        (vecEuclideanNorm (a - c.entry) + chordRouteCost c.exit y cs)
    rw [← add_assoc]
    exact add_le_add (norm_sub_le x a c.entry) le_rfl

private theorem chordRouteCost_suffix_le (x y : Vec d) (pre cs : List (FreeChord F))
    (c : FreeChord F) :
    chordRouteCost c.exit y cs ≤ chordRouteCost x y (pre ++ c :: cs) := by
  induction pre generalizing x with
  | nil =>
    exact le_add_of_nonneg_left (vecEuclideanNorm_nonneg _)
  | cons a pre ih =>
    exact (ih a.exit).trans (le_add_of_nonneg_left (vecEuclideanNorm_nonneg _))

/-- In a list of free chords,
taking the first entrance and last exit for a repeated label removes
the intervening detour and does not increase the paid length (Section 7 of an earlier version). -/
theorem exists_nodup_free_chords (x y : Vec d) (cs : List (FreeChord F)) :
    ∃ ds : List (FreeChord F), (ds.map FreeChord.label).Nodup ∧
      chordRouteCost x y ds ≤ chordRouteCost x y cs ∧
      (ds.map FreeChord.label) ⊆ (cs.map FreeChord.label) := by
  classical
  induction cs generalizing x with
  | nil => exact ⟨[], List.nodup_nil, le_rfl, List.Subset.refl _⟩
  | cons c cs ih =>
    obtain ⟨ds, hnd, hcost, hsub⟩ := ih c.exit
    by_cases h : c.label ∈ ds.map FreeChord.label
    · obtain ⟨e, he, hel⟩ := List.mem_map.mp h
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem he
      let a : FreeChord F := ⟨c.label, c.entry, e.exit, c.entry_mem, hel ▸ e.exit_mem⟩
      have htail : List.Sublist ((e :: post).map FreeChord.label)
          ((pre ++ e :: post).map FreeChord.label) :=
        (List.sublist_append_right pre (e :: post)).map _
      refine ⟨a :: post, ?_, ?_, ?_⟩
      · have hnodup := htail.nodup hnd
        simpa only [List.map_cons, show a.label = e.label from hel.symm] using hnodup
      · change vecEuclideanNorm (x - c.entry) + chordRouteCost e.exit y post ≤
          vecEuclideanNorm (x - c.entry) + chordRouteCost c.exit y cs
        exact add_le_add le_rfl ((chordRouteCost_suffix_le c.exit y pre post e).trans hcost)
      · intro j hj
        simp only [List.map_cons, List.mem_cons] at hj ⊢
        exact hj.imp_right fun hj => hsub (htail.subset (List.mem_cons_of_mem _ hj))
    · refine ⟨c :: ds, ?_, add_le_add le_rfl hcost, ?_⟩
      · exact List.nodup_cons.mpr ⟨h, hnd⟩
      · intro j hj
        simp only [List.map_cons, List.mem_cons] at hj ⊢
        exact hj.imp_right fun hm => hsub hm

/-- Straighten the paid links and retain a list of distinct free chords. -/
theorem exists_nodup_chordRoute {balls : Set (Vec d × ℝ)} {W : Set (Vec d)}
    (hindex : ∀ B ∈ balls, (closedEBall B.1 B.2 ∩ W).Nonempty → ∃ i : ι,
      (F i).center = B.1 ∧ (F i).radius = B.2)
    {x y : Vec d} {P : List (Vec d)} (hP : IsPolygonPath x y P)
    (hW : ∀ a ∈ P, a ∈ W) :
    ∃ cs : List (FreeChord F), (cs.map FreeChord.label).Nodup ∧
      chordRouteCost x y cs ≤ paidLength balls P := by
  classical
  have h : ∃ cs : List (FreeChord F), chordRouteCost x y cs ≤ paidLength balls P := by
    induction P generalizing x with
    | nil => cases hP.1
    | cons a P ih =>
      have hax : a = x := Option.some.inj hP.1
      subst a
      cases P with
      | nil =>
        have hxy : x = y := Option.some.inj hP.2
        subst y
        refine ⟨[], ?_⟩
        change vecEuclideanNorm (x - x) ≤ 0
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      | cons z Q =>
        have htail : IsPolygonPath z y (z :: Q) :=
          ⟨rfl, by simpa only [List.getLast?_cons_cons] using hP.2⟩
        obtain ⟨cs, hc⟩ := ih htail (fun a ha => hW a (List.mem_cons_of_mem _ ha))
        rw [paidLength_cons_cons]
        split
        · rename_i hfree
          obtain ⟨B, hB, hx, hz⟩ := hfree
          obtain ⟨i, hcen, hrad⟩ := hindex B hB ⟨x, hx, hW x List.mem_cons_self⟩
          let c : FreeChord F := ⟨i, x, z, by rwa [hcen, hrad], by rwa [hcen, hrad]⟩
          refine ⟨c :: cs, ?_⟩
          change vecEuclideanNorm (x - x) + chordRouteCost z y cs ≤ 0 + paidLength balls (z :: Q)
          rwa [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add, zero_add]
        · rw [vecEuclideanNorm_sub_comm z x]
          exact ⟨cs, (chordRouteCost_le_add x z y cs).trans (add_le_add le_rfl hc)⟩
  obtain ⟨cs, hc⟩ := h
  obtain ⟨ds, hnd, hcost, _⟩ := exists_nodup_free_chords x y cs
  exact ⟨ds, hnd, hcost.trans hc⟩

end IsotropicDrift.Construction

end
