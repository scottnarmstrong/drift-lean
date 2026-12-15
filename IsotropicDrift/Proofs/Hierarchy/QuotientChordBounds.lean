/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Hierarchy.QuotientVisits
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Charging the chords of a separated generation

The whole Euclidean route length, including chords at other generations,
pays for transitions at a selected generation (Section 7 of an earlier version).
-/

@[expose] public section

namespace IsotropicDrift.Construction

open PDE Set
open scoped NNReal

variable {d : ℕ} {ι : Type*} {F : ι → LBall d}

/-- Euclidean length of a free chord. -/
noncomputable def FreeChord.length (c : FreeChord F) : ℝ :=
  vecEuclideanNorm (c.entry - c.exit)

/-- The total Euclidean length
of a route, including the links travelled free (Section 7 of an earlier version). -/
noncomputable def chordRouteLength (x y : Vec d) (cs : List (FreeChord F)) : ℝ :=
  chordRouteCost x y cs + (cs.map FreeChord.length).sum

private theorem norm_sub_le (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  rw [← sub_add_sub_cancel x y z]
  exact vecEuclideanNorm_add_le _ _

private theorem chordRouteLength_cons (x y : Vec d) (c : FreeChord F)
    (cs : List (FreeChord F)) :
    chordRouteLength x y (c :: cs) =
      vecEuclideanNorm (x - c.entry) + c.length + chordRouteLength c.exit y cs := by
  simp only [chordRouteLength, chordRouteCost, List.map_cons, List.sum_cons]
  ring

private theorem chordRouteLength_nonneg (x y : Vec d) (cs : List (FreeChord F)) :
    0 ≤ chordRouteLength x y cs := by
  induction cs generalizing x with
  | nil => simpa [chordRouteLength, chordRouteCost] using vecEuclideanNorm_nonneg (x - y)
  | cons c cs ih =>
    rw [chordRouteLength_cons]
    exact add_nonneg (add_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _)) (ih c.exit)

private theorem chordRouteLength_le_add (x a y : Vec d) (cs : List (FreeChord F)) :
    chordRouteLength x y cs ≤ vecEuclideanNorm (x - a) + chordRouteLength a y cs := by
  cases cs with
  | nil => simpa [chordRouteLength, chordRouteCost] using norm_sub_le x a y
  | cons c cs =>
    rw [chordRouteLength_cons, chordRouteLength_cons]
    linarith only [norm_sub_le x a c.entry]

/-- The total length bounds
the endpoint displacement (Section 7 of an earlier version). -/
theorem norm_sub_le_chordRouteLength (x y : Vec d) (cs : List (FreeChord F)) :
    vecEuclideanNorm (x - y) ≤ chordRouteLength x y cs := by
  induction cs generalizing x with
  | nil => simp [chordRouteLength, chordRouteCost]
  | cons c cs ih =>
    rw [chordRouteLength_cons]
    have h₁ := norm_sub_le x c.entry y
    have h₂ := norm_sub_le c.entry c.exit y
    change _ ≤ c.length + _ at h₂
    linarith only [h₁, h₂, ih c.exit]

/-- Skipping all free
chords from the other generations cannot increase total Euclidean length
(Section 3 of an earlier version). -/
theorem chordRouteLength_filter_le (x y : Vec d) (cs : List (FreeChord F))
    (keep : FreeChord F → Bool) :
    chordRouteLength x y (cs.filter keep) ≤ chordRouteLength x y cs := by
  induction cs generalizing x with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [chordRouteLength_cons, List.filter_cons]
    split
    · rw [chordRouteLength_cons]
      exact add_le_add le_rfl (ih c.exit)
    · have h₁ := chordRouteLength_le_add x c.entry y (cs.filter keep)
      have h₂ := chordRouteLength_le_add c.entry c.exit y (cs.filter keep)
      change _ ≤ c.length + _ at h₂
      linarith only [h₁, h₂, ih c.exit]

/-- A collapsed chord is at most the diameter of its supporting ball. -/
theorem FreeChord.length_le_diameter (c : FreeChord F) :
    c.length ≤ 2 * (F c.label).radius := by
  have hentry : vecEuclideanNorm (c.entry - (F c.label).center) ≤
      (F c.label).radius := c.entry_mem
  have hexit : vecEuclideanNorm (c.exit - (F c.label).center) ≤
      (F c.label).radius := c.exit_mem
  have h := norm_sub_le c.entry (F c.label).center c.exit
  rw [vecEuclideanNorm_sub_comm (F c.label).center c.exit] at h
  change c.length ≤ _ at h
  linarith only [h, hentry, hexit]

private theorem gap_le_link {A : ℝ} {c e : FreeChord F}
    (hsep : (A + 1) * ((F c.label).radius + (F e.label).radius : ℝ) ≤
      vecEuclideanNorm ((F c.label).center - (F e.label).center)) :
    A * ((F c.label).radius + (F e.label).radius : ℝ) ≤
      vecEuclideanNorm (c.exit - e.entry) := by
  have hx : vecEuclideanNorm (c.exit - (F c.label).center) ≤
      (F c.label).radius := c.exit_mem
  have hy : vecEuclideanNorm (e.entry - (F e.label).center) ≤
      (F e.label).radius := e.entry_mem
  have h₁ := norm_sub_le (F c.label).center c.exit (F e.label).center
  rw [vecEuclideanNorm_sub_comm (F c.label).center c.exit] at h₁
  have h₂ := norm_sub_le c.exit e.entry (F e.label).center
  linarith only [hsep, hx, hy, h₁, h₂]

private theorem sum_radius_le_of_separatedFrom
    (y : Vec d) {A b : ℝ} (hA : 0 ≤ A)
    (c : FreeChord F) (cs : List (FreeChord F))
    (hcap : ∀ e ∈ c :: cs, ((F e.label).radius : ℝ) ≤ b)
    (hsep : (c :: cs).Pairwise fun e f =>
      (A + 1) * ((F e.label).radius + (F f.label).radius : ℝ) ≤
        vecEuclideanNorm ((F e.label).center - (F f.label).center)) :
    2 * A * (cs.map fun e => ((F e.label).radius : ℝ)).sum ≤
      chordRouteLength c.exit y cs + A * (b - (F c.label).radius) := by
  induction cs generalizing c with
  | nil =>
    simpa only [List.map_nil, List.sum_nil, mul_zero] using
      add_nonneg (chordRouteLength_nonneg c.exit y [])
        (mul_nonneg hA (sub_nonneg.mpr (hcap c List.mem_cons_self)))
  | cons e cs ih =>
    have hs := List.pairwise_cons.mp hsep
    have hlink := gap_le_link (hs.1 e List.mem_cons_self)
    have htail := ih e (fun a ha => hcap a (List.mem_cons_of_mem _ ha)) hs.2
    rw [List.map_cons, List.sum_cons, chordRouteLength_cons]
    change 2 * A * ((F e.label).radius + _) ≤
      vecEuclideanNorm (c.exit - e.entry) + vecEuclideanNorm (e.entry - e.exit) +
        chordRouteLength e.exit y cs + A * (b - (F c.label).radius)
    linarith only [hlink, htail, vecEuclideanNorm_nonneg (e.entry - e.exit)]

private theorem sum_chord_length_le_sum_diameter (cs : List (FreeChord F)) :
    (cs.map FreeChord.length).sum ≤
      2 * (cs.map fun c => ((F c.label).radius : ℝ)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith only [c.length_le_diameter, ih]

/-- The free chord length
at one generation is at most T / (A₀ - 1) + 2b, with total arclength T,
center separation A₀ times the sum of radii and maximal radius at most b
(Section 3 of an earlier version). -/
theorem sum_chord_length_filter_le (x y : Vec d)
    (cs : List (FreeChord F)) (hnd : (cs.map FreeChord.label).Nodup)
    (keep : ι → Bool) {A₀ b : ℝ} (hA : 1 < A₀) (hb : 0 ≤ b)
    (hcap : ∀ i, keep i = true → ((F i).radius : ℝ) ≤ b)
    (hsep : ∀ ⦃i j⦄, keep i = true → keep j = true → i ≠ j →
      A₀ * ((F i).radius + (F j).radius : ℝ) ≤ vecEuclideanNorm ((F i).center - (F j).center)) :
    ((cs.filter fun c => keep c.label).map FreeChord.length).sum ≤
      chordRouteLength x y cs / (A₀ - 1) + 2 * b := by
  let ds := cs.filter fun c => keep c.label
  let A := A₀ - 1
  have hAp : 0 < A := sub_pos.mpr hA
  have hfilter := chordRouteLength_filter_le x y cs (fun c => keep c.label)
  have hkeep : ∀ e ∈ ds, keep e.label = true := fun _ he => (List.mem_filter.mp he).2
  have hcap' (e : FreeChord F) (he : e ∈ ds) : ((F e.label).radius : ℝ) ≤ b :=
    hcap e.label (hkeep e he)
  have hdistinct : ds.Pairwise fun e f => e.label ≠ f.label :=
    (List.pairwise_map.mp hnd).filter _
  have hs : ds.Pairwise fun e f =>
      (A + 1) * ((F e.label).radius + (F f.label).radius : ℝ) ≤
        vecEuclideanNorm ((F e.label).center - (F f.label).center) := by
    apply List.Pairwise.imp_of_mem _ hdistinct
    intro e f he hf hne
    rw [show A + 1 = A₀ by unfold A; ring]
    exact hsep (hkeep e he) (hkeep f hf) hne
  change (ds.map FreeChord.length).sum ≤ chordRouteLength x y cs / A + 2 * b
  cases hds : ds with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    exact add_nonneg (div_nonneg (chordRouteLength_nonneg x y cs) hAp.le) (by positivity)
  | cons c es =>
    rw [hds] at hcap' hs
    have hcharge := sum_radius_le_of_separatedFrom y hAp.le c es hcap' hs
    change chordRouteLength x y ds ≤ _ at hfilter
    rw [hds, chordRouteLength_cons] at hfilter
    have hmul := mul_le_mul_of_nonneg_left (hcap' c List.mem_cons_self) hAp.le
    have hsum := sum_chord_length_le_sum_diameter (c :: es : List (FreeChord F))
    simp only [List.map_cons, List.sum_cons] at hsum
    have hcost : (chordRouteLength x y cs / A + 2 * b) * A =
        chordRouteLength x y cs + 2 * b * A := by
      rw [add_mul, div_mul_cancel₀ _ hAp.ne']
    have hdesired : ((c :: es).map FreeChord.length).sum * A ≤
        (chordRouteLength x y cs / A + 2 * b) * A := by
      rw [hcost]
      simp only [List.map_cons, List.sum_cons]
      change vecEuclideanNorm (x - c.entry) + vecEuclideanNorm (c.entry - c.exit) +
        chordRouteLength c.exit y es ≤ _ at hfilter
      linarith only [hcharge, hfilter, hmul, mul_le_mul_of_nonneg_right hsum hAp.le,
        vecEuclideanNorm_nonneg (x - c.entry), vecEuclideanNorm_nonneg (c.entry - c.exit)]
    exact le_of_mul_le_mul_right hdesired hAp

end IsotropicDrift.Construction

end
