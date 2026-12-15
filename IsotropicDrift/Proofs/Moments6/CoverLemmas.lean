/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.Shift
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Ingredients of the cover (Section 14, `e.mom.cover`)

"Along each leg, successive points are incoming points of a common child, and the chain from
`p_±` ends in `G_U` (at `p_±` if the leg is empty) or at the common point of `y`."

* `uIcc_subset_chain`: a chain of intervals `[L_m, R_m]` containing consecutive values
  `g m, g (m+1)` covers the interval between `g 0` and `g n`;
* `Env.osc`, `Env.oscSet`: the oscillation `osc_{G_U} f` of a sparse cube (`osc_{2.6u} f` of a leaf);
* `leg_chain`: the values of `f` along a leg are covered by the intervals of the children;
* `endPoint`: the end point of a leg lies in `G_U` (sparse) or is the common point (dense).
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

theorem uIcc_subset_chain (g L R' : ℕ → ℝ) :
    ∀ n : ℕ, 1 ≤ n → (∀ m < n, g m ∈ Icc (L m) (R' m) ∧ g (m + 1) ∈ Icc (L m) (R' m)) →
      Set.uIcc (g 0) (g n) ⊆ ⋃ m ∈ Finset.range n, Icc (L m) (R' m) := by
  intro n hn h
  induction n, hn using Nat.le_induction with
  | base =>
    intro z hz
    refine Set.mem_iUnion₂.mpr ⟨0, by simp, ?_⟩
    exact Set.uIcc_subset_Icc (h 0 (by omega)).1 (h 0 (by omega)).2 hz
  | succ n hn ih =>
    intro z hz
    have hz' := Set.uIcc_subset_uIcc_union_uIcc (b := g n) hz
    rcases hz' with hz1 | hz2
    · obtain ⟨m, hm, hzm⟩ := Set.mem_iUnion₂.mp (ih (fun m hm => h m (by omega)) hz1)
      exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hm; omega), hzm⟩
    · refine Set.mem_iUnion₂.mpr ⟨n, by simp, ?_⟩
      exact Set.uIcc_subset_Icc (h n (by omega)).1 (h n (by omega)).2 hz2

theorem isCompact_scaled (F : Frame d) (t : ℝ) (U : LCube d) : IsCompact (F.scaled t U) := by
  have : F.scaled t U = Set.pi Set.univ fun k =>
      Set.Icc (F.u U.lev * U.c k - t * (U.n * F.u U.lev) / 2)
        (F.u U.lev * U.c k + t * (U.n * F.u U.lev) / 2) := by
    ext x
    simp only [Frame.scaled, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, abs_le]
    refine forall_congr' fun k => ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_Icc

namespace Env

variable (E : Env d)

/-- The oscillation of `f` on a set. -/
@[expose] noncomputable def osc (S : Set (Vec d)) : ℝ := sSup (E.f '' S) - sInf (E.f '' S)

/-- The set on which the oscillation of a cube is taken: `G_U` for `U` of level `≥ 1`, and `2.6u`
for a cell `u` of level `0`. -/
@[expose] noncomputable def oscSet (U : LCube d) : Set (Vec d) :=
  haveI := Classical.propDecidable
  if U.lev = 0 then E.fr.scaled (13 / 5) U else E.goodSet U

theorem oscSet_subset (U : LCube d) : E.oscSet U ⊆ E.fr.scaled (13 / 5) U := by
  classical
  unfold oscSet
  split_ifs
  · exact Subset.rfl
  · exact fun x hx => hx.1.1

theorem bddAbove_oscSet (hf : Continuous E.f) (U : LCube d) : BddAbove (E.f '' E.oscSet U) :=
  ((isCompact_scaled E.fr _ U).image hf).bddAbove.mono (Set.image_mono (E.oscSet_subset U))

theorem bddBelow_oscSet (hf : Continuous E.f) (U : LCube d) : BddBelow (E.f '' E.oscSet U) :=
  ((isCompact_scaled E.fr _ U).image hf).bddBelow.mono (Set.image_mono (E.oscSet_subset U))

theorem mem_Icc_osc (hf : Continuous E.f) {U : LCube d} {x : Vec d} (hx : x ∈ E.oscSet U) :
    E.f x ∈ Icc (sInf (E.f '' E.oscSet U)) (sSup (E.f '' E.oscSet U)) :=
  ⟨csInf_le (E.bddBelow_oscSet hf U) ⟨x, hx, rfl⟩, le_csSup (E.bddAbove_oscSet hf U) ⟨x, hx, rfl⟩⟩

theorem osc_nonneg_aux (hf : Continuous E.f) {U : LCube d} (hne : (E.oscSet U).Nonempty) :
    sInf (E.f '' E.oscSet U) ≤ sSup (E.f '' E.oscSet U) := by
  obtain ⟨x, hx⟩ := hne
  exact (E.mem_Icc_osc hf hx).1.trans (E.mem_Icc_osc hf hx).2

theorem inf_le_sup (hf : Continuous E.f) (U : LCube d) :
    sInf (E.f '' E.oscSet U) ≤ sSup (E.f '' E.oscSet U) := by
  by_cases hne : (E.oscSet U).Nonempty
  · exact E.osc_nonneg_aux hf hne
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

end Env

end IsotropicDrift.Proofs.Moments6

end
