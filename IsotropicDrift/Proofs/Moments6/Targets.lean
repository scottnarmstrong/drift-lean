/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.HullCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The number of targets (Section 14)

"The *targets* are all `L_U^d` cells of `U` if `U` is dense, and the cells of `U` that miss `H_U`,
at least `L_U^d/2` of them by (b), if `U` is sparse."

`card_cellsIn_one`: an odd side `n` gives `n^d` cells; `targets_card_ge`: the set of targets has
at least `n^d / 2` elements (for a sparse cube, since the cells meeting `H_U` take at most `3m`
values of each coordinate index and `m ≤ n/(100√d)`).
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

theorem cellsIn_one_eq {U : LCube d} {M : ℕ} (hM : U.n = 2 * M + 1) :
    cellsIn 1 U = Fintype.piFinset fun k => Finset.Icc (U.c k - M) (U.c k + M) := by
  ext j
  rw [mem_cellsIn (by norm_num), Fintype.mem_piFinset]
  have hn : (U.n : ℝ) = 2 * M + 1 := by exact_mod_cast hM
  unfold CellIn
  refine forall_congr' fun k => ?_
  rw [Finset.mem_Icc]
  constructor
  · intro h
    have h1 : |(j k : ℝ) - U.c k| ≤ M := by linarith only [h, hn]
    have := abs_le.mp h1
    constructor
    · have : ((U.c k - M : ℤ) : ℝ) ≤ j k := by push_cast; linarith only [this.1]
      exact_mod_cast this
    · have : (j k : ℝ) ≤ ((U.c k + M : ℤ) : ℝ) := by push_cast; linarith only [this.2]
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have a1 : (U.c k : ℝ) - M ≤ j k := by exact_mod_cast (by omega : U.c k - M ≤ j k)
    have a2 : (j k : ℝ) ≤ U.c k + M := by exact_mod_cast (by omega : j k ≤ U.c k + M)
    have : |(j k : ℝ) - U.c k| ≤ M := by rw [abs_le]; constructor <;> linarith only [a1, a2]
    linarith only [this, hn]

theorem card_cellsIn_one {U : LCube d} (hn : Odd U.n) : (cellsIn 1 U).card = U.n ^ d := by
  obtain ⟨M, hM⟩ := hn
  rw [cellsIn_one_eq (by omega : U.n = 2 * M + 1), Fintype.card_piFinset]
  have : ∀ k : Fin d, (Finset.Icc (U.c k - M) (U.c k + M)).card = U.n := by
    intro k
    rw [Int.card_Icc]
    omega
  simp [this]

namespace Env

variable (E : Env d)

open Classical in
/-- The cells of `U` meeting `H_U` number at most `(3 m)^d`. -/
theorem card_meeting_le (U : LCube d) :
    ((cellsIn 1 U).filter fun j => (momCell (E.fr.u U.lev) j ∩ E.hullSet U).Nonempty).card ≤
      (3 * E.m U) ^ d := by
  classical
  choose J hJ1 hJ2 using fun k => exists_hull_indices E U k
  refine (Finset.card_le_card (t := Fintype.piFinset J) ?_).trans ?_
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact Fintype.mem_piFinset.mpr fun k => hJ1 k j hj.2
  · rw [Fintype.card_piFinset]
    calc ∏ k, (J k).card ≤ ∏ _k : Fin d, 3 * E.m U := by gcongr with k; exact hJ2 k
      _ = _ := by simp

/-- At least `n^d / 2` targets. -/
theorem targets_card_ge (hd : 1 ≤ d) {U : LCube d} (hn : Odd U.n) :
    (U.n : ℝ) ^ d / 2 ≤ (E.targets U).card := by
  classical
  by_cases hD : E.Dense U
  · rw [hD.targets_eq, card_cellsIn_one hn]
    push_cast
    have : (0 : ℝ) ≤ (U.n : ℝ) ^ d := by positivity
    linarith only [this]
  · have hset : E.targets U = (cellsIn 1 U).filter fun j =>
        ¬(momCell (E.fr.u U.lev) j ∩ E.hullSet U).Nonempty := by
      ext j
      rw [mem_targets_of_not_dense E hD, Finset.mem_filter, mem_cellsIn (by norm_num),
        Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    rw [hset]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := cellsIn 1 U) fun j => (momCell (E.fr.u U.lev) j ∩ E.hullSet U).Nonempty
    have h1 := card_meeting_le E U
    rw [card_cellsIn_one hn] at hsum
    have hm : (E.m U : ℝ) ≤ U.n / (100 * Real.sqrt d) := not_lt.mp hD
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hs : (1 : ℝ) ≤ Real.sqrt d := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd'
    have hpos : (0 : ℝ) < 100 * Real.sqrt d := by positivity
    have h3 : (3 * E.m U : ℝ) ≤ U.n := by
      have := (le_div_iff₀ hpos).mp hm
      nlinarith only [this, hs, Nat.cast_nonneg (α := ℝ) (E.m U)]
    have h4 : ((3 * E.m U) ^ d : ℝ) ≤ (U.n : ℝ) ^ d / 2 := by
      have hnp : (0 : ℝ) ≤ U.n := Nat.cast_nonneg _
      have h5 : (3 * (E.m U : ℝ)) ≤ U.n / 2 := by
        have := (le_div_iff₀ hpos).mp hm
        nlinarith only [this, hs, Nat.cast_nonneg (α := ℝ) (E.m U)]
      calc ((3 * E.m U : ℝ)) ^ d ≤ ((U.n : ℝ) / 2) ^ d :=
            pow_le_pow_left₀ (by positivity) h5 d
        _ ≤ (U.n : ℝ) ^ d / 2 := by
            rw [div_pow]
            have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
            have h6 : (2 : ℝ) ≤ 2 ^ d := by
              calc (2 : ℝ) = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
            have h7 : (0 : ℝ) ≤ (U.n : ℝ) ^ d := by positivity
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [h6, h7]
    have h1' : (((cellsIn 1 U).filter fun j => (momCell (E.fr.u U.lev) j ∩ E.hullSet U).Nonempty).card : ℝ)
        ≤ ((3 * E.m U) ^ d : ℕ) := by exact_mod_cast h1
    push_cast at h1'
    have hsum' : (((cellsIn 1 U).filter fun j => (momCell (E.fr.u U.lev) j ∩ E.hullSet U).Nonempty).card : ℝ)
        + (((cellsIn 1 U).filter fun j => ¬(momCell (E.fr.u U.lev) j ∩ E.hullSet U).Nonempty).card : ℝ)
        = (U.n : ℝ) ^ d := by exact_mod_cast hsum
    linarith only [h1', hsum', h4]

theorem targets_nonempty (hd : 1 ≤ d) {U : LCube d} (hn : Odd U.n) : (E.targets U).Nonempty := by
  have h := E.targets_card_ge hd hn
  have hpos : (0 : ℝ) < (U.n : ℝ) ^ d / 2 := by
    have : 0 < U.n := hn.pos
    positivity
  exact Finset.card_pos.mp (by exact_mod_cast hpos.trans_le h)

end Env

end IsotropicDrift.Proofs.Moments6

end
