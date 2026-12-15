/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.Invariants
import Mathlib.Tactic.Linarith

/-! # The incoming points lie in `2.4U` (Section 14)

"Each `U ∈ 𝒬_i` carries a finite set of *incoming points* in `2.4U`." For the children of a cube
`V` the first point of a leg lies in the cell containing it, a transition point in `u' ∩ 2.4u` (so
in `2.4u'` and `2.4u`), the common point in the target, a terminal point in `2.4u` (the points
required by `Admissible`).

* `inc_mem_scaled`: every incoming point of a cube of `𝒬_i` lies in `2.4U`;
* `legs_cellIn`: the cells of the legs of `V ∈ 𝒬_{i+1}` lie in `2.5V`; `legs_target_mem`.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

namespace Env

variable {E : Env d} {C : Choice d} {R : Root d}

theorem qpt_zero {U : LCube d} {inc : Finset (Vec d)} {a : Fin 2} :
    E.qpt C U inc a 0 = E.pp inc a := by
  unfold qpt
  exact ite_eq_left rfl

theorem tgt_mem {U : LCube d} (hd : 1 ≤ d) (hn : Odd U.n) (inc : Finset (Vec d)) :
    E.tgt U inc ∈ E.targets U :=
  (E.target_spec (E.pp inc) (E.targets_nonempty hd hn)).1

/-- The new points received by the children of `V` lie in `2.4` of the receiving cell. -/
theorem recv_mem_scaled (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (hi : i < R.I)
    {V : LCube d} (hV : V ∈ E.Q C R (i + 1))
    {c : LCube d} {x : Vec d}
    (hx : (c, x) ∈ E.recv C V (E.inc C R (i + 1) V)) : x ∈ E.fr.scaled (12 / 5) c := by
  rw [mem_recv] at hx
  obtain ⟨a, m, hm, hc, hx⟩ := hx
  obtain ⟨hlev, -, -⟩ := cube_n_facts hR (by omega : 1 ≤ i + 1) (by omega) hV
  have hu : E.fr.u V.lev = E.fr.r i := by rw [hlev, Frame.u_succ]
  have hc' : c = E.fr.cellCube i ((E.legs V (E.inc C R (i + 1) V) a).cell m) := by
    rw [hc, hlev, Nat.add_sub_cancel]
  have hlen : 0 < (E.legs V (E.inc C R (i + 1) V) a).len := by omega
  have hus := useful_of_len_pos hlen
  have hne := useful_nonempty hus
  have hmom : ∀ y j, y ∈ momCell (E.fr.u V.lev) j →
      y ∈ E.fr.scaled (12 / 5) (E.fr.cellCube i j) := by
    intro y j hxj
    rw [hu] at hxj
    exact E.fr.mem_scaled_of_mem_momCell hxj (by norm_num)
  have hlast : ∀ k, 1 ≤ k → k ≤ (E.legs V (E.inc C R (i + 1) V) a).len → m + 1 = k →
      x = E.qpt C V (E.inc C R (i + 1) V) a k → x ∈ E.fr.scaled (12 / 5) c := by
    intro k hk1 hk2 hmk hxk
    rcases lt_or_eq_of_le hk2 with hlt | heq
    · have := (hA.mid (i + 1) (by omega) (by omega) V hV a k hk1 hlt)
      rw [← hxk] at this
      have hkm : k - 1 = m := by omega
      rw [hkm] at this
      rw [hc']
      simpa using this.2
    · by_cases hD : E.Dense V
      · have := hA.end_dense (i + 1) (by omega) (by omega) V hV hD a hlen
        rw [heq] at hxk
        rw [← hxk] at this
        have hkm : (E.legs V (E.inc C R (i + 1) V) a).len - 1 = m := by omega
        rw [hkm] at this
        rw [hc']
        exact hmom _ _ this
      · have := hA.end_sparse (i + 1) (by omega) (by omega) V hV hD a hlen
        rw [heq] at hxk
        rw [← hxk] at this
        have hkm : (E.legs V (E.inc C R (i + 1) V) a).len - 1 = m := by omega
        rw [hkm] at this
        rw [hc']
        simpa using this.2
  rcases hx with hx | hx
  · -- the point received at position `m`
    by_cases hm0 : m = 0
    · subst hm0
      rw [qpt_zero] at hx
      have hpmem := E.pp_mem hne a
      have hp : E.pp (E.inc C R (i + 1) V) a ∈ momCell (E.fr.u V.lev) (E.cellOf V (E.pp (E.inc C R (i + 1) V) a)) :=
        mom_mem_cell_index (E.fr.u_pos V.lev) _
      have hcell0 : (E.legs V (E.inc C R (i + 1) V) a).cell 0 = E.cellOf V (E.pp (E.inc C R (i + 1) V) a) := by
        rw [legs_eq hus, leg_cell, walkCell_zero]
      rw [hc', hcell0, hx]
      exact hmom _ _ hp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have := (hA.mid (i + 1) (by omega) (by omega) V hV a m hm1 hm)
      rw [← hx] at this
      rw [hc']
      exact hmom _ _ this.1
  · exact hlast (m + 1) (by omega) (by omega) rfl hx

/-- **The incoming points of a cube of `𝒬_i` lie in `2.4U`.** -/
theorem inc_mem_scaled (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (hi : i ≤ R.I)
    {U : LCube d} (hU : U ∈ E.Q C R i) {x : Vec d} (hx : x ∈ E.inc C R i U) :
    x ∈ E.fr.scaled (12 / 5) U := by
  rcases lt_or_eq_of_le hi with hlt | heq
  · rw [mem_inc_pred hlt] at hx
    obtain ⟨V, hV, hx⟩ := hx
    exact recv_mem_scaled hR hA hlt hV hx
  · subst heq
    rw [Q_top, Finset.mem_singleton] at hU
    subst hU
    rw [inc_top] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hR.xA_mem
    · exact hR.pobs_mem

/-- The cells of the legs of `V ∈ 𝒬_{i+1}` lie in `2.5V`, and the end cell `e` too. -/
theorem legs_cellIn (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (hi : i < R.I)
    {V : LCube d} (hV : V ∈ E.Q C R (i + 1)) (a : Fin 2) (m : ℕ)
    (hm : m < (E.legs V (E.inc C R (i + 1) V) a).len) :
    CellIn (5 / 2) V ((E.legs V (E.inc C R (i + 1) V) a).cell m) ∧
      CellIn (5 / 2) V (E.legEnd V (E.pp (E.inc C R (i + 1) V) a) (E.tgt V (E.inc C R (i + 1) V))) := by
  obtain ⟨-, hodd, h20⟩ := cube_n_facts hR (by omega : 1 ≤ i + 1) (by omega) hV
  have hus := useful_of_len_pos (by omega : 0 < (E.legs V (E.inc C R (i + 1) V) a).len)
  have hne := useful_nonempty hus
  have hp := inc_mem_scaled hR hA (by omega) hV (E.pp_mem hne a)
  have hy : E.tgt V (E.inc C R (i + 1) V) ∈ cellsIn 1 V :=
    E.targets_subset V (tgt_mem hR.one_le_d hodd _)
  rw [legs_eq hus]
  exact ⟨leg_cellIn h20 hp hy m, legEnd_cellIn h20 hp hy⟩

end Env

end IsotropicDrift.Proofs.Moments6

end
