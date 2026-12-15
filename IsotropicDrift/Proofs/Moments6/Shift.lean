/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.Incoming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # `4U ⊆ 3 Q_top` for the proper descendants (Section 14, Step 5)

"Children of `U` have centers within sup-distance `1.25R_U` of `x_U` and side at most
`10^{-4}R_U`; summing these shifts down the levels, every proper descendant `U` of `Q_top` has
`4U ⊆ 3Q_top`."

* `center_child_le`: a cell in `2.5V` has its center within `1.25 R_V` of the center of `V`;
* `exists_center_bound`: for `U ∈ 𝒬_i`, `i < I`:
  `|x_U - x_top|_∞ ≤ 1.25 R_top + 1.25 ∑_{i < j < I} r_j` (`R_U = r_i`);
* `scaled_four_subset_three_top`: `4U ⊆ 3 Q_top`, hence `4U ⊆ 4 Q_top` (`scaled_four_subset_top`).
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

namespace Frame

variable (F : Frame d)

/-- The center of a cube, `x_U = r_{i-1} c`. -/
@[expose] def cx (U : LCube d) (k : Fin d) : ℝ := F.u U.lev * U.c k

/-- The side `R_U = n r_{i-1}`. -/
@[expose] def side (U : LCube d) : ℝ := U.n * F.u U.lev

theorem cx_cellCube (h : ℕ) (j : Fin d → ℤ) (k : Fin d) :
    F.cx (F.cellCube h j) k = F.r h * j k := by
  unfold cx cellCube
  by_cases h0 : h = 0
  · subst h0
    simp [u]
  · obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    simp only [h0, ite_false, u, Nat.add_sub_cancel]
    push_cast
    rw [F.r_succ h']
    ring

theorem side_cellCube (h : ℕ) (j : Fin d → ℤ) : F.side (F.cellCube h j) = F.r h := by
  unfold side cellCube
  by_cases h0 : h = 0
  · subst h0
    simp [u]
  · obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    simp only [h0, ite_false, u, Nat.add_sub_cancel]
    rw [F.r_succ h']

theorem r_mono_succ (h : ℕ) : F.r h ≤ F.r (h + 1) := by
  rw [F.r_succ h]
  have := F.L_large h
  have hd : (0 : ℝ) ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hr := F.r_pos h
  have h1 : (1 : ℝ) ≤ F.L h := by
    obtain ⟨m, hm⟩ := F.L_odd h
    rw [hm]
    push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith only [this]
  nlinarith only [h1, hr]

theorem r_mono {a b : ℕ} (h : a ≤ b) : F.r a ≤ F.r b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (F.r_mono_succ b)

theorem r_le_r_succ_div (hd : 1 ≤ d) (h : ℕ) : 10 ^ 4 * F.r h ≤ F.r (h + 1) := by
  rw [F.r_succ h]
  have := F.L_large h
  have hs : (1 : ℝ) ≤ Real.sqrt d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt this
  have hr := F.r_pos h
  nlinarith only [this, hs, hr]

/-- `∑_{j ≤ m} r_j ≤ 2 r_m`: the scales grow by a factor `≥ 10^4`. -/
theorem sum_r_le (hd : 1 ≤ d) (m : ℕ) : ∑ j ∈ range (m + 1), F.r j ≤ 2 * F.r m := by
  induction m with
  | zero => simp; linarith only [F.r_pos 0]
  | succ m ih =>
    rw [sum_range_succ]
    have := F.r_le_r_succ_div hd m
    have hr := F.r_pos m
    have hr' := F.r_pos (m + 1)
    linarith only [ih, this, hr, hr']

end Frame

namespace Env

variable {E : Env d} {C : Choice d} {R : Root d}

theorem side_of_mem_Q (hR : RootOK E R) {i : ℕ} (hi : i < R.I) {U : LCube d}
    (hU : U ∈ E.Q C R i) : E.fr.side U = E.fr.r i := by
  obtain ⟨hlev, hn⟩ := cube_lev_n hR hi.le hU
  have hn' := hn hi
  unfold Frame.side
  rw [hlev, hn']
  by_cases h0 : i = 0
  · subst h0; simp [Frame.u]
  · obtain ⟨h', rfl⟩ : ∃ h', i = h' + 1 := ⟨i - 1, by omega⟩
    simp only [h0, ite_false, Frame.u, Nat.add_sub_cancel]
    rw [E.fr.r_succ h']

/-- A cell in `2.5V` has its center within `1.25 R_V` of the center of `V`. -/
theorem center_child_le {V : LCube d} {i : ℕ} (hlev : V.lev = i + 1) {j : Fin d → ℤ}
    (hj : CellIn (5 / 2) V j) (k : Fin d) :
    |E.fr.cx (E.fr.cellCube i j) k - E.fr.cx V k| ≤ 5 / 4 * E.fr.side V := by
  rw [E.fr.cx_cellCube]
  have hu : E.fr.u V.lev = E.fr.r i := by rw [hlev, Frame.u_succ]
  have hcx : E.fr.cx V k = E.fr.r i * V.c k := by unfold Frame.cx; rw [hu]
  have hside : E.fr.side V = V.n * E.fr.r i := by unfold Frame.side; rw [hu]
  rw [hcx, hside]
  have hr := E.fr.r_pos i
  have h1 := hj k
  have h2 : |(j k : ℝ) - V.c k| ≤ 5 / 4 * V.n := by linarith only [h1]
  have : E.fr.r i * (j k : ℝ) - E.fr.r i * V.c k = E.fr.r i * ((j k : ℝ) - V.c k) := by ring
  rw [this, abs_mul, abs_of_pos hr]
  calc E.fr.r i * |(j k : ℝ) - V.c k| ≤ E.fr.r i * (5 / 4 * V.n) :=
        mul_le_mul_of_nonneg_left h2 hr.le
    _ = 5 / 4 * (V.n * E.fr.r i) := by ring

/-- The centers of the cubes of `𝒬_i` (`i < I`) lie within `1.25 (R_top + ∑_{i<j<I} r_j)` of the
center of `Q_top`. -/
theorem exists_center_bound (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (hi : i < R.I)
    {U : LCube d} (hU : U ∈ E.Q C R i) (k : Fin d) :
    |E.fr.cx U k - E.fr.cx R.top k| ≤
      5 / 4 * E.fr.side R.top + 5 / 4 * ∑ j ∈ Finset.Ico (i + 1) R.I, E.fr.r j := by
  suffices h : ∀ n i : ℕ, R.I - i = n + 1 → ∀ U : LCube d, U ∈ E.Q C R i →
      |E.fr.cx U k - E.fr.cx R.top k| ≤
        5 / 4 * E.fr.side R.top + 5 / 4 * ∑ j ∈ Finset.Ico (i + 1) R.I, E.fr.r j from
    h (R.I - i - 1) i (by omega) U hU
  intro n
  induction n with
  | zero =>
    intro i hn U hU
    have hlt : i < R.I := by omega
    rw [mem_Q_pred hlt] at hU
    obtain ⟨V, hV, x, hx⟩ := hU
    rw [mem_recv] at hx
    obtain ⟨a, m, hm, hc, -⟩ := hx
    have hVtop : V = R.top := by
      have : i + 1 = R.I := by omega
      rw [this, Q_top, Finset.mem_singleton] at hV
      exact hV
    have hlev := (cube_lev_n hR (by omega : i + 1 ≤ R.I) hV).1
    have hcell := (legs_cellIn hR hA hlt hV a m hm).1
    rw [hc, hlev, Nat.add_sub_cancel]
    have := center_child_le (E := E) hlev hcell k
    subst hVtop
    have hI : Finset.Ico (i + 1) R.I = ∅ := by
      rw [Finset.Ico_eq_empty_iff]; omega
    rw [hI, Finset.sum_empty]
    linarith only [this]
  | succ n ih =>
    intro i hn U hU
    have hlt : i < R.I := by omega
    rw [mem_Q_pred hlt] at hU
    obtain ⟨V, hV, x, hx⟩ := hU
    rw [mem_recv] at hx
    obtain ⟨a, m, hm, hc, -⟩ := hx
    have hlev := (cube_lev_n hR (by omega : i + 1 ≤ R.I) hV).1
    have hcell := (legs_cellIn hR hA hlt hV a m hm).1
    rw [hc, hlev, Nat.add_sub_cancel]
    have h1 := center_child_le (E := E) hlev hcell k
    have h2 := ih (i + 1) (by omega) V hV
    have h3 := side_of_mem_Q hR (by omega : i + 1 < R.I) hV
    rw [h3] at h1
    have hsum : ∑ j ∈ Finset.Ico (i + 1) R.I, E.fr.r j =
        E.fr.r (i + 1) + ∑ j ∈ Finset.Ico (i + 1 + 1) R.I, E.fr.r j :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    rw [hsum]
    have := abs_sub_le (E.fr.cx (E.fr.cellCube i ((E.legs V (E.inc C R (i + 1) V) a).cell m)) k)
      (E.fr.cx V k) (E.fr.cx R.top k)
    linarith only [this, h1, h2]

theorem scaled_four_subset_three_top (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ}
    (hi : i < R.I) {U : LCube d} (hU : U ∈ E.Q C R i) :
    E.fr.scaled 4 U ⊆ E.fr.scaled 3 R.top := by
  have hd := hR.one_le_d
  have hbound := exists_center_bound hR hA hi hU
  have hside := side_of_mem_Q hR hi hU
  have hrI : E.fr.r (R.I - 1) ≤ E.fr.side R.top / 10 ^ 4 := by
    have hlev : R.top.lev = R.I := hR.lev
    have hu : E.fr.u R.top.lev = E.fr.r (R.I - 1) := by rw [hlev]; rfl
    have hs : (1 : ℝ) ≤ Real.sqrt d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt this
    have := hR.n_ge
    have hr := E.fr.r_pos (R.I - 1)
    unfold Frame.side
    rw [hu, le_div_iff₀ (by norm_num)]
    nlinarith only [this, hs, hr]
  have hsum : ∑ j ∈ Finset.Ico (i + 1) R.I, E.fr.r j ≤ 2 * E.fr.r (R.I - 1) := by
    have h1 : ∑ j ∈ Finset.Ico (i + 1) R.I, E.fr.r j ≤ ∑ j ∈ range R.I, E.fr.r j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => (E.fr.r_pos j).le
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact Finset.mem_range.mpr hj.2
    have h2 := E.fr.sum_r_le hd (R.I - 1)
    rw [Nat.sub_add_cancel hR.I_pos] at h2
    exact h1.trans h2
  have hri : E.fr.r i ≤ E.fr.r (R.I - 1) := E.fr.r_mono (by omega)
  intro x hx k
  have hxk := hx k
  have hcx : E.fr.cx U k = E.fr.u U.lev * U.c k := rfl
  have hs : E.fr.side U = U.n * E.fr.u U.lev := rfl
  have hb := hbound k
  have hxd : |x k - E.fr.cx U k| ≤ 4 * E.fr.side U / 2 := by
    rw [hs, hcx]; exact hxk
  have := abs_sub_le (x k) (E.fr.cx U k) (E.fr.cx R.top k)
  have hside' : (R.top.n : ℝ) * E.fr.u R.top.lev = E.fr.side R.top := rfl
  show |x k - E.fr.u R.top.lev * R.top.c k| ≤ 3 * (R.top.n * E.fr.u R.top.lev) / 2
  rw [hside']
  have hcx' : E.fr.cx R.top k = E.fr.u R.top.lev * R.top.c k := rfl
  rw [← hcx']
  have hpos : 0 < E.fr.side R.top := by
    have := hrI
    have hr := E.fr.r_pos (R.I - 1)
    linarith only [this, hr]
  rw [hside] at hxd
  have hrI' : E.fr.r (R.I - 1) ≤ E.fr.side R.top / 10000 := by norm_num at hrI ⊢; exact hrI
  linarith only [this, hxd, hb, hsum, hri, hrI', hpos]

theorem scaled_four_subset_top (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ}
    (hi : i ≤ R.I) {U : LCube d} (hU : U ∈ E.Q C R i) :
    E.fr.scaled 4 U ⊆ E.fr.scaled 4 R.top := by
  rcases lt_or_eq_of_le hi with hlt | heq
  · exact (scaled_four_subset_three_top hR hA hlt hU).trans fun x hx =>
      E.fr.mem_scaled_mono (by norm_num) hx
  · subst heq
    rw [Q_top, Finset.mem_singleton] at hU
    rw [hU]

end Env

end IsotropicDrift.Proofs.Moments6

end
