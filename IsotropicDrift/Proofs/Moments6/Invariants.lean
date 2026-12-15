/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.Admissible
import Mathlib.Tactic.Linarith

/-! # Invariants of the tree (Section 14)

* `scaled_cellCube_one`: the cube `cellCube h j` is the closed cell `momCell r_h j`;
* `cube_facts`: the cubes of `𝒬_i` have level `i` and odd side `≥ 20` (`1 ≤ i ≤ I`);
* `inc_mem_scaled`: "each `U ∈ 𝒬_i` carries a finite set of incoming points in `2.4U`".
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

namespace Frame

variable (F : Frame d)

theorem u_succ (h : ℕ) : F.u (h + 1) = F.r h := by simp [u]

theorem mem_scaled_mono {t t' : ℝ} (h : t ≤ t') {U : LCube d} {x : Vec d}
    (hx : x ∈ F.scaled t U) : x ∈ F.scaled t' U := by
  intro k
  have h1 := hx k
  have hu := F.u_pos U.lev
  have hn : (0 : ℝ) ≤ U.n * F.u U.lev := mul_nonneg (Nat.cast_nonneg _) hu.le
  nlinarith only [h1, h, hn]

theorem scaled_cellCube_one (h : ℕ) (j : Fin d → ℤ) :
    F.scaled 1 (F.cellCube h j) = momCell (F.r h) j := by
  have hr := F.r_pos h
  rw [momCell_eq_pi hr]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, scaled, Set.mem_ofPred_eq,
    cellCube]
  refine forall_congr' fun k => ?_
  by_cases h0 : h = 0
  · subst h0
    simp only [ite_true, u, Nat.zero_sub, abs_le, Nat.cast_one]
    constructor <;> intro hh <;> constructor <;> nlinarith only [hh.1, hh.2]
  · simp only [h0, ite_false, u, abs_le]
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    have hs := F.r_succ h'
    simp only [Nat.add_sub_cancel] at *
    push_cast
    rw [hs]
    constructor <;> intro hh <;> constructor <;> nlinarith only [hh.1, hh.2]

theorem mem_scaled_of_mem_momCell {h : ℕ} {j : Fin d → ℤ} {x : Vec d}
    (hx : x ∈ momCell (F.r h) j) {t : ℝ} (ht : 1 ≤ t) : x ∈ F.scaled t (F.cellCube h j) := by
  rw [← scaled_cellCube_one] at hx
  exact F.mem_scaled_mono ht hx

end Frame

namespace Env

variable {E : Env d} {C : Choice d} {R : Root d}

theorem useful_nonempty {inc : Finset (Vec d)} (h : E.useful inc) : inc.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  apply h
  simp [loPt, hiPt, hne]

theorem loPt_mem {inc : Finset (Vec d)} (h : inc.Nonempty) : E.loPt inc ∈ inc := by
  classical
  unfold loPt
  rw [dite_eq_left h]
  exact (inc.exists_min_image E.f h).choose_spec.1

theorem hiPt_mem {inc : Finset (Vec d)} (h : inc.Nonempty) : E.hiPt inc ∈ inc := by
  classical
  unfold hiPt
  rw [dite_eq_left h]
  exact (inc.exists_max_image E.f h).choose_spec.1

theorem pp_mem {inc : Finset (Vec d)} (h : inc.Nonempty) (a : Fin 2) : E.pp inc a ∈ inc := by
  fin_cases a
  · exact loPt_mem h
  · exact hiPt_mem h

theorem useful_of_len_pos {U : LCube d} {inc : Finset (Vec d)} {a : Fin 2}
    (h : 0 < (E.legs U inc a).len) : E.useful inc := by
  classical
  by_contra hu
  unfold legs at h
  rw [ite_eq_right hu] at h
  exact lt_irrefl _ h

theorem legs_eq {U : LCube d} {inc : Finset (Vec d)} (hu : E.useful inc) (a : Fin 2) :
    E.legs U inc a = E.leg U (E.pp inc a) (E.tgt U inc) := by
  classical
  unfold legs tgt
  rw [ite_eq_left hu]

/-- The cubes of `𝒬_i` have level `i`; those of level `1 ≤ i < I` are cells with side `L_{i-1}`. -/
theorem cube_lev_n (hR : RootOK E R) {i : ℕ} (hi : i ≤ R.I) {U : LCube d}
    (hU : U ∈ E.Q C R i) : U.lev = i ∧ (i < R.I → U.n = if i = 0 then 1 else E.fr.L (i - 1)) := by
  suffices h : ∀ n i : ℕ, R.I - i = n → i ≤ R.I → ∀ U : LCube d, U ∈ E.Q C R i →
      U.lev = i ∧ (i < R.I → U.n = if i = 0 then 1 else E.fr.L (i - 1)) from h _ i rfl hi U hU
  intro n
  induction n with
  | zero =>
    intro i hn hi U hU
    have : i = R.I := by omega
    subst this
    rw [Q_top] at hU
    rw [Finset.mem_singleton.mp hU]
    exact ⟨hR.lev, fun h => absurd h (lt_irrefl _)⟩
  | succ n ih =>
    intro i hn hi U hU
    have hlt : i < R.I := by omega
    rw [mem_Q_pred hlt] at hU
    obtain ⟨V, hV, x, hx⟩ := hU
    rw [mem_recv] at hx
    obtain ⟨j, m, hm, hc, -⟩ := hx
    subst hc
    have hV' := (ih (i + 1) (by omega) (by omega) V hV).1
    rw [hV', Nat.add_sub_cancel]
    simp only [Frame.cellCube]
    by_cases h0 : i = 0
    · subst h0
      simp
    · simp [h0]

theorem cube_n_facts (hR : RootOK E R) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ R.I) {U : LCube d}
    (hU : U ∈ E.Q C R i) : U.lev = i ∧ Odd U.n ∧ 20 ≤ U.n := by
  have hd := hR.one_le_d
  have hs : (1 : ℝ) ≤ Real.sqrt d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt this
  refine ⟨(cube_lev_n hR hi hU).1, ?_⟩
  rcases lt_or_eq_of_le hi with hlt | heq
  · have hn := (cube_lev_n hR hi hU).2 hlt
    rw [ite_eq_right (by omega)] at hn
    rw [hn]
    refine ⟨E.fr.L_odd _, ?_⟩
    have := E.fr.L_large (i - 1)
    have h20 : (20 : ℝ) ≤ E.fr.L (i - 1) := by nlinarith only [this, hs]
    exact_mod_cast h20
  · subst heq
    rw [Q_top, Finset.mem_singleton] at hU
    rw [hU]
    refine ⟨hR.n_odd, ?_⟩
    have := hR.n_ge
    have h20 : (20 : ℝ) ≤ R.top.n := by nlinarith only [this, hs]
    exact_mod_cast h20

end Env

end IsotropicDrift.Proofs.Moments6

end
