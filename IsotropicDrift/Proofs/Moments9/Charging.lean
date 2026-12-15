/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments9.Record
import Mathlib.Tactic.Linarith

/-!
# The starting occurrences of the sparse legs (Section 14)

"To charge the first cells of sparse legs, trace the starting point of such a leg up through the
sparse cubes that passed it down; by the visit count this ends at `x_A`, at `p_obs` or at an extreme
of a dense cube, the *starting occurrence* to which we charge the leg. A passed-down point goes to
the cell of the next level that contains it, so each starting occurrence is charged at most one leg
per level, even when one point is an extreme of two dense cubes."

* `mom9_parent`: the starting point of a nonempty leg of a sparse cube `V` below the top was passed
  down: `V` is the first cell of a leg of a cube of the next level with the same starting point;
* `Mom9Origin`: `s` is a starting occurrence of the point `x` above the level `i`;
* `mom9_exists_origin`: every such leg has one;
* `mom9_charging`: the two properties of the charging map of the record, as read by
  `mom7_nu_log_le`.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Proofs.Moments6 IsotropicDrift.Moments7

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ} {E : Env d} {C : Choice d} {R : Root d}

/-- A nonempty leg: its cube has two different extremes, and in a sparse cube its starting point
lies outside `G_U`. -/
theorem mom9_leg_nonempty {U : LCube d} {inc : Finset (Vec d)} {a : Fin 2}
    (hlen : (E.legs U inc a).len ≠ 0) :
    E.useful inc ∧ (¬E.Dense U → E.pp inc a ∉ E.goodSet U) := by
  have hus := Env.useful_of_len_pos (Nat.pos_of_ne_zero hlen)
  refine ⟨hus, fun hD hp => hlen ?_⟩
  rw [Env.legs_eq hus, Env.leg_sparse_good hD hp]

/-- **The starting point of a sparse leg was passed down** (Section 14). -/
theorem mom9_parent (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (h1 : 1 ≤ i) (hi : i < R.I)
    {V : LCube d} (hD : ¬E.Dense V) {a : Fin 2}
    (hlen : (E.legs V (E.inc C R i V) a).len ≠ 0) :
    ∃ W ∈ E.Q C R (i + 1), ∃ b : Fin 2, (E.legs W (E.inc C R (i + 1) W) b).len ≠ 0 ∧
      E.pp (E.inc C R (i + 1) W) b = E.pp (E.inc C R i V) a ∧
      V = E.fr.cellCube i (momCellIndex (E.fr.r i) (E.pp (E.inc C R i V) a)) := by
  obtain ⟨hus, hgood⟩ := mom9_leg_nonempty hlen
  set p := E.pp (E.inc C R i V) a with hp
  have hpinc : p ∈ E.inc C R i V := Env.pp_mem (Env.useful_nonempty hus) a
  obtain ⟨W, hW, hrecv⟩ := (Env.mem_inc_pred hi).mp hpinc
  rw [E.mem_recv] at hrecv
  obtain ⟨b, m, hm, hc, hx⟩ := hrecv
  have hlev := (Env.cube_lev_n hR (by omega : i + 1 ≤ R.I) hW).1
  rw [hlev, Nat.add_sub_cancel] at hc
  -- a new point would lie in `G_V`
  have hnew : ∀ k, 1 ≤ k → k ≤ (E.legs W (E.inc C R (i + 1) W) b).len → (m + 1 = k ∨ m = k) →
      p ≠ E.qpt C W (E.inc C R (i + 1) W) b k := by
    intro k hk1 hk2 hmk hpk
    have h := hA.good (i + 1) (by omega) (by omega) W hW b k hk1 hk2 m hmk hm
      (by omega : 1 ≤ i + 1 - 1)
    rw [Nat.add_sub_cancel, ← hc, ← hpk] at h
    exact hgood hD (h hD)
  have h0 : m = 0 ∧ p = E.qpt C W (E.inc C R (i + 1) W) b 0 := by
    rcases hx with hx | hx
    · by_cases h0 : m = 0
      · exact ⟨h0, by rw [← h0]; exact hx⟩
      · exact absurd hx (hnew m (Nat.pos_of_ne_zero h0) hm.le (Or.inr rfl))
    · exact absurd hx (hnew (m + 1) (by omega) hm (Or.inl rfl))
  obtain ⟨rfl, hx0⟩ := h0
  rw [Env.qpt_zero] at hx0
  have hlenb : (E.legs W (E.inc C R (i + 1) W) b).len ≠ 0 := by omega
  refine ⟨W, hW, b, hlenb, hx0.symm, ?_⟩
  have husW := (mom9_leg_nonempty hlenb).1
  have hcell : (E.legs W (E.inc C R (i + 1) W) b).cell 0 = momCellIndex (E.fr.r i) p := by
    rw [Env.legs_eq husW, Env.leg_cell, walkCell_zero, ← hx0, Env.cellOf, hlev, Frame.u_succ]
  rw [hc, hcell]

/-- `s` is a starting occurrence of the point `x` above the level `i`: `x_A` or `p_obs`, or an
extreme of a dense cube of a level `i < i' < I`. -/
@[expose] def Mom9Origin (E : Env d) (C : Choice d) (R : Root d) (i : ℕ) (x : Vec d) :
    Fin 2 ⊕ (ℕ × (Fin d → ℤ) × Fin 2) → Prop :=
  Sum.elim (fun o => x = ![R.xA, R.pobs] o) fun s =>
    i < s.1 ∧ s.1 < R.I ∧ s.2.1 ∈ mom9Idxs E C R s.1 ∧ E.Dense (mom9Cube E R s.1 s.2.1) ∧
      E.pp (E.inc C R s.1 (mom9Cube E R s.1 s.2.1)) s.2.2 = x

theorem mom9_origin_mono {i j : ℕ} (h : i ≤ j) {x : Vec d}
    {s : Fin 2 ⊕ (ℕ × (Fin d → ℤ) × Fin 2)} (hs : Mom9Origin E C R j x s) :
    Mom9Origin E C R i x s := by
  rcases s with o | s
  · exact hs
  · exact ⟨lt_of_le_of_lt h hs.1, hs.2⟩

/-- A starting occurrence determines the point. -/
theorem mom9_origin_point {i j : ℕ} {x y : Vec d} {s : Fin 2 ⊕ (ℕ × (Fin d → ℤ) × Fin 2)}
    (hx : Mom9Origin E C R i x s) (hy : Mom9Origin E C R j y s) : x = y := by
  rcases s with o | s
  · exact Eq.trans hx (Eq.symm hy)
  · exact hx.2.2.2.2.symm.trans hy.2.2.2.2

/-- **Every sparse leg below the top has a starting occurrence.** -/
theorem mom9_exists_origin (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i < R.I) {V : LCube d} (hV : V ∈ E.Q C R i) (hD : ¬E.Dense V) {a : Fin 2}
    (hlen : (E.legs V (E.inc C R i V) a).len ≠ 0) :
    ∃ s, Mom9Origin E C R i (E.pp (E.inc C R i V) a) s := by
  suffices h : ∀ n i : ℕ, R.I - i = n + 1 → 1 ≤ i → ∀ V ∈ E.Q C R i, ¬E.Dense V →
      ∀ a : Fin 2, (E.legs V (E.inc C R i V) a).len ≠ 0 →
        ∃ s, Mom9Origin E C R i (E.pp (E.inc C R i V) a) s from
    h (R.I - i - 1) i (by omega) h1 V hV hD a hlen
  intro n
  induction n with
  | zero =>
    intro i hn h1 V hV hD a hlen
    have hiI : i + 1 = R.I := by omega
    obtain ⟨W, hW, b, hlenb, hpp, -⟩ := mom9_parent hR hA h1 (by omega) hD hlen
    have hWtop : W = R.top := by
      rw [hiI, Env.Q_top, Finset.mem_singleton] at hW
      exact hW
    have hmem : E.pp (E.inc C R (i + 1) W) b ∈ E.inc C R (i + 1) W :=
      Env.pp_mem (Env.useful_nonempty (mom9_leg_nonempty hlenb).1) b
    rw [hpp, hiI, Env.inc_top, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact ⟨Sum.inl 0, h⟩
    · exact ⟨Sum.inl 1, h⟩
  | succ n ih =>
    intro i hn h1 V hV hD a hlen
    obtain ⟨W, hW, b, hlenb, hpp, -⟩ := mom9_parent hR hA h1 (by omega) hD hlen
    by_cases hDW : E.Dense W
    · obtain ⟨j, hj, rfl⟩ := mom9_exists_idx hR (by omega : i + 1 ≤ R.I) hW
      exact ⟨Sum.inr (i + 1, j, b), Nat.lt_succ_self i, show i + 1 < R.I by omega, hj, hDW, hpp⟩
    · obtain ⟨s, hs⟩ := ih (i + 1) (by omega) (by omega) W hW hDW b hlenb
      rw [hpp] at hs
      exact ⟨s, mom9_origin_mono (Nat.le_succ i) hs⟩

/-- Two sparse legs of one level with the same starting point are the same leg. -/
theorem mom9_leg_unique (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i < R.I) {V V' : LCube d}
    (hD : ¬E.Dense V) (hD' : ¬E.Dense V') {a a' : Fin 2}
    (hlen : (E.legs V (E.inc C R i V) a).len ≠ 0)
    (hlen' : (E.legs V' (E.inc C R i V') a').len ≠ 0)
    (hp : E.pp (E.inc C R i V) a = E.pp (E.inc C R i V') a') : V = V' ∧ a = a' := by
  obtain ⟨-, -, -, -, -, e⟩ := mom9_parent hR hA h1 hi hD hlen
  obtain ⟨-, -, -, -, -, e'⟩ := mom9_parent hR hA h1 hi hD' hlen'
  have hVV : V = V' := by rw [e, e', hp]
  subst hVV
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hus := (mom9_leg_nonempty hlen).1
  have h : E.pp (E.inc C R i V) 0 = E.pp (E.inc C R i V) 1 := by
    fin_cases a <;> fin_cases a'
    · exact absurd rfl hne
    · exact hp
    · exact hp.symm
    · exact absurd rfl hne
  exact hus (congrArg E.f h)

open Classical in
/-- The charging map: a starting occurrence of the leg `a` of the cube of level `i` with index
`j`. -/
@[expose] noncomputable def mom9Start (E : Env d) (C : Choice d) (R : Root d) (i : ℕ)
    (j : Fin d → ℤ) (a : Fin 2) : Fin 2 ⊕ (ℕ × (Fin d → ℤ) × Fin 2) :=
  if h : ∃ s, Mom9Origin E C R i
      (E.pp (E.inc C R i (mom9Cube E R i j)) a) s then h.choose else Sum.inl 0

theorem mom9_start_spec (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i < R.I) {j : Fin d → ℤ} (hj : j ∈ mom9Idxs E C R i)
    (hD : ¬E.Dense (mom9Cube E R i j)) {a : Fin 2}
    (hlen : (E.legs (mom9Cube E R i j) (E.inc C R i (mom9Cube E R i j)) a).len ≠ 0) :
    Mom9Origin E C R i (E.pp (E.inc C R i (mom9Cube E R i j)) a) (mom9Start E C R i j a) := by
  classical
  have h := mom9_exists_origin hR hA h1 hi (mom9_cube_mem hR hi.le hj) hD hlen
  have e : mom9Start E C R i j a = h.choose := dite_eq_left h
  rw [e]
  exact h.choose_spec

/-- **The charging of the paper** for the record of the tree. -/
theorem mom9_charging (hR : RootOK E R) (hA : Admissible E C R) {k : ℕ} (hk : R.I = k + 1)
    {M : ℕ} {T : Finset ((Fin d → ℤ) × ℕ)} (hM : R.top.n = 2 * M + 1)
    (hT : (R.top.c, M) ∈ T) :
    let rec' := mom9Record hR hA hk hM hT
    let dense := fun i j => E.Dense (mom9Cube E R i j)
    (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec' i, ∀ a, mom7Leg rec' i U a ≠ none →
      ¬dense i U → ∀ i' V e, mom9Start E C R i U a = Sum.inr (i', V, e) →
        i < i' ∧ i' ≤ k ∧ V ∈ mom7Cubes rec' i' ∧ dense i' V) ∧
    (∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom7Cubes rec' i, ∀ U' ∈ mom7Cubes rec' i, ∀ a a',
      mom7Leg rec' i U a ≠ none → mom7Leg rec' i U' a' ≠ none → ¬dense i U →
        ¬dense i U' → mom9Start E C R i U a = mom9Start E C R i U' a' → U = U' ∧ a = a') := by
  intro rec' dense
  have hcub : ∀ i, i ≤ k + 1 → mom7Cubes rec' i = mom9Idxs E C R i := fun i hi =>
    mom9_record_cubes hR hA hk hM hT hi
  have hne : ∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom9Idxs E C R i, ∀ a, mom7Leg rec' i U a ≠ none →
      (E.legs (mom9Cube E R i U) (E.inc C R i (mom9Cube E R i U)) a).len ≠ 0 := by
    intro i h1 hik U hU a h
    rw [mom9_record_leg hR hA hk hM hT h1 (by omega) hU] at h
    exact mom9_encode_ne_none h
  constructor
  · intro i h1 hik U hU a hleg hD i' V e hs
    rw [hcub i (by omega)] at hU
    have h := mom9_start_spec hR hA h1 (by omega) hU hD (hne i h1 hik U hU a hleg)
    rw [hs] at h
    obtain ⟨h2, h3, h4, h5, -⟩ := h
    change i < i' at h2
    change i' < R.I at h3
    refine ⟨h2, by omega, ?_, h5⟩
    rw [hcub i' (by omega)]
    exact h4
  · intro i h1 hik U hU U' hU' a a' hleg hleg' hD hD' hs
    rw [hcub i (by omega)] at hU hU'
    have hl := hne i h1 hik U hU a hleg
    have hl' := hne i h1 hik U' hU' a' hleg'
    have h := mom9_start_spec hR hA h1 (by omega) hU hD hl
    have h' := mom9_start_spec hR hA h1 (by omega) hU' hD' hl'
    rw [← hs] at h'
    have hp := mom9_origin_point h h'
    obtain ⟨hVV, haa⟩ := mom9_leg_unique hR hA h1 (by omega) hD hD' hl hl' hp
    exact ⟨mom9_cube_injOn (C := C) hU hU' hVV, haa⟩

end IsotropicDrift.Proofs.Moments9

end
