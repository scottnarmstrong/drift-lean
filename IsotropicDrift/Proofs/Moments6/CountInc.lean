/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.CoverInst
import Mathlib.Tactic.Linarith

/-! # The two special points (Section 14, Step 5, visit count)

"The only other sparse legs are single cells `u₀ ∉ F` that start at `x_A` or `p_obs`, and each of
these two points is incoming in at most one cube per level."

* `inc_special_or_mem_Ω`: an incoming point of a cube of level `j` is `x_A`, `p_obs`, or lies in
  `Ω_j` (a new point lies in `Ω_h` by `Admissible`, a point passed down in `Ω_{j+1} ⊆ Ω_j`);
* `eq_cellCube_of_special`: the cube of level `i < I` having `x_A` (or `p_obs`) as an incoming point
  is the cell assigned to it, so it is unique; at level `I` it is `Q_top` (`special_unique`);
* `Env.extra`, `sum_extra_le`: the single-cell legs starting at `x_A`, `p_obs` number at most `2`
  per level.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

namespace Env

variable {E : Env d} {C : Choice d} {R : Root d}

/-- An incoming point is `x_A`, `p_obs`, or lies in `Ω_j`. -/
theorem inc_special_or_mem_Ω (hA : Admissible E C R) (hΩ : Antitone E.Ω)
    {i : ℕ} (hi : i ≤ R.I) {U : LCube d} (hU : U ∈ E.Q C R i) {x : Vec d}
    (hx : x ∈ E.inc C R i U) : x = R.xA ∨ x = R.pobs ∨ x ∈ E.Ω i := by
  suffices h : ∀ n i : ℕ, R.I - i = n → i ≤ R.I → ∀ U : LCube d, U ∈ E.Q C R i →
      ∀ x ∈ E.inc C R i U, x = R.xA ∨ x = R.pobs ∨ x ∈ E.Ω i from h _ i rfl hi U hU x hx
  intro n
  induction n with
  | zero =>
    intro i hn hi U hU x hx
    have : i = R.I := by omega
    subst this
    rw [inc_top] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx.elim Or.inl fun h => Or.inr (Or.inl h)
  | succ n ih =>
    intro i hn hi U hU x hx
    have hlt : i < R.I := by omega
    rw [mem_inc_pred hlt] at hx
    obtain ⟨V, hV, hx⟩ := hx
    rw [mem_recv] at hx
    obtain ⟨a, m, hm, -, hx⟩ := hx
    have key : ∀ k, 1 ≤ k → k ≤ (E.legs V (E.inc C R (i + 1) V) a).len →
        x = E.qpt C V (E.inc C R (i + 1) V) a k → x ∈ E.Ω i := by
      intro k hk1 hk2 hxk
      have := hA.mem_Ω (i + 1) (by omega) (by omega) V hV a k hk1 hk2
      rw [← hxk, Nat.add_sub_cancel] at this
      exact this
    have hus := useful_of_len_pos (by omega : 0 < (E.legs V (E.inc C R (i + 1) V) a).len)
    have hne := useful_nonempty hus
    have hmain : ∀ k, k ≤ m + 1 → m < (E.legs V (E.inc C R (i + 1) V) a).len →
        x = E.qpt C V (E.inc C R (i + 1) V) a k → m ≤ k →
        x = R.xA ∨ x = R.pobs ∨ x ∈ E.Ω i := by
      intro k hk hm' hxk hmk
      by_cases hk0 : k = 0
      · subst hk0
        rw [qpt_zero] at hxk
        have := ih (i + 1) (by omega) (by omega) V hV x (by rw [hxk]; exact pp_mem hne a)
        rcases this with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hΩ (Nat.le_succ i) h))
      · exact Or.inr (Or.inr (key k (Nat.pos_of_ne_zero hk0) (by omega) hxk))
    rcases hx with hx | hx
    · exact hmain m (by omega) hm hx le_rfl
    · exact hmain (m + 1) le_rfl hm hx (by omega)

/-- The cube of level `i < I` that has `x_A` or `p_obs` as an incoming point is the cell assigned to
that point. -/
theorem eq_cellCube_of_special (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (hi : i < R.I)
    {U : LCube d} {x : Vec d} (hx : x = R.xA ∨ x = R.pobs)
    (hxU : x ∈ E.inc C R i U) : U = E.fr.cellCube i (momCellIndex (E.fr.r i) x) := by
  obtain ⟨V, hV, hrecv⟩ := (mem_inc_pred hi).mp hxU
  rw [mem_recv] at hrecv
  obtain ⟨a, m, hm, hc, hxq⟩ := hrecv
  have hlev := (cube_n_facts hR (by omega : 1 ≤ i + 1) (by omega) hV).1
  have hus := useful_of_len_pos (by omega : 0 < (E.legs V (E.inc C R (i + 1) V) a).len)
  have hne := useful_nonempty hus
  have hc' : U = E.fr.cellCube i ((E.legs V (E.inc C R (i + 1) V) a).cell m) := by
    rw [hc, hlev, Nat.add_sub_cancel]
  have hnew : ∀ k, 1 ≤ k → k ≤ (E.legs V (E.inc C R (i + 1) V) a).len →
      x ≠ E.qpt C V (E.inc C R (i + 1) V) a k := by
    intro k hk1 hk2 hxk
    rcases hx with rfl | rfl
    · exact hA.ne_xA (i + 1) (by omega) (by omega) V hV a k hk1 hk2 hxk.symm
    · exact hA.ne_pobs (i + 1) (by omega) (by omega) V hV a k hk1 hk2 hxk.symm
  have hm0 : m = 0 ∧ x = E.qpt C V (E.inc C R (i + 1) V) a 0 := by
    rcases hxq with hxq | hxq
    · by_cases h0 : m = 0
      · exact ⟨h0, by rw [← h0]; exact hxq⟩
      · exact absurd hxq (hnew m (Nat.pos_of_ne_zero h0) (by omega))
    · exact absurd hxq (hnew (m + 1) (by omega) (by omega))
  obtain ⟨rfl, hx0⟩ := hm0
  rw [qpt_zero] at hx0
  rw [hc']
  have hcell0 : (E.legs V (E.inc C R (i + 1) V) a).cell 0 = momCellIndex (E.fr.r i) x := by
    rw [legs_eq hus, leg_cell, walkCell_zero, hx0, cellOf, hlev, Frame.u_succ]
  rw [hcell0]

/-- At most one cube of a level has `x_A` (or `p_obs`) as an incoming point. -/
theorem special_unique (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (hi : i ≤ R.I)
    {x : Vec d} (hx : x = R.xA ∨ x = R.pobs) {U U' : LCube d} (hU : U ∈ E.Q C R i)
    (hU' : U' ∈ E.Q C R i) (h1 : x ∈ E.inc C R i U) (h2 : x ∈ E.inc C R i U') : U = U' := by
  rcases lt_or_eq_of_le hi with hlt | heq
  · rw [eq_cellCube_of_special hR hA hlt hx h1, eq_cellCube_of_special hR hA hlt hx h2]
  · subst heq
    rw [Q_top, Finset.mem_singleton] at hU hU'
    rw [hU, hU']

/-- The leg `a` of `U` is a single cell outside `F` that starts at `x_A` or `p_obs`. -/
@[expose] def ExtraLeg (E : Env d) (C : Choice d) (R : Root d) (U : LCube d) (a : Fin 2) : Prop :=
  (E.legs U (E.inc C R U.lev U) a).len = 1 ∧
    (E.legs U (E.inc C R U.lev U) a).cell 0 ∉ E.fCells U ∧
      (E.pp (E.inc C R U.lev U) a = R.xA ∨ E.pp (E.inc C R U.lev U) a = R.pobs)

/-- The number of legs of `U` that are a single cell outside `F` starting at `x_A` or `p_obs`. -/
@[expose] noncomputable def extra (E : Env d) (C : Choice d) (R : Root d) (U : LCube d) : ℕ :=
  haveI := Classical.propDecidable
  (Finset.univ.filter fun a : Fin 2 => E.ExtraLeg C R U a).card

/-- At most two such legs per level. -/
theorem sum_extra_le (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (hi : i ≤ R.I) :
    ∑ U ∈ E.Q C R i, E.extra C R U ≤ 2 := by
  classical
  have hsum : ∑ U ∈ E.Q C R i, E.extra C R U =
      ((E.Q C R i).sigma fun U : LCube d => Finset.univ.filter fun a : Fin 2 =>
        E.ExtraLeg C R U a).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun U _ => ?_
    unfold extra
    congr
  rw [hsum]
  have hpt : ∀ s ∈ ((E.Q C R i).sigma fun U : LCube d => Finset.univ.filter fun a : Fin 2 =>
        E.ExtraLeg C R U a),
      E.pp (E.inc C R s.1.lev s.1) s.2 ∈ ({R.xA, R.pobs} : Finset (Vec d)) := by
    intro s hs
    obtain ⟨-, hs2⟩ := Finset.mem_sigma.mp hs
    obtain ⟨-, h3⟩ := Finset.mem_filter.mp hs2
    simpa using h3.2.2
  refine (Finset.card_le_card_of_injOn _ hpt ?_).trans (Finset.card_le_two)
  rintro ⟨U, a⟩ hs ⟨U', a'⟩ hs' heq
  simp only [Finset.mem_coe] at hs hs'
  obtain ⟨hU, hs2⟩ := Finset.mem_sigma.mp hs
  obtain ⟨hU', hs2'⟩ := Finset.mem_sigma.mp hs'
  obtain ⟨-, hlen, -, hsp⟩ := Finset.mem_filter.mp hs2
  obtain ⟨-, hlen', -, -⟩ := Finset.mem_filter.mp hs2'
  have hU : U ∈ E.Q C R i := hU
  have hU' : U' ∈ E.Q C R i := hU'
  have hlen : (E.legs U (E.inc C R U.lev U) a).len = 1 := hlen
  have hlen' : (E.legs U' (E.inc C R U'.lev U') a').len = 1 := hlen'
  have hsp : E.pp (E.inc C R U.lev U) a = R.xA ∨ E.pp (E.inc C R U.lev U) a = R.pobs := hsp
  have heq : E.pp (E.inc C R U.lev U) a = E.pp (E.inc C R U'.lev U') a' := heq
  have hlev : U.lev = i := (cube_lev_n hR hi hU).1
  have hlev' : U'.lev = i := (cube_lev_n hR hi hU').1
  have hus := useful_of_len_pos (by omega : 0 < (E.legs U (E.inc C R U.lev U) a).len)
  have hus' := useful_of_len_pos (by omega : 0 < (E.legs U' (E.inc C R U'.lev U') a').len)
  have hmem1 := pp_mem (E := E) (useful_nonempty hus) a
  have hmem2 := pp_mem (E := E) (useful_nonempty hus') a'
  rw [hlev] at hmem1 hsp hus heq
  rw [hlev'] at hmem2 heq
  have hUU : U = U' := by
    refine special_unique hR hA hi hsp hU hU' hmem1 ?_
    rw [heq]
    exact hmem2
  subst hUU
  have haa : a = a' := by
    by_contra hne
    apply hus
    have : E.pp (E.inc C R i U) 0 = E.pp (E.inc C R i U) 1 := by
      fin_cases a <;> fin_cases a' <;> simp_all
    change E.loPt (E.inc C R i U) = E.hiPt (E.inc C R i U) at this
    rw [this]
  subst haa
  rfl

end Env

end IsotropicDrift.Proofs.Moments6

end
