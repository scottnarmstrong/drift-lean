/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.LegProps
import Mathlib.Tactic.Linarith

/-! # The tree of comparisons (Section 14, Step 5)

"We construct sets `𝒬_i` of cubes of level `i` (cells if `i = 0`), with `𝒬_I := {Q_top}`. Each
`U ∈ 𝒬_i` carries a finite set of *incoming points* in `2.4U`; those of `Q_top` are `x_A` and
`p_obs`. For every such `U` let `p₋, p₊` be incoming points at which `f` is minimal and maximal.
Children are constructed for `U ∈ 𝒬_i` with `i ≥ 1`. If `f(p₋) = f(p₊)`, then `U` has no
children. The cells of the legs are the *children* of `U`, and `𝒬_{i-1}` consists of all
children of the cubes of `𝒬_i`. The first cell of a leg receives `p`; consecutive cells `u, u'`
of a leg receive a common *transition point* in `u' ∩ 2.4u`; and the last cell `u` of a leg
receives a common point of `y`, chosen once, if `U` is dense, and a *terminal point* in
`e ∩ 2.4u` if `U` is sparse."

The new points are chosen by the data `Choice` (a function of the cube, its incoming set and the
position); the printed requirements on them ("every new point is taken in `Ω_h`, different from
`x_A` and `p_obs`, and in `G_u` for each sparse child `u` receiving it") are the specification
`Admissible` (file `Admissible`), whose satisfiability is the volume argument of Section 14.

* `Env.pp`, `Env.legs`, `Env.tgt`: the extreme incoming points, the two legs and the target;
* `Env.qpt`, `Env.recv`, `Env.children`: the points of the legs and what each child receives;
* `Env.Q`, `Env.inc`: the sets `𝒬_i` and the incoming sets, by recursion from `Q_top` down.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

/-- The root of the tree: the level `I`, the cube `Q_top`, the anchor `x_A` and the point
`p_obs`. -/
structure Root (d : ℕ) where
  /-- the top level `I` -/
  I : ℕ
  /-- the cube `Q_top` -/
  top : LCube d
  /-- the anchor `x_A` -/
  xA : Vec d
  /-- the observation point `p_obs` -/
  pobs : Vec d

/-- The choice of the new points: transition and terminal points `pt U inc i k` of the leg `i` of
`U` (position `k`: after the `k`-th cell), the common point `pc U inc` of the target of a dense
cube. -/
structure Choice (d : ℕ) where
  /-- the transition and terminal points -/
  pt : LCube d → Finset (Vec d) → Fin 2 → ℕ → Vec d
  /-- the common point of the target of a dense cube -/
  pc : LCube d → Finset (Vec d) → Vec d

namespace Env

variable (E : Env d)

/-- An incoming point where `f` is minimal. -/
@[expose] noncomputable def loPt (inc : Finset (Vec d)) : Vec d :=
  haveI := Classical.propDecidable
  if h : inc.Nonempty then (inc.exists_min_image E.f h).choose else 0

/-- An incoming point where `f` is maximal. -/
@[expose] noncomputable def hiPt (inc : Finset (Vec d)) : Vec d :=
  haveI := Classical.propDecidable
  if h : inc.Nonempty then (inc.exists_max_image E.f h).choose else 0

/-- The points `p₋, p₊`. -/
@[expose] noncomputable def pp (inc : Finset (Vec d)) : Fin 2 → Vec d := ![E.loPt inc, E.hiPt inc]

/-- `f(p₋) ≠ f(p₊)`: the cube has children. -/
@[expose] def useful (inc : Finset (Vec d)) : Prop := E.f (E.loPt inc) ≠ E.f (E.hiPt inc)

/-- The leg `i` of the cube `U` with incoming set `inc`; empty if `f(p₋) = f(p₊)`. -/
@[expose] noncomputable def legs (U : LCube d) (inc : Finset (Vec d)) (i : Fin 2) : Leg d :=
  haveI := Classical.propDecidable
  if E.useful inc then E.leg U (E.pp inc i) (E.target U (E.pp inc)) else ⟨0, fun _ => 0⟩

/-- The target of the cube `U` with incoming set `inc`. -/
@[expose] noncomputable def tgt (U : LCube d) (inc : Finset (Vec d)) : Fin d → ℤ :=
  E.target U (E.pp inc)

/-- The point received at position `k` of the leg `i`: `p` at `k = 0`, the transition points
at `0 < k < len`, and at `k = len` the common point of the target (dense) or the terminal point
(sparse). -/
@[expose] noncomputable def qpt (C : Choice d) (U : LCube d) (inc : Finset (Vec d)) (i : Fin 2)
    (k : ℕ) : Vec d :=
  haveI := Classical.propDecidable
  if k = 0 then E.pp inc i
  else if k = (E.legs U inc i).len ∧ E.Dense U then C.pc U inc
  else C.pt U inc i k

/-- The children of `U` with the points they receive: the cell `m` of the leg `i` receives the
points at positions `m` and `m + 1`. -/
@[expose] noncomputable def recv (C : Choice d) (U : LCube d) (inc : Finset (Vec d)) :
    Finset (LCube d × Vec d) :=
  haveI := Classical.decEq (LCube d × Vec d)
  (univ : Finset (Fin 2)).biUnion fun i =>
    (range (E.legs U inc i).len).biUnion fun m =>
      {(E.fr.cellCube (U.lev - 1) ((E.legs U inc i).cell m), E.qpt C U inc i m),
        (E.fr.cellCube (U.lev - 1) ((E.legs U inc i).cell m), E.qpt C U inc i (m + 1))}

theorem mem_recv {C : Choice d} {U : LCube d} {inc : Finset (Vec d)} {c : LCube d} {x : Vec d} :
    (c, x) ∈ E.recv C U inc ↔ ∃ i : Fin 2, ∃ m < (E.legs U inc i).len,
      c = E.fr.cellCube (U.lev - 1) ((E.legs U inc i).cell m) ∧
        (x = E.qpt C U inc i m ∨ x = E.qpt C U inc i (m + 1)) := by
  classical
  simp only [recv, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨i, m, hm, h | h⟩
    · exact ⟨i, m, hm, h.1, Or.inl h.2⟩
    · exact ⟨i, m, hm, h.1, Or.inr h.2⟩
  · rintro ⟨i, m, hm, hc, h | h⟩
    · exact ⟨i, m, hm, Or.inl ⟨hc, h⟩⟩
    · exact ⟨i, m, hm, Or.inr ⟨hc, h⟩⟩

/-- The state at a level: the set of cubes and the incoming sets. -/
abbrev State (d : ℕ) := Finset (LCube d) × (LCube d → Finset (Vec d))

/-- Passing from the level `i` to the level `i - 1`: the children of all cubes, with the points
they receive. -/
@[expose] noncomputable def stepState (C : Choice d) (S : State d) : State d :=
  haveI := Classical.decEq (LCube d)
  haveI := Classical.decEq (Vec d)
  haveI := Classical.decEq (LCube d × Vec d)
  (S.1.biUnion fun U => (E.recv C U (S.2 U)).image Prod.fst,
    fun c => S.1.biUnion fun U => ((E.recv C U (S.2 U)).filter fun q => q.1 = c).image Prod.snd)

/-- The state after `n` steps from the top. -/
@[expose] noncomputable def stateAt (E : Env d) (C : Choice d) (R : Root d) : ℕ → State d
  | 0 => ({R.top}, fun _ => {R.xA, R.pobs})
  | n + 1 => E.stepState C (stateAt E C R n)

/-- The set `𝒬_i` of cubes of level `i ≤ I`. -/
@[expose] noncomputable def Q (C : Choice d) (R : Root d) (i : ℕ) : Finset (LCube d) :=
  (E.stateAt C R (R.I - i)).1

/-- The incoming points of a cube of level `i ≤ I`. -/
@[expose] noncomputable def inc (C : Choice d) (R : Root d) (i : ℕ) (U : LCube d) :
    Finset (Vec d) :=
  (E.stateAt C R (R.I - i)).2 U

variable {E} {C : Choice d} {R : Root d}

theorem Q_top : E.Q C R R.I = {R.top} := by
  simp [Q, stateAt]

theorem inc_top (U : LCube d) : E.inc C R R.I U = {R.xA, R.pobs} := by
  simp [inc, stateAt]

theorem stateAt_succ_of_lt {i : ℕ} (hi : i < R.I) :
    E.stateAt C R (R.I - i) = E.stepState C (E.stateAt C R (R.I - (i + 1))) := by
  have : R.I - i = (R.I - (i + 1)) + 1 := by omega
  rw [this]
  rfl

theorem mem_Q_pred {i : ℕ} (hi : i < R.I) {c : LCube d} :
    c ∈ E.Q C R i ↔ ∃ U ∈ E.Q C R (i + 1), ∃ x, (c, x) ∈ E.recv C U (E.inc C R (i + 1) U) := by
  classical
  unfold Q
  rw [stateAt_succ_of_lt hi]
  unfold stepState
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨U, hU, ⟨c', x⟩, hq, rfl⟩
    exact ⟨U, hU, x, hq⟩
  · rintro ⟨U, hU, x, hq⟩
    exact ⟨U, hU, (c, x), hq, rfl⟩

theorem mem_inc_pred {i : ℕ} (hi : i < R.I) {c : LCube d} {x : Vec d} :
    x ∈ E.inc C R i c ↔ ∃ U ∈ E.Q C R (i + 1), (c, x) ∈ E.recv C U (E.inc C R (i + 1) U) := by
  classical
  unfold inc Q
  rw [stateAt_succ_of_lt hi]
  unfold stepState
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨U, hU, ⟨c', x'⟩, ⟨hq, rfl⟩, rfl⟩
    exact ⟨U, hU, hq⟩
  · rintro ⟨U, hU, hq⟩
    exact ⟨U, hU, (c, x), ⟨hq, rfl⟩, rfl⟩

/-- The cubes of level `i` have level `i`. -/
theorem lev_of_mem_Q (htop : R.top.lev = R.I) {i : ℕ} (hi : i ≤ R.I) {U : LCube d}
    (hU : U ∈ E.Q C R i) : U.lev = i := by
  suffices h : ∀ n i : ℕ, R.I - i = n → i ≤ R.I → ∀ U : LCube d, U ∈ E.Q C R i → U.lev = i from
    h _ i rfl hi U hU
  intro n
  induction n with
  | zero =>
    intro i hn hi U hU
    have : i = R.I := by omega
    subst this
    rw [Q_top] at hU
    rw [Finset.mem_singleton.mp hU, htop]
  | succ n ih =>
    intro i hn hi U hU
    have hlt : i < R.I := by omega
    rw [mem_Q_pred hlt] at hU
    obtain ⟨V, hV, x, hx⟩ := hU
    rw [mem_recv] at hx
    obtain ⟨j, m, hm, hc, -⟩ := hx
    have hV' := ih (i + 1) (by omega) (by omega) V hV
    subst hc
    simp only [Frame.cellCube]
    split_ifs with h0
    · rw [hV'] at h0
      simp at h0
      simp [h0]
    · rw [hV']
      simp

end Env

end IsotropicDrift.Proofs.Moments6

end
