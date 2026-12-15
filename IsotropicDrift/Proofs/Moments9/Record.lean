/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments7.Records
public import IsotropicDrift.Proofs.Moments9.Encode
public import IsotropicDrift.Proofs.Moments6.CostInst
import Mathlib.Tactic.Linarith

/-!
# The record of the realized tree (Section 14)

"On `E_b`, let `Π_*` be the record of the tree of Step 5."

For a tree `E.Q C R` with `RootOK` and `Admissible`, and a set `T` of top cubes containing that of
`R` (`R.top = (c, 2M+1)`, `I = k + 1`):

* `mom9Idxs E C R i`: the indices of the cubes of `𝒬_i` (the cell index for `i < I`, the centre
  index of `Q_top` for `i = I`), and `mom9Cube E R i j` the cube with index `j`;
* `mom9Record`: the record `Π_*`;
* `mom9_record_cubes`, `mom9_record_leg`: its sets are the sets `𝒬_i` of the tree and its legs are
  the legs of the tree.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Proofs.Moments6 IsotropicDrift.Moments7

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ}

/-- The index of a cell: `U = cellCube h j` has index `j`. -/
@[expose] def mom9Idx (F : Frame d) (U : LCube d) : Fin d → ℤ :=
  if U.lev = 0 then U.c else fun a => U.c a / (F.L (U.lev - 1) : ℤ)

theorem mom9_idx_cellCube (F : Frame d) (h : ℕ) (j : Fin d → ℤ) :
    mom9Idx F (F.cellCube h j) = j := by
  unfold mom9Idx
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [Frame.cellCube]
  have h0 : h ≠ 0 := hh.ne'
  have e : F.cellCube h j = ⟨h, fun a => (F.L (h - 1) : ℤ) * j a, F.L (h - 1)⟩ := ite_eq_right h0
  rw [e, ite_eq_right h0]
  funext a
  have hL : (F.L (h - 1) : ℤ) ≠ 0 := by
    exact_mod_cast (F.L_odd (h - 1)).pos.ne'
  exact Int.mul_ediv_cancel_left _ hL

theorem mom9_cellCube_injective (F : Frame d) (h : ℕ) : Function.Injective (F.cellCube h) :=
  Function.LeftInverse.injective (g := mom9Idx F) (mom9_idx_cellCube F h)

/-- The cube of level `i` with index `j`; at `i = I` it is `Q_top`. -/
@[expose] def mom9Cube (E : Env d) (R : Root d) (i : ℕ) (j : Fin d → ℤ) : LCube d :=
  if i = R.I then R.top else E.fr.cellCube i j

/-- The indices of the cubes of `𝒬_i`. -/
@[expose] noncomputable def mom9Idxs (E : Env d) (C : Choice d) (R : Root d) (i : ℕ) :
    Finset (Fin d → ℤ) :=
  if i = R.I then {R.top.c} else (E.Q C R i).image (mom9Idx E.fr)

/-- The leg `a` of the cube of level `i` with index `j`, as a leg of a record. -/
@[expose] noncomputable def mom9Leg (E : Env d) (C : Choice d) (R : Root d) (i : ℕ)
    (j : Fin d → ℤ) (a : Fin 2) : Mom7Leg d :=
  mom9Encode (E.legs (mom9Cube E R i j) (E.inc C R i (mom9Cube E R i j)) a)

variable {E : Env d} {C : Choice d} {R : Root d}

/-- The cube with an index of `𝒬_i` belongs to `𝒬_i`. -/
theorem mom9_cube_mem (hR : RootOK E R) {i : ℕ} (hi : i ≤ R.I) {j : Fin d → ℤ}
    (hj : j ∈ mom9Idxs E C R i) : mom9Cube E R i j ∈ E.Q C R i := by
  unfold mom9Idxs at hj
  unfold mom9Cube
  split_ifs at hj ⊢ with h
  · subst h
    rw [Env.Q_top]
    exact Finset.mem_singleton_self _
  · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨j', rfl⟩ := Env.Q_cell hR (lt_of_le_of_ne hi h) hV
    rwa [mom9_idx_cellCube]

/-- Every cube of `𝒬_i` has an index. -/
theorem mom9_exists_idx (hR : RootOK E R) {i : ℕ} (hi : i ≤ R.I) {U : LCube d}
    (hU : U ∈ E.Q C R i) : ∃ j ∈ mom9Idxs E C R i, mom9Cube E R i j = U := by
  unfold mom9Idxs mom9Cube
  split_ifs with h
  · subst h
    rw [Env.Q_top, Finset.mem_singleton] at hU
    exact ⟨_, Finset.mem_singleton_self _, hU.symm⟩
  · obtain ⟨j, hj⟩ := Env.Q_cell hR (lt_of_le_of_ne hi h) hU
    refine ⟨j, Finset.mem_image.mpr ⟨U, hU, ?_⟩, hj.symm⟩
    rw [hj, mom9_idx_cellCube]

/-- The index determines the cube. -/
theorem mom9_cube_injOn {i : ℕ} :
    Set.InjOn (mom9Cube E R i) ↑(mom9Idxs E C R i) := by
  intro j hj j' hj' h
  by_cases hi : i = R.I
  · unfold mom9Idxs at hj hj'
    rw [ite_eq_left hi, Finset.coe_singleton, Set.mem_singleton_iff] at hj hj'
    rw [hj, hj']
  · unfold mom9Cube at h
    rw [ite_eq_right hi, ite_eq_right hi] at h
    exact mom9_cellCube_injective E.fr i h

/-- Sums over the indices are sums over `𝒬_i`. -/
theorem mom9_sum_cubes {M : Type*} [AddCommMonoid M] (hR : RootOK E R) {i : ℕ} (hi : i ≤ R.I)
    (g : LCube d → M) :
    ∑ j ∈ mom9Idxs E C R i, g (mom9Cube E R i j) = ∑ U ∈ E.Q C R i, g U := by
  classical
  have e : E.Q C R i = (mom9Idxs E C R i).image (mom9Cube E R i) := by
    ext U
    rw [Finset.mem_image]
    constructor
    · exact mom9_exists_idx hR hi
    · rintro ⟨j, hj, rfl⟩
      exact mom9_cube_mem hR hi hj
  rw [e, Finset.sum_image mom9_cube_injOn]

theorem mom9_card_idxs (hR : RootOK E R) {i : ℕ} (hi : i ≤ R.I) :
    (mom9Idxs E C R i).card = (E.Q C R i).card := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
    mom9_sum_cubes (C := C) hR hi fun _ => 1]

/-- In a leg of a cube of the tree, consecutive cells are distinct neighbours. -/
theorem mom9_legs_steps (hd : 1 ≤ d) {U : LCube d} (hn : Odd U.n) (inc : Finset (Vec d))
    (a : Fin 2) : Mom9Steps (E.legs U inc a) := by
  intro m hm
  have hus := Env.useful_of_len_pos (by omega : 0 < (E.legs U inc a).len)
  have hy : E.tgt U inc ∈ E.targets U := Env.tgt_mem hd hn inc
  rw [Env.legs_eq hus] at hm ⊢
  rw [Env.leg_cell]
  refine ⟨?_, mom9_walk_near _ _ _⟩
  have hlt : m < walkLen (E.cellOf U (E.pp inc a)) (E.tgt U inc) := by
    by_cases hD : E.Dense U
    · rw [Env.leg_dense hD] at hm
      simp only at hm
      omega
    by_cases hp : E.pp inc a ∈ E.goodSet U
    · rw [Env.leg_sparse_good hD hp] at hm
      exact absurd hm (by simp)
    by_cases h0 : (E.leg U (E.pp inc a) (E.tgt U inc)).cell 0 ∈ E.fCells U
    · have := Env.leg_len_le_walkLen hD hp hy h0
      omega
    · have := Env.leg_len_of_not_mem hD hp h0
      omega
  obtain ⟨l, hl, -⟩ := walkCell_step (E.cellOf U (E.pp inc a)) (E.tgt U inc) hlt
  exact fun h => hl (congrFun h l)

theorem mom9_tree_steps (hR : RootOK E R) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ R.I) {j : Fin d → ℤ}
    (hj : j ∈ mom9Idxs E C R i) (a : Fin 2) :
    Mom9Steps (E.legs (mom9Cube E R i j) (E.inc C R i (mom9Cube E R i j)) a) :=
  mom9_legs_steps hR.one_le_d (Env.cube_n_facts hR h1 hi (mom9_cube_mem hR hi hj)).2.1 _ a

/-- The cells of the encoded leg. -/
theorem mom9_mem_legCells (hR : RootOK E R) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ R.I) {j : Fin d → ℤ}
    (hj : j ∈ mom9Idxs E C R i) (a : Fin 2) (y : Fin d → ℤ) :
    y ∈ mom7LegCells (mom9Leg E C R i j a) ↔
      ∃ m < (E.legs (mom9Cube E R i j) (E.inc C R i (mom9Cube E R i j)) a).len,
        (E.legs (mom9Cube E R i j) (E.inc C R i (mom9Cube E R i j)) a).cell m = y := by
  unfold mom9Leg
  rw [mom9_legCells_encode (mom9_tree_steps hR h1 hi hj a), List.mem_map]
  simp only [List.mem_range]

/-- The encoded legs are legs of their cubes. -/
theorem mom9_leg_valid (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (hi : i < R.I)
    {j : Fin d → ℤ} (hj : j ∈ mom9Idxs E C R (i + 1)) (a : Fin 2) :
    Mom7LegValid (mom9Cube E R (i + 1) j).c (mom9Cube E R (i + 1) j).n
      (mom9Leg E C R (i + 1) j a) := by
  refine mom9_valid_encode (mom9_tree_steps hR (by omega) (by omega) hj a) _ fun m hm => ?_
  exact (Env.legs_cellIn hR hA hi (mom9_cube_mem hR (by omega) hj) a m hm).1

/-- The cells of the legs of the cubes of level `h + 1` are the cubes of level `h`. -/
theorem mom9_kids (hR : RootOK E R) {h : ℕ} (hh : h < R.I) :
    mom7Kids (mom9Idxs E C R (h + 1)) (fun U a => mom9Leg E C R (h + 1) U.1 a) =
      (E.Q C R h).image (mom9Idx E.fr) := by
  classical
  ext y
  have hS : y ∈ (E.Q C R h).image (mom9Idx E.fr) ↔ E.fr.cellCube h y ∈ E.Q C R h := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨V, hV, rfl⟩
      obtain ⟨j', rfl⟩ := Env.Q_cell hR hh hV
      rwa [mom9_idx_cellCube]
    · exact fun hy => ⟨_, hy, mom9_idx_cellCube _ _ _⟩
  rw [hS, mom7Kids]
  simp only [Finset.mem_biUnion, Finset.mem_attach, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨⟨j, hj⟩, a, hy⟩
    rw [mom9_mem_legCells hR (by omega) (by omega) hj] at hy
    obtain ⟨m, hm, rfl⟩ := hy
    have hV := mom9_cube_mem (C := C) hR (by omega : h + 1 ≤ R.I) hj
    have hlev := (Env.cube_lev_n hR (by omega : h + 1 ≤ R.I) hV).1
    refine (Env.mem_Q_pred hh).mpr ⟨_, hV, _, E.mem_recv.mpr ⟨a, m, hm, ?_, Or.inl rfl⟩⟩
    rw [hlev, Nat.add_sub_cancel]
  · intro hy
    obtain ⟨V, hV, x, hx⟩ := (Env.mem_Q_pred hh).mp hy
    obtain ⟨j, hj, rfl⟩ := mom9_exists_idx hR (by omega : h + 1 ≤ R.I) hV
    rw [E.mem_recv] at hx
    obtain ⟨a, m, hm, hc, -⟩ := hx
    have hlev := (Env.cube_lev_n hR (by omega : h + 1 ≤ R.I) hV).1
    rw [hlev, Nat.add_sub_cancel] at hc
    refine ⟨⟨j, hj⟩, a, (mom9_mem_legCells hR (by omega) (by omega) hj a y).mpr ⟨m, hm, ?_⟩⟩
    exact (mom9_cellCube_injective E.fr h hc).symm

variable {k : ℕ} {T : Finset ((Fin d → ℤ) × ℕ)} {M : ℕ}

/-- The legs of the cells of `Π_*` are legs of those cells. -/
theorem mom9_valid_cell (hR : RootOK E R) (hA : Admissible E C R) (hk : R.I = k + 1) :
    ∀ i, 1 ≤ i → i ≤ k → ∀ U ∈ mom9Idxs E C R i, ∀ a,
      Mom7LegValid (fun j => (E.fr.L (i - 1) : ℤ) * U j) (E.fr.L (i - 1))
        (mom9Leg E C R i U a) := by
  intro i h1 hi U hU a
  obtain ⟨h, rfl⟩ : ∃ h, i = h + 1 := ⟨i - 1, by omega⟩
  have hv := mom9_leg_valid hR hA (by omega : h < R.I) hU a
  have e : mom9Cube E R (h + 1) U =
      ⟨h + 1, fun j => (E.fr.L h : ℤ) * U j, E.fr.L h⟩ := by
    unfold mom9Cube
    rw [ite_eq_right (by omega), Frame.cellCube_succ]
  rw [e] at hv
  simpa only [Nat.add_sub_cancel] using hv

/-- At the top level the cube is `Q_top`. -/
theorem mom9_top_cube (hk : R.I = k + 1) (j : Fin d → ℤ) :
    mom9Cube E R (k + 1) j = R.top := by
  unfold mom9Cube
  exact ite_eq_left hk.symm

theorem mom9_idxs_top (hk : R.I = k + 1) : mom9Idxs E C R (k + 1) = {R.top.c} := by
  unfold mom9Idxs
  exact ite_eq_left hk.symm

theorem mom9_valid_top (hR : RootOK E R) (hA : Admissible E C R) (hk : R.I = k + 1)
    (hM : R.top.n = 2 * M + 1) (a : Fin 2) :
    Mom7LegValid R.top.c (2 * M + 1) (mom9Leg E C R (k + 1) R.top.c a) := by
  have hv := mom9_leg_valid hR hA (by omega : k < R.I)
    (j := R.top.c) (by rw [mom9_idxs_top hk]; exact Finset.mem_singleton_self _) a
  rwa [mom9_top_cube hk, hM] at hv

theorem mom9_kids_cell (hR : RootOK E R) (hk : R.I = k + 1) :
    ∀ h < k, mom7Kids (mom9Idxs E C R (h + 1)) (fun U a => mom9Leg E C R (h + 1) U.1 a) =
      mom9Idxs E C R h := by
  intro h hh
  rw [mom9_kids hR (by omega : h < R.I)]
  unfold mom9Idxs
  rw [ite_eq_right (by omega : h ≠ R.I)]

theorem mom9_kids_top (hR : RootOK E R) (hk : R.I = k + 1) :
    mom7Kids {R.top.c} (fun _ a => mom9Leg E C R (k + 1) R.top.c a) = mom9Idxs E C R k := by
  have h := mom9_kids (C := C) hR (by omega : k < R.I)
  have e : mom9Idxs E C R k = (E.Q C R k).image (mom9Idx E.fr) := by
    unfold mom9Idxs
    rw [ite_eq_right (by omega : k ≠ R.I)]
  rw [e, ← h]
  ext y
  rw [mom9_idxs_top hk]
  simp only [mom7Kids, Finset.mem_biUnion, Finset.mem_attach, Finset.mem_univ, true_and,
    List.mem_toFinset]
  constructor
  · rintro ⟨_, a, ha⟩
    exact ⟨⟨R.top.c, Finset.mem_singleton_self _⟩, a, ha⟩
  · rintro ⟨⟨j, hj⟩, a, ha⟩
    obtain rfl : j = R.top.c := Finset.mem_singleton.mp hj
    exact ⟨⟨R.top.c, Finset.mem_singleton_self _⟩, a, ha⟩

/-- **The record `Π_*` of the realized tree** (Section 14). -/
@[expose] noncomputable def mom9Record (hR : RootOK E R) (hA : Admissible E C R)
    (hk : R.I = k + 1) (hM : R.top.n = 2 * M + 1) (hT : (R.top.c, M) ∈ T) :
    Mom7Record E.fr.L k T :=
  ⟨⟨(R.top.c, M), hT⟩,
    ⟨fun a => ⟨mom9Leg E C R (k + 1) R.top.c a, mom9_valid_top hR hA hk hM a⟩,
      mom9Tree E.fr.L (mom9Idxs E C R) (mom9Leg E C R) k _ (mom9_kids_top hR hk)
        (mom9_valid_cell hR hA hk) (mom9_kids_cell hR hk)⟩⟩

/-- The sets of `Π_*` are the sets `𝒬_i` of the tree. -/
theorem mom9_record_cubes (hR : RootOK E R) (hA : Admissible E C R) (hk : R.I = k + 1)
    (hM : R.top.n = 2 * M + 1) (hT : (R.top.c, M) ∈ T) {i : ℕ} (hi : i ≤ k + 1) :
    mom7Cubes (mom9Record hR hA hk hM hT) i = mom9Idxs E C R i := by
  rcases Nat.lt_or_ge i (k + 1) with h | h
  · rw [mom7_cubes_of_lt _ h]
    exact mom9_treeCells _ _ _ k _ _ _ _ i (by omega)
  · obtain rfl : i = k + 1 := by omega
    rw [mom7_cubes_top, mom9_idxs_top hk]
    rfl

/-- The legs of `Π_*` are the legs of the tree. -/
theorem mom9_record_leg (hR : RootOK E R) (hA : Admissible E C R) (hk : R.I = k + 1)
    (hM : R.top.n = 2 * M + 1) (hT : (R.top.c, M) ∈ T) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ k + 1)
    {j : Fin d → ℤ} (hj : j ∈ mom9Idxs E C R i) (a : Fin 2) :
    mom7Leg (mom9Record hR hA hk hM hT) i j a = mom9Leg E C R i j a := by
  unfold mom7Leg
  split_ifs with h
  · subst h
    rw [mom9_idxs_top hk, Finset.mem_singleton] at hj
    subst hj
    rfl
  · exact mom9_treeLeg _ _ _ k _ _ _ _ i h1 (by omega) j hj a

/-- The centre and ratio of a cube of `Π_*` are those of the cube of the tree. -/
theorem mom9_record_center_ratio (hR : RootOK E R) (hA : Admissible E C R) (hk : R.I = k + 1)
    (hM : R.top.n = 2 * M + 1) (hT : (R.top.c, M) ∈ T) {i : ℕ} (h1 : 1 ≤ i) (j : Fin d → ℤ) :
    mom7CubeCenter (mom9Record hR hA hk hM hT) i j = (mom9Cube E R i j).c ∧
      mom7Ratio (mom9Record hR hA hk hM hT) i = (mom9Cube E R i j).n := by
  unfold mom7CubeCenter mom7Ratio mom9Cube
  by_cases h : i = k + 1
  · have h' : i = R.I := by omega
    simp only [ite_eq_left h, ite_eq_left h']
    exact ⟨rfl, hM.symm⟩
  · have h' : i ≠ R.I := by omega
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    simp only [ite_eq_right h, ite_eq_right h', Frame.cellCube_succ, Nat.add_sub_cancel,
      and_self]

end IsotropicDrift.Proofs.Moments9

end
