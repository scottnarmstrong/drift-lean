/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.CountSparse
public import IsotropicDrift.Foundations.MomentComb.Count
import Mathlib.Tactic.Linarith

/-! # Visit count (Section 14, `e.mom.count`) for the tree of Step 5

"Let `n_i := |𝒬_i|`, let `N_leg` be the total number of cells on all legs, counted with
multiplicity, and let `B_h` be the number of marked cells of level `h` meeting
`⋃_{U ∈ 𝒬_{h+1}} 4U`. We claim `∑_{i=0}^I n_i ≤ 1 + N_leg`,
`N_leg ≤ 2I + C_1 ∑_{h<I} B_h`, `C_1 := 700 d^{3/2} 5^d`."

`count_bound` is `comparison_count` (`Foundations/MomentComb/Count`) applied to the tree
`Env.Q`: `visCount h U` is the number of cells on the two legs of `U ∈ 𝒬_{h+1}`, `Bset h` the
marked cells of level `h` meeting `⋃_{U ∈ 𝒬_{h+1}} 4U`. The hypotheses of that theorem are
proved in `CountSparse` (sparse and dense legs), `CountInc` (the two special points) and here (the
children are the cells of the legs, a cell meets `4U` for at most `5^d` cubes `U` of the level
above). `count_bound` is conditional on `RootOK`, `Admissible` and `Antitone Ω` (Section 14, the
nesting `Ω_{k'} ⊆ Ω_k`, `k ≤ k'`, of Section 14).

Note: the leg of a sparse cube is bounded with the count `3m` of the coordinate indices of the
cells meeting `H_U` (`HullCount`; for box hulls this is the printed bound).
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Foundations.MomentComb

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

namespace Frame

theorem cellCube_succ (F : Frame d) (h : ℕ) (j : Fin d → ℤ) :
    F.cellCube (h + 1) j = ⟨h + 1, fun k => (F.L h : ℤ) * j k, F.L h⟩ := by
  simp [cellCube]

end Frame

namespace Env

variable {E : Env d} {C : Choice d} {R : Root d}

/-- The cells of the lattice `r_h` meeting `4U`, `U ∈ 𝒬_{h+1}`, that are marked. -/
@[expose] noncomputable def Bset (E : Env d) (C : Choice d) (R : Root d) (h : ℕ) :
    Finset (Fin d → ℤ) :=
  (E.Q C R (h + 1)).biUnion E.marks

/-- The number of cells on the two legs of `U ∈ 𝒬_{h+1}` (with multiplicity). -/
@[expose] noncomputable def visCount (E : Env d) (C : Choice d) (R : Root d) (h : ℕ)
    (U : LCube d) : ℕ :=
  ∑ a : Fin 2, (E.legs U (E.inc C R (h + 1) U) a).len

theorem mem_marks {U : LCube d} {v : Fin d → ℤ} (hv : v ∈ E.marks U) : v ∈ near4 U := by
  classical
  unfold marks at hv
  exact (Finset.mem_filter.mp hv).1

/-- The cubes of `𝒬_i`, `i < I`, are cells. -/
theorem Q_cell (hR : RootOK E R) {i : ℕ} (hi : i < R.I) {U : LCube d} (hU : U ∈ E.Q C R i) :
    ∃ j, U = E.fr.cellCube i j := by
  obtain ⟨V, hV, x, hx⟩ := (mem_Q_pred hi).mp hU
  rw [mem_recv] at hx
  obtain ⟨a, m, hm, hc, -⟩ := hx
  have hlev := (cube_lev_n hR (by omega : i + 1 ≤ R.I) hV).1
  exact ⟨_, by rw [hc, hlev, Nat.add_sub_cancel]⟩

theorem children_card_le {i : ℕ} (U : LCube d) :
    (E.children C R i U).card ≤ ∑ a : Fin 2, (E.legs U (E.inc C R (i + 1) U) a).len := by
  classical
  have hsub : E.children C R i U ⊆ (Finset.univ : Finset (Fin 2)).biUnion fun a =>
      (Finset.range (E.legs U (E.inc C R (i + 1) U) a).len).image fun m =>
        E.fr.cellCube (U.lev - 1) ((E.legs U (E.inc C R (i + 1) U) a).cell m) := by
    intro v hv
    obtain ⟨x, hx⟩ := mem_children.mp hv
    rw [mem_recv] at hx
    obtain ⟨a, m, hm, hc, -⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, hc.symm⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun a _ => ?_
  exact Finset.card_image_le.trans (by simp)

theorem incidence_le (hR : RootOK E R) {h : ℕ} (hh : h < R.I) {v : Fin d → ℤ} :
    ((E.Q C R (h + 1)).filter fun u => v ∈ E.marks u).card ≤ 5 ^ d := by
  classical
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hh) with hlt | heq
  · -- the cubes of level `h + 1 < I` are cells with side `L_h`
    have hLpos : 1 ≤ E.fr.L h := by
      obtain ⟨m, hm⟩ := E.fr.L_odd h
      omega
    have hcell : ∀ u ∈ (E.Q C R (h + 1)).filter (fun u => v ∈ E.marks u), ∃ j,
        u = E.fr.cellCube (h + 1) j ∧ u.c = (fun k => (E.fr.L h : ℤ) * j k) ∧ u.n = E.fr.L h := by
      intro u hu
      obtain ⟨j, hj⟩ := Q_cell hR hlt (Finset.mem_filter.mp hu).1
      refine ⟨j, hj, ?_, ?_⟩ <;> rw [hj, Frame.cellCube_succ]
    let g : LCube d → Fin d → ℤ := fun u k => u.c k / (E.fr.L h : ℤ)
    have hg : ∀ u ∈ (E.Q C R (h + 1)).filter (fun u => v ∈ E.marks u), ∃ j,
        u = E.fr.cellCube (h + 1) j ∧ g u = j := by
      intro u hu
      obtain ⟨j, hj, hc, -⟩ := hcell u hu
      refine ⟨j, hj, ?_⟩
      funext k
      simp only [g, hc]
      exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne' : (E.fr.L h : ℤ) ≠ 0)
    have hinj : Set.InjOn g ↑((E.Q C R (h + 1)).filter (fun u => v ∈ E.marks u)) := by
      intro u hu u' hu' hgu
      obtain ⟨j, hj, hjg⟩ := hg u hu
      obtain ⟨j', hj', hjg'⟩ := hg u' hu'
      have : j = j' := by rw [← hjg, ← hjg', hgu]
      rw [hj, hj', this]
    rw [← Finset.card_image_of_injOn hinj]
    refine card_windows_meeting_cell_le hLpos v _ fun j hj k => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨j', hj', hc, hn⟩ := hcell u hu
    have hv4 := mem_marks (Finset.mem_filter.mp hu).2
    unfold near4 at hv4
    rw [Fintype.mem_piFinset] at hv4
    have hk := Finset.mem_Icc.mp (hv4 k)
    have hck : u.c k = (E.fr.L h : ℤ) * j' k := congrFun hc k
    have hgk : (E.fr.L h : ℤ) * g u k = u.c k := by
      simp only [g]
      rw [hck, Int.mul_ediv_cancel_left _ (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne' : (E.fr.L h : ℤ) ≠ 0)]
    rw [hgk, abs_le]
    rw [hn] at hk
    push_cast
    constructor <;> linarith only [hk.1, hk.2]
  · -- the top level: a single cube
    have hI : h + 1 = R.I := heq
    have : (E.Q C R (h + 1)).card = 1 := by rw [hI, Q_top]; simp
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (this.le.trans (Nat.one_le_pow _ _ (by norm_num)))

/-- **Visit count** (`e.mom.count`, Section 14): `∑_{i=0}^I n_i ≤ 1 + N_leg` and
`N_leg ≤ 2I + C_1 ∑_{h<I} B_h`, `C_1 = 700 d^{3/2} 5^d`. -/
theorem count_bound (hR : RootOK E R) (hA : Admissible E C R) (hΩ : Antitone E.Ω) :
    (∑ i ∈ range (R.I + 1), (E.Q C R i).card) ≤
        1 + ∑ h ∈ range R.I, ∑ u ∈ E.Q C R (h + 1), E.visCount C R h u ∧
      (∑ h ∈ range R.I, ∑ u ∈ E.Q C R (h + 1), (E.visCount C R h u : ℝ)) ≤
        2 * R.I + (700 * (d : ℝ) ^ (3 / 2 : ℝ) * 5 ^ d) *
          ∑ h ∈ range R.I, ((E.Bset C R h).card : ℝ) := by
  classical
  refine comparison_count (U := LCube d) (V := Fin d → ℤ) d R.I (E.Q C R) (E.Bset C R)
    (fun _ u => E.marks u) (fun _ u => ¬E.Dense u) (fun _ u => u.n) (E.visCount C R)
    (fun _ u => E.extra C R u) hR.one_le_d (by rw [Q_top]; simp) ?_ ?_ ?_ ?_ ?_ ?_
  · intro h hh
    have hsub : E.Q C R h ⊆ (E.Q C R (h + 1)).biUnion (E.children C R h) := by
      intro v hv
      obtain ⟨U, hU, x, hx⟩ := (mem_Q_pred hh).mp hv
      exact Finset.mem_biUnion.mpr ⟨U, hU, mem_children.mpr ⟨x, hx⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun U _ => children_card_le U
  · intro h hh u hu
    unfold Bset
    exact Finset.subset_biUnion_of_mem E.marks hu
  · intro h hh v _
    exact incidence_le hR hh
  · intro h hh
    exact sum_extra_le hR hA (by omega)
  · intro h hh u hu hsp
    exact vis_le_sparse hR hA hΩ hh hu hsp
  · intro h hh u hu hns
    have hD : E.Dense u := not_not.mp hns
    obtain ⟨-, -, h20⟩ := cube_n_facts hR (by omega : 1 ≤ h + 1) (by omega) hu
    exact ⟨by omega, hD, vis_le_dense hR hA hh hu hD |>.trans (by omega)⟩

end Env

end IsotropicDrift.Proofs.Moments6

end
