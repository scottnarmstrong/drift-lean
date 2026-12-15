/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.CountInc
public import IsotropicDrift.Proofs.Moments6.CountLegs
import Mathlib.Tactic.Linarith

/-! # The legs of one cube (Section 14, Step 5, visit count)

"Since new points are clean in sparse children, an incoming point of a sparse cube outside `G_U`
is `x_A`, `p_obs` or a point passed down as the first point of a leg; in the last case it lies in
`Ω_i ⊆ Ω_h`, hence in `H_U`, and its first cell is in `F`. By (b) and coordinate monotonicity, a
leg of cells of `F` has at most `3d m(U)` cells. The only other sparse legs are single cells
`u₀ ∉ F` that start at `x_A` or `p_obs`. A dense cube has at most `2 + 6dL_U` cells on its two
legs."

* `leg_len_le_sparse_add`: a leg of a sparse `U ∈ 𝒬_{i+1}` has at most `3d m(U)` cells, plus one if
  it is a single cell outside `F` starting at `x_A` or `p_obs` (`ExtraLeg`);
* `vis_le_sparse`, `vis_le_dense`: the two legs of `U` have at most `6 d m(U) + extra(U)` cells if
  `U` is sparse, and at most `2 + 6 d L_U` if `U` is dense.

The new points enter only through `Admissible.mem_Ω`; the cleanliness in sparse children
(`Admissible.good`) is not needed for the count (a new point in `H_U` just starts a leg in `F`).
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

namespace Env

variable {E : Env d} {C : Choice d} {R : Root d}

open Classical in
theorem leg_len_le_sparse_add (hR : RootOK E R) (hA : Admissible E C R) (hΩ : Antitone E.Ω)
    {i : ℕ} (hi : i < R.I) {U : LCube d} (hU : U ∈ E.Q C R (i + 1)) (hD : ¬E.Dense U)
    (a : Fin 2) :
    (E.legs U (E.inc C R (i + 1) U) a).len ≤
      3 * d * E.m U + (if E.ExtraLeg C R U a then 1 else 0) := by
  obtain ⟨hlev, hodd, h20⟩ := cube_n_facts hR (by omega : 1 ≤ i + 1) (by omega) hU
  by_cases hus : E.useful (E.inc C R (i + 1) U)
  · have hne := useful_nonempty hus
    have hy : E.tgt U (E.inc C R (i + 1) U) ∈ E.targets U := tgt_mem hR.one_le_d hodd _
    rw [legs_eq hus]
    by_cases hp : E.pp (E.inc C R (i + 1) U) a ∈ E.goodSet U
    · rw [leg_sparse_good hD hp]
      exact Nat.zero_le _
    · by_cases h0 : (E.leg U (E.pp (E.inc C R (i + 1) U) a) (E.tgt U (E.inc C R (i + 1) U))).cell 0 ∈
          E.fCells U
      · exact (leg_len_le_sparse hR.one_le_d hD hp hy h0).trans (Nat.le_add_right _ _)
      · have hlen1 := leg_len_of_not_mem hD hp h0
        have hspecial : E.pp (E.inc C R (i + 1) U) a = R.xA ∨
            E.pp (E.inc C R (i + 1) U) a = R.pobs := by
          by_contra hns
          push Not at hns
          rcases inc_special_or_mem_Ω hA hΩ (by omega) hU (pp_mem (E := E) hne a) with h | h | h
          · exact hns.1 h
          · exact hns.2 h
          · have hp24 := inc_mem_scaled hR hA (by omega) hU (pp_mem (E := E) hne a)
            apply hp
            refine ⟨⟨E.fr.mem_scaled_mono (by norm_num) hp24, ?_⟩, ?_⟩
            · intro hH
              apply h0
              rw [leg_cell, walkCell_zero]
              rw [mem_fCells_iff]
              refine ⟨cellIn_mono (by norm_num) (cellOf_cellIn h20 hp24), _,
                mom_mem_cell_index (E.fr.u_pos U.lev) _, hH⟩
            · rw [hlev, Nat.add_sub_cancel]
              exact hΩ (Nat.le_succ i) h
        have hextra : E.ExtraLeg C R U a := by
          unfold ExtraLeg
          rw [hlev]
          refine ⟨?_, ?_, hspecial⟩
          · rw [legs_eq hus]; exact hlen1
          · rw [legs_eq hus]; exact h0
        rw [hlen1, ite_eq_left hextra]
        omega
  · have : (E.legs U (E.inc C R (i + 1) U) a).len = 0 := by
      unfold legs
      rw [ite_eq_right hus]
    omega

open Classical in
theorem vis_le_sparse (hR : RootOK E R) (hA : Admissible E C R) (hΩ : Antitone E.Ω) {i : ℕ}
    (hi : i < R.I) {U : LCube d} (hU : U ∈ E.Q C R (i + 1)) (hD : ¬E.Dense U) :
    ∑ a : Fin 2, (E.legs U (E.inc C R (i + 1) U) a).len ≤ 6 * d * (E.marks U).card + E.extra C R U := by
  have hlev := (cube_lev_n hR (by omega : i + 1 ≤ R.I) hU).1
  have h := fun a => leg_len_le_sparse_add hR hA hΩ hi hU hD a
  calc ∑ a : Fin 2, (E.legs U (E.inc C R (i + 1) U) a).len
      ≤ ∑ a : Fin 2, (3 * d * E.m U + if E.ExtraLeg C R U a then 1 else 0) :=
        Finset.sum_le_sum fun a _ => h a
    _ = 6 * d * (E.marks U).card + E.extra C R U := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        unfold extra
        rw [Finset.card_filter]
        simp only [smul_eq_mul, m]
        congr 1
        ring

theorem vis_le_dense (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ}
    (hi : i < R.I) {U : LCube d} (hU : U ∈ E.Q C R (i + 1)) (hD : E.Dense U) :
    ∑ a : Fin 2, (E.legs U (E.inc C R (i + 1) U) a).len ≤ 2 + 6 * d * U.n := by
  classical
  obtain ⟨hlev, hodd, h20⟩ := cube_n_facts hR (by omega : 1 ≤ i + 1) (by omega) hU
  have hbd : ∀ a : Fin 2, (E.legs U (E.inc C R (i + 1) U) a).len ≤ 3 * d * U.n := by
    intro a
    by_cases hus : E.useful (E.inc C R (i + 1) U)
    · have hne := useful_nonempty hus
      have hp := inc_mem_scaled hR hA (by omega) hU (pp_mem (E := E) hne a)
      have hy : E.tgt U (E.inc C R (i + 1) U) ∈ cellsIn 1 U := by
        have := tgt_mem hR.one_le_d hodd (E := E) (E.inc C R (i + 1) U)
        rwa [hD.targets_eq] at this
      rw [legs_eq hus]
      exact leg_len_le_dense hR.one_le_d hD h20 hp hy
    · have : (E.legs U (E.inc C R (i + 1) U) a).len = 0 := by
        unfold legs
        rw [ite_eq_right hus]
      omega
  have h0 := hbd 0
  have h1 := hbd 1
  rw [Fin.sum_univ_two]
  have e : 6 * d * U.n = 3 * d * U.n + 3 * d * U.n := by ring
  rw [e]
  linarith only [h0, h1]

end Env

end IsotropicDrift.Proofs.Moments6

end
