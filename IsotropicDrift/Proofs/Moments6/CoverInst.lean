/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.CoverLemmas
public import IsotropicDrift.Foundations.MomentComb.Cover
import Mathlib.Tactic.Linarith

/-! # Cover (Section 14, `e.mom.cover`) for the tree of Step 5

With `I_f(E) = [inf_E f, sup_E f]` and the union over the children,
`J_U ⊆ I_f(G_U) ∪ ⋃_u J_u` unless `J_U` is a point, without the first term if `U` is dense, and
`J_u ⊆ I_f(2.6u)` for `u ∈ 𝒬_0`; hence
`|f(p_obs) - f(x_A)| ≤ ∑_{i=1}^I ∑_{U ∈ 𝒬_i sparse} osc_{G_U} f + ∑_{u ∈ 𝒬_0} osc_{2.6u} f`.

`cover_bound` is `comparison_cover` (`Foundations/MomentComb/Cover`) applied to the tree `Env.Q`,
with `J_U = [f(p₋), f(p₊)]`; the hypothesis of that theorem on the legs is `cover_step`.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

namespace Env

variable {E : Env d} {C : Choice d} {R : Root d}

/-- `f(p₋)`: the least value of `f` at an incoming point of `U`. -/
@[expose] noncomputable def lowv (E : Env d) (C : Choice d) (R : Root d) (U : LCube d) : ℝ :=
  E.f (E.loPt (E.inc C R U.lev U))

/-- `f(p₊)`: the largest value of `f` at an incoming point of `U`. -/
@[expose] noncomputable def upv (E : Env d) (C : Choice d) (R : Root d) (U : LCube d) : ℝ :=
  E.f (E.hiPt (E.inc C R U.lev U))

/-- The children of `U ∈ 𝒬_{i+1}`. -/
@[expose] noncomputable def children (E : Env d) (C : Choice d) (R : Root d) (i : ℕ)
    (U : LCube d) : Finset (LCube d) :=
  haveI := Classical.decEq (LCube d)
  (E.recv C U (E.inc C R (i + 1) U)).image Prod.fst

/-- The sparse cubes of level `i`. -/
@[expose] noncomputable def sparseQ (E : Env d) (C : Choice d) (R : Root d) (i : ℕ) :
    Finset (LCube d) :=
  haveI := Classical.propDecidable
  (E.Q C R i).filter fun U => ¬E.Dense U

theorem mem_sparseQ {i : ℕ} {U : LCube d} : U ∈ E.sparseQ C R i ↔ U ∈ E.Q C R i ∧ ¬E.Dense U := by
  unfold sparseQ
  exact @Finset.mem_filter _ (fun U => ¬E.Dense U) (fun a => Classical.propDecidable (¬E.Dense a)) _ _

theorem mem_children {i : ℕ} {U v : LCube d} :
    v ∈ E.children C R i U ↔ ∃ x, (v, x) ∈ E.recv C U (E.inc C R (i + 1) U) := by
  classical
  unfold children
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨⟨v', x⟩, hq, rfl⟩
    exact ⟨x, hq⟩
  · rintro ⟨x, hq⟩
    exact ⟨(v, x), hq, rfl⟩

theorem children_subset {i : ℕ} (hi : i < R.I) {U : LCube d} (hU : U ∈ E.Q C R (i + 1)) :
    E.children C R i U ⊆ E.Q C R i := by
  intro v hv
  obtain ⟨x, hx⟩ := mem_children.mp hv
  exact (mem_Q_pred hi).mpr ⟨U, hU, x, hx⟩

theorem cellCube_lev (F : Frame d) (h : ℕ) (j : Fin d → ℤ) : (F.cellCube h j).lev = h := by
  unfold Frame.cellCube
  split_ifs with h0
  · exact h0.symm
  · rfl

theorem inc_nonempty {i : ℕ} (hi : i ≤ R.I) {U : LCube d}
    (hU : U ∈ E.Q C R i) : (E.inc C R i U).Nonempty := by
  rcases lt_or_eq_of_le hi with hlt | heq
  · obtain ⟨V, hV, x, hx⟩ := (mem_Q_pred hlt).mp hU
    exact ⟨x, (mem_inc_pred hlt).mpr ⟨V, hV, hx⟩⟩
  · subst heq
    rw [inc_top]
    simp

theorem lowv_le {i : ℕ} (hR : RootOK E R) (hi : i ≤ R.I) {U : LCube d} (hU : U ∈ E.Q C R i)
    {x : Vec d} (hx : x ∈ E.inc C R i U) : E.f x ∈ Icc (E.lowv C R U) (E.upv C R U) := by
  classical
  have hne := inc_nonempty hi hU
  have hlev := (cube_lev_n hR hi hU).1
  unfold lowv upv
  rw [hlev]
  unfold loPt hiPt
  rw [dite_eq_left hne, dite_eq_left hne]
  exact ⟨(E.inc C R i U).exists_min_image E.f hne |>.choose_spec.2 x hx,
    (E.inc C R i U).exists_max_image E.f hne |>.choose_spec.2 x hx⟩

theorem lowv_le_upv {i : ℕ} (hR : RootOK E R) (hi : i ≤ R.I) {U : LCube d} (hU : U ∈ E.Q C R i) :
    E.lowv C R U ≤ E.upv C R U := by
  obtain ⟨x, hx⟩ := inc_nonempty hi hU
  exact (lowv_le hR hi hU hx).1.trans (lowv_le hR hi hU hx).2

theorem oscSet_of_lev_ne {U : LCube d} (h : U.lev ≠ 0) : E.oscSet U = E.goodSet U := by
  classical
  unfold oscSet
  rw [ite_eq_right h]

/-- A terminal point of a sparse cube lies in `G_U`. -/
theorem qpt_len_mem_good (hR : RootOK E R) (hA : Admissible E C R) {i : ℕ} (hi : i < R.I)
    {U : LCube d} (hU : U ∈ E.Q C R (i + 1)) (hD : ¬E.Dense U) (a : Fin 2)
    (hlen : 1 ≤ (E.legs U (E.inc C R (i + 1) U) a).len) :
    E.qpt C U (E.inc C R (i + 1) U) a (E.legs U (E.inc C R (i + 1) U) a).len ∈ E.goodSet U := by
  obtain ⟨hlev, hodd, h20⟩ := cube_n_facts hR (by omega : 1 ≤ i + 1) (by omega) hU
  have hus := useful_of_len_pos (by omega : 0 < (E.legs U (E.inc C R (i + 1) U) a).len)
  have hne := useful_nonempty hus
  have hp := inc_mem_scaled hR hA (by omega) hU (E.pp_mem hne a)
  have hy : E.tgt U (E.inc C R (i + 1) U) ∈ E.targets U := tgt_mem hR.one_le_d hodd _
  have hend := hA.end_sparse (i + 1) (by omega) (by omega) U hU hD a hlen
  have hΩ := hA.mem_Ω (i + 1) (by omega) (by omega) U hU a _ hlen le_rfl
  have hnF := legEnd_not_mem_fCells hD (E.pp (E.inc C R (i + 1) U) a) hy
  have hcell := legEnd_cellIn (E := E) h20 hp (E.targets_subset U hy)
  have hcell' : CellIn (13 / 5) U
      (E.legEnd U (E.pp (E.inc C R (i + 1) U) a) (E.tgt U (E.inc C R (i + 1) U))) :=
    cellIn_mono (by norm_num) hcell
  have hq := hend.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact momCell_subset_scaled E.fr hcell' hq
  · intro hH
    apply hnF
    rw [mem_fCells_iff]
    exact ⟨hcell', _, hq, hH⟩
  · rw [hlev, Nat.add_sub_cancel]
    exact hΩ

/-- A leg of a sparse cube is empty only if its start lies in `G_U`. -/
theorem pp_mem_good_of_len_zero (hR : RootOK E R) {i : ℕ} (hi : i < R.I) {U : LCube d}
    (hU : U ∈ E.Q C R (i + 1)) (hD : ¬E.Dense U) (hus : E.useful (E.inc C R (i + 1) U))
    (a : Fin 2) (h0 : (E.legs U (E.inc C R (i + 1) U) a).len = 0) :
    E.pp (E.inc C R (i + 1) U) a ∈ E.goodSet U := by
  obtain ⟨hlev, hodd, h20⟩ := cube_n_facts hR (by omega : 1 ≤ i + 1) (by omega) hU
  by_contra hp
  have hy : E.tgt U (E.inc C R (i + 1) U) ∈ E.targets U := tgt_mem hR.one_le_d hodd _
  rw [legs_eq hus, leg_sparse_bad hD hp] at h0
  have hyF := not_mem_fCells_of_target hD hy
  by_cases hF : (E.leg U (E.pp (E.inc C R (i + 1) U) a) (E.tgt U (E.inc C R (i + 1) U))).cell 0 ∈
      E.fCells U
  · rw [leg_cell] at hF
    have := (runLen_spec (E := E) (E.cellOf U (E.pp (E.inc C R (i + 1) U) a)) _ hyF hF).1
    simp only at h0
    omega
  · have := leg_len_of_not_mem (E := E) hD hp hF
    rw [leg_sparse_bad hD hp] at this
    simp only at this h0
    omega

end Env

end IsotropicDrift.Proofs.Moments6

end
