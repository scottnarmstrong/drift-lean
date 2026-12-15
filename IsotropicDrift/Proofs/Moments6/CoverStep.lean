/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.CoverInst
import Mathlib.Tactic.Linarith

/-! # Cover for the tree of Step 5 (Section 14, `e.mom.cover`)

* `cover_step`: `J_U ⊆ I_f(G_U) ∪ ⋃_{u child} J_u` unless `J_U` is a point, without the first term
  if `U` is dense (the interval of the two legs: successive points of a leg are incoming points of a
  common child, and the chain from `p_±` ends in `G_U` — at `p_±` if the leg is empty — or at the
  common point of `y`);
* `cover_bound`: `|f(p_obs) - f(x_A)| ≤ ∑_{i=1}^I ∑_{U ∈ 𝒬_i sparse} osc_{G_U} f +
  ∑_{u ∈ 𝒬_0} osc_{2.6u} f` (`e.mom.cover`), by `comparison_cover`.

Both are conditional on `RootOK` (the root data), `Admissible` (the printed requirements on the new
points, Section 14) and the continuity of `f = log ρ_b`.
-/

public section

open PDE Set Finset IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Foundations.MomentComb

namespace IsotropicDrift.Proofs.Moments6

variable {d : ℕ}

namespace Env

variable {E : Env d} {C : Choice d} {R : Root d}

theorem qpt_len_dense {U : LCube d} {inc : Finset (Vec d)} {a : Fin 2} (hD : E.Dense U)
    (hlen : 1 ≤ (E.legs U inc a).len) :
    E.qpt C U inc a (E.legs U inc a).len = C.pc U inc := by
  classical
  unfold qpt
  rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hD⟩]

theorem pp_zero (inc : Finset (Vec d)) : E.pp inc 0 = E.loPt inc := rfl

theorem pp_one (inc : Finset (Vec d)) : E.pp inc 1 = E.hiPt inc := rfl

/-- The values of `f` along a leg are covered by the intervals of the children. -/
theorem leg_chain (hR : RootOK E R) {i : ℕ} (hi : i < R.I)
    {U : LCube d} (hU : U ∈ E.Q C R (i + 1)) (a : Fin 2)
    (hlen : 1 ≤ (E.legs U (E.inc C R (i + 1) U) a).len) :
    Set.uIcc (E.f (E.pp (E.inc C R (i + 1) U) a))
        (E.f (E.qpt C U (E.inc C R (i + 1) U) a (E.legs U (E.inc C R (i + 1) U) a).len)) ⊆
      ⋃ v ∈ E.children C R i U, Icc (E.lowv C R v) (E.upv C R v) := by
  have hlev := (cube_n_facts hR (by omega : 1 ≤ i + 1) (by omega) hU).1
  have hmem : ∀ m < (E.legs U (E.inc C R (i + 1) U) a).len,
      (E.fr.cellCube i ((E.legs U (E.inc C R (i + 1) U) a).cell m)) ∈
        E.children C R i U ∧
      E.f (E.qpt C U (E.inc C R (i + 1) U) a m) ∈ Icc
        (E.lowv C R (E.fr.cellCube i ((E.legs U (E.inc C R (i + 1) U) a).cell m)))
        (E.upv C R (E.fr.cellCube i ((E.legs U (E.inc C R (i + 1) U) a).cell m))) ∧
      E.f (E.qpt C U (E.inc C R (i + 1) U) a (m + 1)) ∈ Icc
        (E.lowv C R (E.fr.cellCube i ((E.legs U (E.inc C R (i + 1) U) a).cell m)))
        (E.upv C R (E.fr.cellCube i ((E.legs U (E.inc C R (i + 1) U) a).cell m))) := by
    intro m hm
    have hrecv : ∀ x, (x = E.qpt C U (E.inc C R (i + 1) U) a m ∨
        x = E.qpt C U (E.inc C R (i + 1) U) a (m + 1)) →
        (E.fr.cellCube i ((E.legs U (E.inc C R (i + 1) U) a).cell m), x) ∈
          E.recv C U (E.inc C R (i + 1) U) := by
      intro x hx
      rw [mem_recv]
      exact ⟨a, m, hm, by rw [hlev, Nat.add_sub_cancel], hx⟩
    have hv : E.fr.cellCube i ((E.legs U (E.inc C R (i + 1) U) a).cell m) ∈ E.children C R i U :=
      mem_children.mpr ⟨_, hrecv _ (Or.inl rfl)⟩
    have hvQ := children_subset hi hU hv
    refine ⟨hv, ?_, ?_⟩
    · refine lowv_le hR hi.le hvQ ?_
      rw [mem_inc_pred hi]
      exact ⟨U, hU, hrecv _ (Or.inl rfl)⟩
    · refine lowv_le hR hi.le hvQ ?_
      rw [mem_inc_pred hi]
      exact ⟨U, hU, hrecv _ (Or.inr rfl)⟩
  have hch := uIcc_subset_chain (fun m => E.f (E.qpt C U (E.inc C R (i + 1) U) a m))
    (fun m => E.lowv C R (E.fr.cellCube i ((E.legs U (E.inc C R (i + 1) U) a).cell m)))
    (fun m => E.upv C R (E.fr.cellCube i ((E.legs U (E.inc C R (i + 1) U) a).cell m)))
    (E.legs U (E.inc C R (i + 1) U) a).len hlen
    (fun m hm => ⟨(hmem m hm).2.1, (hmem m hm).2.2⟩)
  rw [show E.f (E.qpt C U (E.inc C R (i + 1) U) a 0) = E.f (E.pp (E.inc C R (i + 1) U) a) by
    rw [qpt_zero]] at hch
  refine hch.trans ?_
  intro z hz
  obtain ⟨m, hm, hzm⟩ := Set.mem_iUnion₂.mp hz
  exact Set.mem_iUnion₂.mpr ⟨_, (hmem m (Finset.mem_range.mp hm)).1, hzm⟩

/-- **The cover step** (Section 14). -/
theorem cover_step (hR : RootOK E R) (hA : Admissible E C R) (hf : Continuous E.f) {i : ℕ}
    (hi : i < R.I) {U : LCube d} (hU : U ∈ E.Q C R (i + 1))
    (hne : E.lowv C R U ≠ E.upv C R U) :
    Icc (E.lowv C R U) (E.upv C R U) ⊆
      (if U ∈ E.sparseQ C R (i + 1) then
          Icc (sInf (E.f '' E.oscSet U)) (sSup (E.f '' E.oscSet U)) else ∅) ∪
        ⋃ v ∈ E.children C R i U, Icc (E.lowv C R v) (E.upv C R v) := by
  classical
  obtain ⟨hlev, hodd, h20⟩ := cube_n_facts hR (by omega : 1 ≤ i + 1) (by omega) hU
  have hlo : E.lowv C R U = E.f (E.loPt (E.inc C R (i + 1) U)) := by
    unfold lowv; rw [hlev]
  have hup : E.upv C R U = E.f (E.hiPt (E.inc C R (i + 1) U)) := by
    unfold upv; rw [hlev]
  have hus : E.useful (E.inc C R (i + 1) U) := by
    rw [hlo, hup] at hne; exact hne
  have hle : E.f (E.loPt (E.inc C R (i + 1) U)) ≤ E.f (E.hiPt (E.inc C R (i + 1) U)) := by
    rw [← hlo, ← hup]; exact lowv_le_upv hR (by omega) hU
  have hrange : Icc (E.lowv C R U) (E.upv C R U) =
      Set.uIcc (E.f (E.pp (E.inc C R (i + 1) U) 0)) (E.f (E.pp (E.inc C R (i + 1) U) 1)) := by
    rw [pp_zero, pp_one, Set.uIcc_of_le hle, hlo, hup]
  rw [hrange]
  set W := ⋃ v ∈ E.children C R i U, Icc (E.lowv C R v) (E.upv C R v) with hW
  by_cases hD : E.Dense U
  · have hnot : U ∉ E.sparseQ C R (i + 1) := fun h => (mem_sparseQ.mp h).2 hD
    rw [ite_eq_right hnot]
    have hlen : ∀ a : Fin 2, 1 ≤ (E.legs U (E.inc C R (i + 1) U) a).len := by
      intro a
      rw [legs_eq hus, leg_dense hD]
      simp
    have h0 := leg_chain hR hi hU 0 (hlen 0)
    have h1 := leg_chain hR hi hU 1 (hlen 1)
    rw [qpt_len_dense hD (hlen 0)] at h0
    rw [qpt_len_dense hD (hlen 1)] at h1
    intro z hz
    have hz' := Set.uIcc_subset_uIcc_union_uIcc
      (b := E.f (C.pc U (E.inc C R (i + 1) U))) hz
    rw [Set.uIcc_comm (E.f (C.pc U (E.inc C R (i + 1) U)))] at hz'
    exact Or.inr (hz'.elim (fun h => h0 h) (fun h => h1 h))
  · have hsp : U ∈ E.sparseQ C R (i + 1) := mem_sparseQ.mpr ⟨hU, hD⟩
    rw [ite_eq_left hsp]
    have hos : E.oscSet U = E.goodSet U := oscSet_of_lev_ne (by rw [hlev]; omega)
    set A := Icc (sInf (E.f '' E.oscSet U)) (sSup (E.f '' E.oscSet U)) with hA'
    have hgood : ∀ a : Fin 2, ∃ g ∈ E.goodSet U,
        Set.uIcc (E.f (E.pp (E.inc C R (i + 1) U) a)) (E.f g) ⊆ A ∪ W := by
      intro a
      by_cases h0 : (E.legs U (E.inc C R (i + 1) U) a).len = 0
      · have hp := pp_mem_good_of_len_zero hR hi hU hD hus a h0
        refine ⟨_, hp, ?_⟩
        rw [Set.uIcc_self]
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz
        exact Or.inl (E.mem_Icc_osc hf (by rw [hos]; exact hp))
      · have hlen : 1 ≤ (E.legs U (E.inc C R (i + 1) U) a).len := Nat.pos_of_ne_zero h0
        exact ⟨_, qpt_len_mem_good hR hA hi hU hD a hlen,
          (leg_chain hR hi hU a hlen).trans Set.subset_union_right⟩
    obtain ⟨g0, hg0, hs0⟩ := hgood 0
    obtain ⟨g1, hg1, hs1⟩ := hgood 1
    have hA0 : E.f g0 ∈ A := E.mem_Icc_osc hf (by rw [hos]; exact hg0)
    have hA1 : E.f g1 ∈ A := E.mem_Icc_osc hf (by rw [hos]; exact hg1)
    intro z hz
    have hz1 := Set.uIcc_subset_uIcc_union_uIcc (b := E.f g0) hz
    rcases hz1 with hz1 | hz2
    · exact hs0 hz1
    · have hz3 := Set.uIcc_subset_uIcc_union_uIcc (b := E.f g1) hz2
      rcases hz3 with hz3 | hz4
      · exact Or.inl (Set.uIcc_subset_Icc hA0 hA1 hz3)
      · rw [Set.uIcc_comm] at hz4
        exact hs1 hz4

/-- **Cover** (`e.mom.cover`, Section 14). -/
theorem cover_bound (hR : RootOK E R) (hA : Admissible E C R) (hf : Continuous E.f) :
    |E.f R.pobs - E.f R.xA| ≤
      (∑ i ∈ range R.I, ∑ U ∈ E.sparseQ C R (i + 1), E.osc (E.goodSet U)) +
        ∑ u ∈ E.Q C R 0, E.osc (E.fr.scaled (13 / 5) u) := by
  classical
  have hmain := comparison_cover (U := LCube d) R.I (E.Q C R) (E.sparseQ C R) (E.children C R)
    (E.lowv C R) (E.upv C R) (fun u => sInf (E.f '' E.oscSet u)) (fun u => sSup (E.f '' E.oscSet u))
    R.top (E.f R.xA) (E.f R.pobs) (by rw [Q_top]; simp)
    (by
      have htop : R.top ∈ E.Q C R R.I := by rw [Q_top]; simp
      exact lowv_le hR le_rfl htop (by rw [inc_top]; simp))
    (by
      have htop : R.top ∈ E.Q C R R.I := by rw [Q_top]; simp
      exact lowv_le hR le_rfl htop (by rw [inc_top]; simp))
    (fun i u _ => E.inf_le_sup hf u)
    (by
      intro u hu
      have hlev := (cube_lev_n hR (Nat.zero_le _) hu).1
      have hos : E.oscSet u = E.fr.scaled (13 / 5) u := by
        unfold oscSet; rw [ite_eq_left hlev]
      obtain ⟨hlo, hhi⟩ : E.loPt (E.inc C R 0 u) ∈ E.oscSet u ∧ E.hiPt (E.inc C R 0 u) ∈ E.oscSet u := by
        have hne := inc_nonempty (Nat.zero_le R.I) hu
        rw [hos]
        exact ⟨E.fr.mem_scaled_mono (by norm_num) (inc_mem_scaled hR hA (Nat.zero_le _) hu (loPt_mem hne)),
          E.fr.mem_scaled_mono (by norm_num) (inc_mem_scaled hR hA (Nat.zero_le _) hu (hiPt_mem hne))⟩
      have h1 := E.mem_Icc_osc hf hlo
      have h2 := E.mem_Icc_osc hf hhi
      have hl : E.lowv C R u = E.f (E.loPt (E.inc C R 0 u)) := by unfold lowv; rw [hlev]
      have hh : E.upv C R u = E.f (E.hiPt (E.inc C R 0 u)) := by unfold upv; rw [hlev]
      rw [hl, hh]
      exact Set.Icc_subset_Icc h1.1 h2.2)
    (fun i hi u hu => children_subset hi hu)
    (fun i hi u hu hne => cover_step hR hA hf hi hu hne)
  refine hmain.trans (le_of_eq ?_)
  congr 1
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun u hu => ?_
    have hlev := (cube_lev_n hR (by have := Finset.mem_range.mp hi; omega)
      ((mem_sparseQ.mp hu).1)).1
    unfold osc
    rw [oscSet_of_lev_ne (by rw [hlev]; omega)]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hlev := (cube_lev_n hR (Nat.zero_le _) hu).1
    unfold osc
    have hos : E.oscSet u = E.fr.scaled (13 / 5) u := by
      unfold oscSet; rw [ite_eq_left hlev]
    rw [hos]

end Env

end IsotropicDrift.Proofs.Moments6

end
