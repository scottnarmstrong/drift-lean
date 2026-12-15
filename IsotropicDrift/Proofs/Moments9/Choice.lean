/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments9.Region
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The choice of the new points (Section 14)

"The first cell of a leg receives `p`; consecutive cells `u, u'` of a leg receive a common
*transition point* in `u' ∩ 2.4u`; and the last cell `u` of a leg receives a common point of `y`,
chosen once, if `U` is dense, and a *terminal point* in `e ∩ 2.4u` if `U` is sparse. Every new point
is taken in `Ω_h`, different from `x_A` and `p_obs`, and in `G_u` for each sparse child `u`
receiving it."

`Mom9Spec` is this list of requirements for one point. `mom9Choice` chooses, for every cube,
incoming set and position, a point with these properties when there is one, and
`mom9_admissible` proves that the choice is `Admissible`, from the volume bound at the levels below
`I` (`Mom9Volume`) and the nesting `Ω_{k'} ⊆ Ω_k`.
-/

public section

open MeasureTheory Set Finset PDE IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Proofs.Moments6

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ}

/-- The requirements on a new point in the later cell `jL`, within `2.4` of the earlier cell `jE`,
both of level `h`. -/
@[expose] def Mom9Spec (E : Env d) (R : Root d) (h : ℕ) (jE jL : Fin d → ℤ) (x : Vec d) : Prop :=
  x ∈ momCell (E.fr.r h) jL ∧ x ∈ E.fr.scaled (12 / 5) (E.fr.cellCube h jE) ∧ x ∈ E.Ω h ∧
    x ≠ R.xA ∧ x ≠ R.pobs ∧
    ∀ i : Fin d → ℤ, i = jE ∨ i = jL → 1 ≤ h → ¬E.Dense (E.fr.cellCube h i) →
      x ∈ E.goodSet (E.fr.cellCube h i)

/-- Such a point exists for neighbouring cells. -/
theorem mom9_exists_spec (E : Env d) (R : Root d) (hd : 0 < d) {h : ℕ} (hvol : Mom9Volume E h)
    (hΩ : Antitone E.Ω) {jE jL : Fin d → ℤ} (hnear : Mom9Near jE jL) :
    ∃ x, Mom9Spec E R h jE jL x := by
  classical
  obtain ⟨x, h1, h2, h3, h4, h5⟩ :=
    mom9_exists_point E hd hvol hΩ jE jL hnear {R.xA, R.pobs}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h4
  exact ⟨x, h1, h2, h3, h4.1, h4.2, h5⟩

/-- The later cell of the point at position `k` of the leg `a`: the cell `k` of the leg, or the end
cell `e` at `k = len`. -/
@[expose] noncomputable def mom9Later (E : Env d) (U : LCube d) (inc : Finset (Vec d)) (a : Fin 2)
    (k : ℕ) : Fin d → ℤ :=
  if k < (E.legs U inc a).len then (E.legs U inc a).cell k
  else E.legEnd U (E.pp inc a) (E.tgt U inc)

open Classical in
/-- The chosen points. -/
@[expose] noncomputable def mom9Choice (E : Env d) (R : Root d) : Choice d where
  pt U inc a k :=
    if h : ∃ x, Mom9Spec E R (U.lev - 1) ((E.legs U inc a).cell (k - 1))
        (mom9Later E U inc a k) x then h.choose else 0
  pc U inc :=
    if h : ∃ x, Mom9Spec E R (U.lev - 1) (E.tgt U inc) (E.tgt U inc) x then h.choose else 0

/-- The end of a nonempty leg of a dense cube is the target, and so is its last cell. -/
theorem mom9_dense_last {E : Env d} {U : LCube d} {inc : Finset (Vec d)} {a : Fin 2}
    (hD : E.Dense U) (hlen : 1 ≤ (E.legs U inc a).len) :
    (E.legs U inc a).cell ((E.legs U inc a).len - 1) = E.tgt U inc := by
  have hus := Env.useful_of_len_pos (by omega : 0 < (E.legs U inc a).len)
  rw [Env.legs_eq hus, Env.leg_dense hD]
  simp only [Nat.add_sub_cancel]
  exact walkCell_end _ _ le_rfl

/-- The last cell of a nonempty leg and its end cell `e` are neighbours or equal. -/
theorem mom9_near_legEnd {E : Env d} {U : LCube d} {inc : Finset (Vec d)} {a : Fin 2}
    (hlen : 1 ≤ (E.legs U inc a).len) :
    Mom9Near ((E.legs U inc a).cell ((E.legs U inc a).len - 1))
      (E.legEnd U (E.pp inc a) (E.tgt U inc)) := by
  classical
  by_cases hD : E.Dense U
  · rw [mom9_dense_last hD hlen, Env.legEnd_dense hD]
    exact mom9_near_refl _
  have hus := Env.useful_of_len_pos (by omega : 0 < (E.legs U inc a).len)
  rw [Env.legs_eq hus] at hlen ⊢
  by_cases hp : E.pp inc a ∈ E.goodSet U
  · rw [Env.leg_sparse_good hD hp] at hlen
    exact absurd hlen (by simp)
  rw [Env.leg_sparse_bad hD hp, Env.legEnd_sparse hD]
  simp only
  set w := walkCell (E.cellOf U (E.pp inc a)) (E.tgt U inc) with hw
  split_ifs with h0
  · have h1 : 1 ≤ E.runLen U w := by
      unfold Env.runLen
      rw [ite_eq_left h0]
      split_ifs with hex
      · convert (Nat.find_spec hex).1
      · exact le_rfl
    have h := mom9_walk_near (E.cellOf U (E.pp inc a)) (E.tgt U inc) (E.runLen U w - 1)
    rwa [Nat.sub_add_cancel h1] at h
  · have h1 : E.runLen U w = 1 := by
      unfold Env.runLen
      rw [ite_eq_right h0]
    rw [h1]
    exact mom9_near_refl _

/-- Neighbouring cells at every position of a leg. -/
theorem mom9_near_later {E : Env d} {U : LCube d} {inc : Finset (Vec d)} {a : Fin 2} {k : ℕ}
    (h1 : 1 ≤ k) (hk : k ≤ (E.legs U inc a).len) :
    Mom9Near ((E.legs U inc a).cell (k - 1)) (mom9Later E U inc a k) := by
  have hlen : 1 ≤ (E.legs U inc a).len := h1.trans hk
  unfold mom9Later
  split_ifs with hlt
  · have hus := Env.useful_of_len_pos (by omega : 0 < (E.legs U inc a).len)
    rw [Env.legs_eq hus, Env.leg_cell]
    have h := mom9_walk_near (E.cellOf U (E.pp inc a)) (E.tgt U inc) (k - 1)
    rwa [Nat.sub_add_cancel h1] at h
  · have : k = (E.legs U inc a).len := by omega
    subst this
    exact mom9_near_legEnd hlen

variable {E : Env d} {R : Root d}

/-- A transition or terminal point satisfies the requirements. -/
theorem mom9_pt_spec (hd : 0 < d) {U : LCube d} (hvol : Mom9Volume E (U.lev - 1))
    (hΩ : Antitone E.Ω) {inc : Finset (Vec d)} {a : Fin 2} {k : ℕ} (h1 : 1 ≤ k)
    (hk : k ≤ (E.legs U inc a).len) :
    Mom9Spec E R (U.lev - 1) ((E.legs U inc a).cell (k - 1)) (mom9Later E U inc a k)
      ((mom9Choice E R).pt U inc a k) := by
  classical
  have h := mom9_exists_spec E R hd hvol hΩ (mom9_near_later h1 hk)
  have e : (mom9Choice E R).pt U inc a k = h.choose := dite_eq_left h
  rw [e]
  exact h.choose_spec

/-- The common point of a dense target satisfies the requirements. -/
theorem mom9_pc_spec (hd : 0 < d) {U : LCube d} (hvol : Mom9Volume E (U.lev - 1))
    (hΩ : Antitone E.Ω) (inc : Finset (Vec d)) :
    Mom9Spec E R (U.lev - 1) (E.tgt U inc) (E.tgt U inc) ((mom9Choice E R).pc U inc) := by
  classical
  have h := mom9_exists_spec E R hd hvol hΩ (mom9_near_refl (E.tgt U inc))
  have e : (mom9Choice E R).pc U inc = h.choose := dite_eq_left h
  rw [e]
  exact h.choose_spec

/-- A new point of a leg is the chosen transition or terminal point, unless it is the common point
of a dense target. -/
theorem mom9_qpt_cases (C : Choice d) {U : LCube d} {inc : Finset (Vec d)} {a : Fin 2} {k : ℕ}
    (h1 : 1 ≤ k) :
    (k = (E.legs U inc a).len ∧ E.Dense U ∧ E.qpt C U inc a k = C.pc U inc) ∨
      (¬(k = (E.legs U inc a).len ∧ E.Dense U) ∧ E.qpt C U inc a k = C.pt U inc a k) := by
  classical
  have h0 : k ≠ 0 := by omega
  by_cases h : k = (E.legs U inc a).len ∧ E.Dense U
  · refine Or.inl ⟨h.1, h.2, ?_⟩
    unfold Env.qpt
    rw [ite_eq_right h0, ite_eq_left h]
  · refine Or.inr ⟨h, ?_⟩
    unfold Env.qpt
    rw [ite_eq_right h0, ite_eq_right h]

/-- A new point of a leg avoids `x_A`, `p_obs` and the complement of `Ω_h`. -/
theorem mom9_qpt_avoid (hd : 0 < d) {U : LCube d} (hvol : Mom9Volume E (U.lev - 1))
    (hΩ : Antitone E.Ω) {inc : Finset (Vec d)} {a : Fin 2} {k : ℕ} (h1 : 1 ≤ k)
    (hk : k ≤ (E.legs U inc a).len) :
    E.qpt (mom9Choice E R) U inc a k ∈ E.Ω (U.lev - 1) ∧
      E.qpt (mom9Choice E R) U inc a k ≠ R.xA ∧
      E.qpt (mom9Choice E R) U inc a k ≠ R.pobs := by
  rcases mom9_qpt_cases (E := E) (mom9Choice E R) (U := U) (inc := inc) (a := a) h1 with
    ⟨-, -, e⟩ | ⟨-, e⟩
  · rw [e]
    obtain ⟨-, -, h3, h4, h5, -⟩ := mom9_pc_spec (R := R) hd hvol hΩ inc
    exact ⟨h3, h4, h5⟩
  · rw [e]
    obtain ⟨-, -, h3, h4, h5, -⟩ := mom9_pt_spec (R := R) hd hvol hΩ h1 hk
    exact ⟨h3, h4, h5⟩

/-- A new point lies in `G_u` for each sparse child `u` receiving it. -/
theorem mom9_qpt_good (hd : 0 < d) {U : LCube d} (hvol : Mom9Volume E (U.lev - 1))
    (hΩ : Antitone E.Ω) {inc : Finset (Vec d)} {a : Fin 2} {k m : ℕ} (h1 : 1 ≤ k)
    (hk : k ≤ (E.legs U inc a).len) (hm : m + 1 = k ∨ m = k)
    (hmlen : m < (E.legs U inc a).len) (hh : 1 ≤ U.lev - 1)
    (hD : ¬E.Dense (E.fr.cellCube (U.lev - 1) ((E.legs U inc a).cell m))) :
    E.qpt (mom9Choice E R) U inc a k ∈
      E.goodSet (E.fr.cellCube (U.lev - 1) ((E.legs U inc a).cell m)) := by
  rcases mom9_qpt_cases (E := E) (mom9Choice E R) (U := U) (inc := inc) (a := a) h1 with
    ⟨hkl, hDU, e⟩ | ⟨-, e⟩
  · have hm' : m = (E.legs U inc a).len - 1 := by omega
    have hcell : (E.legs U inc a).cell m = E.tgt U inc := by
      rw [hm']
      exact mom9_dense_last hDU (h1.trans hk)
    rw [e]
    obtain ⟨-, -, -, -, -, h6⟩ := mom9_pc_spec (R := R) hd hvol hΩ inc
    rw [hcell] at hD ⊢
    exact h6 _ (Or.inl rfl) hh hD
  · rw [e]
    obtain ⟨-, -, -, -, -, h6⟩ := mom9_pt_spec (R := R) hd hvol hΩ h1 hk
    refine h6 _ ?_ hh hD
    rcases hm with hm | hm
    · exact Or.inl (by rw [show m = k - 1 by omega])
    · refine Or.inr ?_
      subst hm
      unfold mom9Later
      rw [ite_eq_left hmlen]

/-- **The new points of the tree exist** (Section 14): the chosen points are
admissible. -/
theorem mom9_admissible (hR : RootOK E R) (hvol : ∀ h < R.I, Mom9Volume E h)
    (hΩ : Antitone E.Ω) : Admissible E (mom9Choice E R) R := by
  have hd : 0 < d := hR.one_le_d
  have hlev : ∀ i, 1 ≤ i → i ≤ R.I → ∀ U ∈ E.Q (mom9Choice E R) R i,
      U.lev = i ∧ Mom9Volume E (U.lev - 1) := by
    intro i h1 hi U hU
    have h := (Env.cube_lev_n hR hi hU).1
    exact ⟨h, hvol _ (by omega)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1 hi U hU a k hk1 hk
    obtain ⟨hl, hv⟩ := hlev i h1 hi U hU
    rcases mom9_qpt_cases (E := E) (mom9Choice E R) (U := U)
        (inc := E.inc (mom9Choice E R) R i U) (a := a) hk1 with ⟨h, -, -⟩ | ⟨-, e⟩
    · omega
    obtain ⟨s1, s2, -⟩ := mom9_pt_spec (R := R) hd hv hΩ hk1 hk.le
    have eL : mom9Later E U (E.inc (mom9Choice E R) R i U) a k =
        (E.legs U (E.inc (mom9Choice E R) R i U) a).cell k := ite_eq_left hk
    rw [e]
    rw [eL, hl] at s1
    rw [hl] at s2
    refine ⟨?_, ?_⟩
    · rw [hl]
      exact s1
    · exact s2
  · intro i h1 hi U hU hD a hlen
    obtain ⟨hl, hv⟩ := hlev i h1 hi U hU
    rcases mom9_qpt_cases (E := E) (mom9Choice E R) (U := U)
        (inc := E.inc (mom9Choice E R) R i U) (a := a) hlen with ⟨-, -, e⟩ | ⟨h, -⟩
    swap
    · exact absurd ⟨rfl, hD⟩ h
    rw [e, mom9_dense_last hD hlen]
    exact (mom9_pc_spec (R := R) hd hv hΩ _).1
  · intro i h1 hi U hU hD a hlen
    obtain ⟨hl, hv⟩ := hlev i h1 hi U hU
    rcases mom9_qpt_cases (E := E) (mom9Choice E R) (U := U)
        (inc := E.inc (mom9Choice E R) R i U) (a := a) hlen with ⟨-, hDU, -⟩ | ⟨-, e⟩
    · exact absurd hDU hD
    obtain ⟨s1, s2, -⟩ := mom9_pt_spec (R := R) hd hv hΩ hlen le_rfl
    have eL : mom9Later E U (E.inc (mom9Choice E R) R i U) a
        (E.legs U (E.inc (mom9Choice E R) R i U) a).len =
        E.legEnd U (E.pp (E.inc (mom9Choice E R) R i U) a)
          (E.tgt U (E.inc (mom9Choice E R) R i U)) := ite_eq_right (lt_irrefl _)
    rw [e]
    rw [eL] at s1
    rw [hl] at s1 s2
    refine ⟨?_, ?_⟩
    · rw [hl]
      exact s1
    · exact s2
  · intro i h1 hi U hU a k hk1 hk
    obtain ⟨hl, hv⟩ := hlev i h1 hi U hU
    have h := (mom9_qpt_avoid (R := R) hd hv hΩ hk1 hk).1
    rwa [hl] at h
  · intro i h1 hi U hU a k hk1 hk
    obtain ⟨-, hv⟩ := hlev i h1 hi U hU
    exact (mom9_qpt_avoid (R := R) hd hv hΩ hk1 hk).2.1
  · intro i h1 hi U hU a k hk1 hk
    obtain ⟨-, hv⟩ := hlev i h1 hi U hU
    exact (mom9_qpt_avoid (R := R) hd hv hΩ hk1 hk).2.2
  · intro i h1 hi U hU a k hk1 hk m hm hmlen hh hD
    obtain ⟨hl, hv⟩ := hlev i h1 hi U hU
    have h := mom9_qpt_good (R := R) hd hv hΩ hk1 hk hm hmlen (by omega : 1 ≤ U.lev - 1)
      (by rwa [hl])
    rwa [hl] at h

end IsotropicDrift.Proofs.Moments9

end
