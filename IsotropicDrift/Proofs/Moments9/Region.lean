/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments6.CostInst
public import IsotropicDrift.Proofs.Moments9.Slab
import IsotropicDrift.Foundations.GeomTopo.BoxProps
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The choice regions of the new points (Section 14)

"Every new point is taken in `Ω_h`, different from `x_A` and `p_obs`, and in `G_u` for each sparse
child `u` receiving it. This is possible: each choice region contains a ball of radius `.35 r`,
which loses at most `10^{-3}` of its volume to `Ĥ_h` by the volume bound, and less than `.05` to
the fills of each of the at most two sparse children `u` receiving the point, which lie by (b) in
slabs `π₁⁻¹(π₁ Σ₀(u))` of total width `1.5 m(u) r_{h-1} ≤ .015 r_h/√d`."

* `Mom9Volume E k`: the *volume bound* of Section 14 at the level `k` (a property of `E.Ω k`);
* `mom9_hull_slab`: the fills `H_v` of a sparse cell `v` of level `h ≥ 1` lie in a slab of total
  width `.015 r_h/√d`;
* `mom9_exists_point`: for two neighbouring cells `j` (earlier) and `j'` (later) of level `h` and a
  finite set `S`, there is a point of `j' ∩ 2.4 j` in `Ω_h`, outside `S`, in `G_v` for each sparse
  `v ∈ {j, j'}` (when `h ≥ 1`).
-/

public section

open MeasureTheory Set Finset PDE IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Proofs.Moments6
open scoped ENNReal

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ}

/-- The volume bound at the level `k` (Section 14): every Euclidean ball of radius
`s ∈ [r_k/4, r_k]` loses at most `10^{-3}` of its volume outside `Ω_k`. -/
@[expose] def Mom9Volume (E : Env d) (k : ℕ) : Prop :=
  ∀ (y : Vec d) (s : ℝ), E.fr.r k / 4 ≤ s → s ≤ E.fr.r k →
    volume (eBall y s \ E.Ω k) ≤ ENNReal.ofReal (1 / 10 ^ 3) * volume (eBall y s)

/-- The cells `j, j'` of one level are neighbours or equal: `|j - j'|_∞ ≤ 1`. -/
@[expose] def Mom9Near (j j' : Fin d → ℤ) : Prop := ∀ k, |j k - j' k| ≤ 1

theorem mom9_near_refl (j : Fin d → ℤ) : Mom9Near j j := fun k => by simp

/-- Consecutive cells of a walk are neighbours. -/
theorem mom9_walk_near (a y : Fin d → ℤ) (m : ℕ) :
    Mom9Near (walkCell a y m) (walkCell a y (m + 1)) := by
  intro k
  rcases lt_or_ge m (walkLen a y) with hm | hm
  · obtain ⟨l, -, h1, h2⟩ := walkCnt_step a y hm
    have hc : walkCnt a y (m + 1) k = walkCnt a y m k ∨
        walkCnt a y (m + 1) k = walkCnt a y m k + 1 := by
      by_cases hk : k = l
      · subst hk; exact Or.inr h1
      · exact Or.inl (h2 k hk)
    have hs : |Int.sign (y k - a k)| ≤ 1 := by
      rcases lt_trichotomy (y k - a k) 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; decide
      · rw [h]; decide
      · rw [Int.sign_eq_one_of_pos h]; decide
    rcases hc with hc | hc
    · simp [walkCell, hc]
    · have e : walkCell a y m k - walkCell a y (m + 1) k = -Int.sign (y k - a k) := by
        simp only [walkCell, hc]
        push_cast
        ring
      rw [e, abs_neg]
      exact hs
  · rw [walkCell_end a y hm, walkCell_end a y (by omega : walkLen a y ≤ m + 1)]
    simp

/-- The first-coordinate projections of the hulls of the fills of the cube `v`. -/
@[expose] noncomputable def mom9SlabSet (E : Env d) (v : LCube d) (k : Fin d) : Set ℝ :=
  ⋃ G ∈ E.groups v, Icc (boxLo (E.fr.u v.lev) (E.center v) G k)
    (boxHi (E.fr.u v.lev) (E.center v) G k)

theorem mom9_measurableSet_slab (E : Env d) (v : LCube d) (k : Fin d) :
    MeasurableSet (mom9SlabSet E v k) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

/-- `H_v` lies in the slab `π_k⁻¹(slab)`. -/
theorem mom9_hull_subset_slab (E : Env d) (v : LCube d) (k : Fin d) :
    E.hullSet v ⊆ {x | x k ∈ mom9SlabSet E v k} := by
  intro x hx
  obtain ⟨G, hG, hxG⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨G, hG, hxG.1 k, hxG.2 k⟩

/-- The total width of the slab is at most `1.5 m(v) u_v`. -/
theorem mom9_volume_slab_le (E : Env d) (v : LCube d) (k : Fin d) :
    volume (mom9SlabSet E v k) ≤ ENNReal.ofReal (3 * E.fr.u v.lev / 2 * E.m v) := by
  have hu := E.fr.u_pos v.lev
  have hbox := E.isBoxHulls_groups v
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h1 : ∀ G ∈ E.groups v, volume (Icc (boxLo (E.fr.u v.lev) (E.center v) G k)
      (boxHi (E.fr.u v.lev) (E.center v) G k)) ≤
      ENNReal.ofReal (3 * E.fr.u v.lev / 2 * G.card) := by
    intro G hG
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (hbox.side_le G hG k)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun G _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast hbox.sum_card_le

/-- **The slabs of a sparse child** (Section 14): for a sparse cell `v` of level
`h ≥ 1`, `1.5 m(v) r_{h-1} ≤ .015 r_h/√d`. -/
theorem mom9_sparse_width (E : Env d) (hd : 0 < d) {h : ℕ} (hh : 1 ≤ h) (j : Fin d → ℤ)
    (hD : ¬E.Dense (E.fr.cellCube h j)) :
    3 * E.fr.u (E.fr.cellCube h j).lev / 2 * E.m (E.fr.cellCube h j) ≤
      3 / 200 * E.fr.r h / Real.sqrt d := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hv : E.fr.cellCube (h' + 1) j =
      ⟨h' + 1, fun k => (E.fr.L h' : ℤ) * j k, E.fr.L h'⟩ := E.fr.cellCube_succ h' j
  have hm : (E.m (E.fr.cellCube (h' + 1) j) : ℝ) ≤ (E.fr.L h' : ℝ) / (100 * Real.sqrt d) := by
    have h := not_lt.mp hD
    have hn : (E.fr.cellCube (h' + 1) j).n = E.fr.L h' := by rw [hv]
    rwa [hn] at h
  have hu : E.fr.u (E.fr.cellCube (h' + 1) j).lev = E.fr.r h' := by
    rw [hv]
    exact E.fr.u_succ h'
  have hr := E.fr.r_pos h'
  have h1 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 3 * E.fr.r h' / 2 by positivity)
  rw [hu]
  refine h1.trans (le_of_eq ?_)
  rw [E.fr.r_succ h']
  field_simp
  ring

/-- The part of a ball of radius `.35 r_h` lost to the fills of a sparse cell of level `h`. -/
theorem mom9_volume_ball_hull (E : Env d) (hd : 0 < d) {h : ℕ} (hh : 1 ≤ h) (j : Fin d → ℤ)
    (hD : ¬E.Dense (E.fr.cellCube h j)) (y : Vec d) :
    volume (eBall y (7 / 20 * E.fr.r h) ∩
        {x | x ⟨0, hd⟩ ∈ mom9SlabSet E (E.fr.cellCube h j) ⟨0, hd⟩}) ≤
      ENNReal.ofReal (1 / 20) * volume (eBall y (7 / 20 * E.fr.r h)) := by
  have hr := E.fr.r_pos h
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hw : volume (mom9SlabSet E (E.fr.cellCube h j) ⟨0, hd⟩) ≤
      ENNReal.ofReal (3 / 200 * E.fr.r h / Real.sqrt d) :=
    (mom9_volume_slab_le E _ _).trans
      (ENNReal.ofReal_le_ofReal (mom9_sparse_width E hd hh j hD))
  refine (mom9_volume_ball_slab hd y (by positivity) _ (mom9_measurableSet_slab E _ _) hw
    (by positivity)).trans ?_
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have e : 3 / 200 * E.fr.r h / Real.sqrt d * Real.sqrt d / (6 / 5 * (7 / 20 * E.fr.r h)) =
      1 / 28 := by
    field_simp
    ring
  rw [e]
  norm_num

/-- A ball is not covered by sets losing less than all of its volume. -/
private theorem mom9_exists_avoid {y : Vec d} {s : ℝ} (hs : 0 < s) (B₁ B₂ B₃ B₄ : Set (Vec d))
    (h1 : volume (eBall y s ∩ B₁) ≤ ENNReal.ofReal (1 / 10 ^ 3) * volume (eBall y s))
    (h2 : volume (eBall y s ∩ B₂) ≤ ENNReal.ofReal (1 / 20) * volume (eBall y s))
    (h3 : volume (eBall y s ∩ B₃) ≤ ENNReal.ofReal (1 / 20) * volume (eBall y s))
    (h4 : volume B₄ = 0) :
    ∃ x ∈ eBall y s, x ∉ B₁ ∧ x ∉ B₂ ∧ x ∉ B₃ ∧ x ∉ B₄ := by
  by_contra hne
  have hsub : eBall y s ⊆ eBall y s ∩ B₁ ∪ eBall y s ∩ B₂ ∪ eBall y s ∩ B₃ ∪ B₄ := by
    intro x hx
    by_contra hx'
    simp only [Set.mem_union, Set.mem_inter_iff, not_or, not_and] at hx'
    exact hne ⟨x, hx, hx'.1.1.1 hx, hx'.1.1.2 hx, hx'.1.2 hx, hx'.2⟩
  obtain ⟨hpos, htop⟩ := mom9_volume_eBall_pos_lt_top y hs
  set V := volume (eBall y s) with hV
  have hle : V ≤ ENNReal.ofReal (1 / 10 ^ 3 + 1 / 20 + 1 / 20) * V := by
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans ?_
    rw [h4, add_zero]
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_add (by norm_num) (by norm_num), add_mul, add_mul]
  have hlt : ENNReal.ofReal (1 / 10 ^ 3 + 1 / 20 + 1 / 20) * V < 1 * V := by
    refine ENNReal.mul_lt_mul_left hpos.ne' htop.ne ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)
  rw [one_mul] at hlt
  exact absurd hle (not_le.mpr hlt)

/-- **The volume argument** (Section 14). `j` is the earlier and `j'` the later
cell of level `h`; `S` is a finite set to be avoided. -/
theorem mom9_exists_point (E : Env d) (hd : 0 < d) {h : ℕ} (hvol : Mom9Volume E h)
    (hΩ : Antitone E.Ω) (j j' : Fin d → ℤ) (hnear : Mom9Near j j') (S : Finset (Vec d)) :
    ∃ x : Vec d, x ∈ momCell (E.fr.r h) j' ∧
      x ∈ E.fr.scaled (12 / 5) (E.fr.cellCube h j) ∧ x ∈ E.Ω h ∧ x ∉ S ∧
      ∀ i : Fin d → ℤ, i = j ∨ i = j' → 1 ≤ h → ¬E.Dense (E.fr.cellCube h i) →
        x ∈ E.goodSet (E.fr.cellCube h i) := by
  classical
  have hr := E.fr.r_pos h
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set c : Vec d := fun k => E.fr.r h * ((j' k : ℝ) + 3 / 20 * ((j k : ℝ) - j' k)) with hc
  set s : ℝ := 7 / 20 * E.fr.r h with hs
  have hs0 : 0 < s := by positivity
  -- the slabs of the sparse receiving cells
  set bad : (Fin d → ℤ) → Set (Vec d) := fun i =>
    if 1 ≤ h ∧ ¬E.Dense (E.fr.cellCube h i) then
      {x | x ⟨0, hd⟩ ∈ mom9SlabSet E (E.fr.cellCube h i) ⟨0, hd⟩} else ∅ with hbad
  have hbadv : ∀ i, volume (eBall c s ∩ bad i) ≤ ENNReal.ofReal (1 / 20) * volume (eBall c s) := by
    intro i
    by_cases hi : 1 ≤ h ∧ ¬E.Dense (E.fr.cellCube h i)
    · have e : bad i = {x | x ⟨0, hd⟩ ∈ mom9SlabSet E (E.fr.cellCube h i) ⟨0, hd⟩} := ite_eq_left hi
      rw [e]
      exact mom9_volume_ball_hull E hd hi.1 i hi.2 c
    · have e : bad i = ∅ := ite_eq_right hi
      rw [e, Set.inter_empty, measure_empty]
      exact bot_le
  have hΩv : volume (eBall c s ∩ (E.Ω h)ᶜ) ≤
      ENNReal.ofReal (1 / 10 ^ 3) * volume (eBall c s) := by
    rw [← Set.sdiff_eq]
    exact hvol c s (by rw [hs]; linarith only [hr]) (by rw [hs]; linarith only [hr])
  obtain ⟨x, hxB, hxΩ, hx1, hx2, hxS⟩ := mom9_exists_avoid hs0 _ _ _ (S : Set (Vec d)) hΩv
    (hbadv j) (hbadv j') (S.finite_toSet.measure_zero volume)
  have hxc := fun k => abs_lt.mp (mom9_abs_sub_lt_of_mem_eBall hs0 hxB k)
  have hδ : ∀ k, -1 ≤ (j k : ℝ) - j' k ∧ (j k : ℝ) - j' k ≤ 1 := by
    intro k
    have h := abs_le.mp (hnear k)
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  -- the point lies in the later cell and within `2.4` of the earlier one
  have hcell : x ∈ momCell (E.fr.r h) j' := by
    rw [momCell_eq_pi hr]
    intro k _
    have h1 := (hxc k).1
    have h2 := (hxc k).2
    simp only [hc, hs] at h1 h2
    have d1 := mul_le_mul_of_nonneg_left (hδ k).1 hr.le
    have d2 := mul_le_mul_of_nonneg_left (hδ k).2 hr.le
    constructor <;> linarith only [h1, h2, d1, d2, hr]
  have hnearj : x ∈ E.fr.scaled (12 / 5) (E.fr.cellCube h j) := by
    intro k
    have hcx := E.fr.cx_cellCube h j k
    have hside := E.fr.side_cellCube h j
    unfold Frame.cx at hcx
    unfold Frame.side at hside
    rw [hcx, hside, abs_le]
    have h1 := (hxc k).1
    have h2 := (hxc k).2
    simp only [hc, hs] at h1 h2
    have d1 := mul_le_mul_of_nonneg_left (hδ k).1 hr.le
    have d2 := mul_le_mul_of_nonneg_left (hδ k).2 hr.le
    constructor <;> linarith only [h1, h2, d1, d2, hr]
  have hxΩ' : x ∈ E.Ω h := not_not.mp hxΩ
  refine ⟨x, hcell, hnearj, hxΩ', fun hm => hxS (Finset.mem_coe.mpr hm), fun i hi h1 hD => ?_⟩
  have hlev : (E.fr.cellCube h i).lev = h := Env.cellCube_lev E.fr h i
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases hi with rfl | rfl
    · exact E.fr.mem_scaled_mono (by norm_num) hnearj
    · exact E.fr.mem_scaled_of_mem_momCell hcell (by norm_num)
  · intro hH
    have hxs := mom9_hull_subset_slab E (E.fr.cellCube h i) ⟨0, hd⟩ hH
    have e : bad i = {x | x ⟨0, hd⟩ ∈ mom9SlabSet E (E.fr.cellCube h i) ⟨0, hd⟩} :=
      ite_eq_left ⟨h1, hD⟩
    rcases hi with rfl | rfl
    · exact hx1 (e ▸ hxs)
    · exact hx2 (e ▸ hxs)
  · rw [hlev]
    exact hΩ (Nat.sub_le h 1) hxΩ'

end IsotropicDrift.Proofs.Moments9

end
