/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomTopo.BoxMerge
public import IsotropicDrift.Foundations.GeomTopo.BoxChain
import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Properties (a)–(e) of the box hulls (Section 14)

Let `IsBoxHulls r c s 𝒢` (the partition of the marked cubes `1.5 q_i`, `i ∈ s`, into groups with
pairwise disjoint bounding boxes, `BoxMerge`). Properties used at Section 14 (Step 4):

* (a) `isConnected_frontier_boxHull`: "`∂Σ̂` is connected" (Section 14), for `d ≥ 2`.
* (b) `exists_image_subset_Icc_boxHull`, `volume_biUnion_image_boxHull_le`: for a 1-Lipschitz
  `φ` (the coordinate projections `π_k` and `x ↦ |x - x_U|_∞` of Section 14) the images
  of the boxes lie in intervals of total length at most `1.5 r m`, `m = |s|`; hence "`m ≤ …`
  coordinate values", "total length at most `1.5 m r`".
* (c) `three_quarter_le_dist_of_mem_frontier` and `quarter_le_dist_cell_of_mem_frontier`: the
  boundary of every box is at sup-distance `≥ .25 r` from every marked cell (a closed cube of side
  `r` about `c i`), also from those inside the box; `three_quarter_le_dist_of_not_mem` for the
  boxes versus the marked cubes not in the group.
* (d) `cube15_subset_boxHull_of_mem` (the hulls contain the marked cubes), `isCompact_boxHull`,
  `IsBoxHulls.disjoint_hulls`, `card_le_card`, `sum_card_le`.
* (e) `exists_stepChain_frontier_of_pos`, `exists_stepChain_frontier`, `sum_chain_length_le`: a
  chain of at most `3 d ⌈1.5 r/(2σ)⌉ |G|` steps of length `σ` (`39 d |G|` steps for `σ = .12 r`)
  in the boundary joins any two boundary points; summed over the groups, at most `39 d m`.
  Consecutive centres of a `σ`-chain have overlapping open balls of any radius `> σ/2`
  (`ball_inter_nonempty_of_dist_lt`). Note the boundary of a box is *not* covered by `O(m)` balls
  in dimension `d ≥ 3` (its area is `~ (r m)^{d-1}`); Section 14 only uses a chain joining the
  extrema of `log v`, which is what is proved.
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations

variable {ι : Type*} {d : ℕ} {r : ℝ} {c : ι → Vec d} {s : Finset ι} {Γ : Finset (Finset ι)} {G : Finset ι}

/-- Every box is compact (d). -/
theorem isCompact_boxHull (r : ℝ) (c : ι → Vec d) (G : Finset ι) : IsCompact (boxHull r c G) := isCompact_Icc

namespace IsBoxHulls

variable (h : IsBoxHulls r c s Γ)
include h

theorem sum_card_le : ∑ G ∈ Γ, G.card ≤ s.card := by
  classical
  have hd : ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y → Disjoint (id x) (id y) := fun x hx y hy hxy =>
    h.disjoint_groups hx hy hxy
  have e := Finset.card_biUnion hd
  simp only [id] at e
  rw [← e]
  refine Finset.card_le_card (Finset.biUnion_subset.mpr fun G hG => h.subset G hG)

theorem card_le_card : Γ.card ≤ s.card := by
  calc Γ.card = ∑ _G ∈ Γ, 1 := by simp
    _ ≤ ∑ G ∈ Γ, G.card := Finset.sum_le_sum fun G hG => Finset.card_pos.mpr (h.nonempty G hG)
    _ ≤ s.card := h.sum_card_le

theorem lo_le_hi (hr : 0 < r) (hG : G ∈ Γ) : boxLo r c G ≤ boxHi r c G := fun k => by
  linarith [boxHi_sub_boxLo_ge (r := r) (c := c) (h.nonempty G hG) k]

theorem lo_lt_hi (hr : 0 < r) (hG : G ∈ Γ) (k : Fin d) : boxLo r c G k < boxHi r c G k := by
  linarith [boxHi_sub_boxLo_ge (r := r) (c := c) (h.nonempty G hG) k]

/-- The hulls contain all marked cubes (d). -/
theorem exists_cube15_subset_boxHull {i : ι} (hi : i ∈ s) :
    ∃ G ∈ Γ, cube15 r (c i) ⊆ boxHull r c G := by
  obtain ⟨G, hG, hiG⟩ := h.cover i hi
  exact ⟨G, hG, cube15_subset_boxHull hiG⟩

/-- Sup-diameter of a box (b): at most `1.5 r |G|`. -/
theorem dist_le_of_mem_boxHull (hr : 0 < r) (hG : G ∈ Γ) {x y : Vec d}
    (hx : x ∈ boxHull r c G) (hy : y ∈ boxHull r c G) : dist x y ≤ 3 * r / 2 * G.card := by
  have h0 : 0 ≤ 3 * r / 2 * (G.card : ℝ) := by positivity
  rw [dist_pi_le_iff h0]
  intro k
  rw [Real.dist_eq, abs_le]
  have := h.side_le G hG k
  have := hx.1 k; have := hx.2 k; have := hy.1 k; have := hy.2 k
  constructor <;> linarith

/-- Property (b): the image of a box under a `1`-Lipschitz real function (a coordinate projection
`π_k`, or `x ↦ |x - x_U|_∞`) lies in an interval of length `1.5 r |G|`. -/
theorem exists_image_subset_Icc (hr : 0 < r) (hG : G ∈ Γ) {φ : Vec d → ℝ}
    (hφ : LipschitzWith 1 φ) :
    ∃ t, φ '' boxHull r c G ⊆ Icc t (t + 3 * r / 2 * G.card) := by
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_Icc (a := boxLo r c G) (b := boxHi r c G)).exists_isMinOn
    ⟨boxLo r c G, ⟨le_rfl, h.lo_le_hi hr hG⟩⟩ hφ.continuous.continuousOn
  refine ⟨φ x0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h1 : φ x0 ≤ φ y := hmin hy
  have h2 := hφ.dist_le_mul y x0
  have h3 := h.dist_le_of_mem_boxHull hr hG hy hx0
  rw [Real.dist_eq, abs_le] at h2
  simp only [NNReal.coe_one, one_mul] at h2
  refine ⟨h1, ?_⟩
  linarith [h2.2]

/-- Property (b), measure form: the images under a `1`-Lipschitz `φ` of all boxes together have
Lebesgue measure at most `1.5 r m`, `m` the number of marked cubes. In particular the images of
the boxes under `x ↦ |x - x_U|_∞` have total length at most `1.5 m r` (Section 14) and the coordinate
projections `π_k` take at most that total length (Section 14). -/
theorem volume_biUnion_image_le (hr : 0 < r) {φ : Vec d → ℝ} (hφ : LipschitzWith 1 φ) :
    MeasureTheory.volume (⋃ G ∈ Γ, φ '' boxHull r c G) ≤ ENNReal.ofReal (3 * r / 2 * s.card) := by
  classical
  choose! t ht using fun G (hG : G ∈ Γ) => h.exists_image_subset_Icc hr hG hφ
  calc MeasureTheory.volume (⋃ G ∈ Γ, φ '' boxHull r c G)
      ≤ ∑ G ∈ Γ, MeasureTheory.volume (φ '' boxHull r c G) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ G ∈ Γ, ENNReal.ofReal (3 * r / 2 * G.card) := by
        refine Finset.sum_le_sum fun G hG => ?_
        refine (MeasureTheory.measure_mono (ht G hG)).trans ?_
        rw [Real.volume_Icc]
        apply le_of_eq
        congr 1
        ring
    _ = ENNReal.ofReal (∑ G ∈ Γ, 3 * r / 2 * G.card) :=
        (ENNReal.ofReal_sum_of_nonneg fun G _ => by positivity).symm
    _ ≤ ENNReal.ofReal (3 * r / 2 * s.card) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.mul_sum]
        have : ((∑ G ∈ Γ, G.card : ℕ) : ℝ) ≤ s.card := by exact_mod_cast h.sum_card_le
        push_cast at this
        nlinarith

/-- Property (a): the boundary of every box hull is connected (`d ≥ 2`). -/
theorem isConnected_frontier_boxHull (hd : 2 ≤ d) (hr : 0 < r) (hG : G ∈ Γ) :
    IsConnected (frontier (boxHull r c G)) := by
  rw [boxHull, frontier_Icc_eq_boxBoundary]
  exact isConnected_boxBoundary hd (h.lo_lt_hi hr hG)

theorem three_quarter_le_dist_of_mem_frontier (hG : G ∈ Γ) {x : Vec d}
    (hx : x ∈ frontier (boxHull r c G)) {i : ι} (hi : i ∈ s) : 3 * r / 4 ≤ dist x (c i) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨G', hG', hiG'⟩ := h.cover i hi
  have hxb : x ∈ Metric.ball (c i) (3 * r / 4) := by
    rw [Metric.mem_ball]; exact hlt
  have hsub : Metric.ball (c i) (3 * r / 4) ⊆ boxHull r c G' :=
    Metric.ball_subset_closedBall.trans (cube15_subset_boxHull hiG')
  by_cases hGG : G' = G
  · subst hGG
    exact hx.2 (interior_maximal hsub Metric.isOpen_ball hxb)
  · have hxG : x ∈ boxHull r c G := by
      have := frontier_subset_closure hx
      rwa [boxHull, closure_Icc] at this
    exact Set.disjoint_left.mp (h.disjoint_hulls hG hG' (Ne.symm hGG)) hxG (hsub hxb)

/-- Property (c): a point of the boundary of a box is at sup-distance at least `.25 r` from every
marked cell `closedBall (c i) (r / 2)` of side `r` (Section 14, "(c)"), including the cells inside the
box. -/
theorem quarter_le_dist_cell_of_mem_frontier (hG : G ∈ Γ) {x : Vec d}
    (hx : x ∈ frontier (boxHull r c G)) {i : ι} (hi : i ∈ s) {y : Vec d}
    (hy : y ∈ Metric.closedBall (c i) (r / 2)) : r / 4 ≤ dist x y := by
  have h1 := h.three_quarter_le_dist_of_mem_frontier hG hx hi
  have h2 := Metric.mem_closedBall.mp hy
  have := dist_triangle x y (c i)
  linarith

/-- Property (c) for the box itself: a marked cube `i ∈ s` not in the group of `G` is at sup
distance at least `.75 r` of the centre from every point of the box. -/
theorem three_quarter_le_dist_of_not_mem (hG : G ∈ Γ) {x : Vec d} (hx : x ∈ boxHull r c G)
    {i : ι} (hi : i ∈ s) (hiG : i ∉ G) : 3 * r / 4 ≤ dist x (c i) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨G', hG', hiG'⟩ := h.cover i hi
  have hGG : G ≠ G' := fun e => hiG (e ▸ hiG')
  have hsub : Metric.ball (c i) (3 * r / 4) ⊆ boxHull r c G' :=
    Metric.ball_subset_closedBall.trans (cube15_subset_boxHull hiG')
  have hxb : x ∈ Metric.ball (c i) (3 * r / 4) := by
    rw [Metric.mem_ball]; exact hlt
  exact Set.disjoint_left.mp (h.disjoint_hulls hG hG' hGG) hx (hsub hxb)

/-- Property (e), general spacing: any two boundary points of the box of `G` are joined in the
boundary by a chain of at most `3 d ⌈3 r / (2 σ)⌉₊ |G|` steps of length at most `σ`. -/
theorem exists_stepChain_frontier_of_pos (hd : 2 ≤ d) (hr : 0 < r) (hG : G ∈ Γ) {σ : ℝ}
    (hσ : 0 < σ) {p q : Vec d} (hp : p ∈ frontier (boxHull r c G))
    (hq : q ∈ frontier (boxHull r c G)) :
    StepChain σ (frontier (boxHull r c G)) (3 * d * ⌈3 * r / (2 * σ)⌉₊ * G.card) p q := by
  rw [boxHull, frontier_Icc_eq_boxBoundary] at hp hq ⊢
  have h1 := exists_stepChain_boxBoundary hσ hd (fun k => (h.lo_lt_hi hr hG k).le)
    (fun k => h.side_le G hG k) hp hq
  have hc : ⌈(3 * r / 2 * (G.card : ℝ)) / σ⌉₊ ≤ ⌈3 * r / (2 * σ)⌉₊ * G.card := by
    rw [Nat.ceil_le]
    have e : (3 * r / 2 * (G.card : ℝ)) / σ = 3 * r / (2 * σ) * G.card := by
      field_simp
    rw [e]; push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  refine h1.mono hσ.le ?_
  calc 3 * d * ⌈(3 * r / 2 * (G.card : ℝ)) / σ⌉₊ ≤ 3 * d * (⌈3 * r / (2 * σ)⌉₊ * G.card) :=
        Nat.mul_le_mul_left _ hc
    _ = 3 * d * ⌈3 * r / (2 * σ)⌉₊ * G.card := by ring

/-- Property (e): chain of at most `39 d |G|` steps of length at most `.12 r` along the
boundary of the box of `G` between any two of its points (Section 14). -/
theorem exists_stepChain_frontier (hd : 2 ≤ d) (hr : 0 < r) (hG : G ∈ Γ) {p q : Vec d}
    (hp : p ∈ frontier (boxHull r c G)) (hq : q ∈ frontier (boxHull r c G)) :
    StepChain (3 * r / 25) (frontier (boxHull r c G)) (39 * d * G.card) p q := by
  rw [boxHull, frontier_Icc_eq_boxBoundary] at hp hq ⊢
  have hσ : 0 < 3 * r / 25 := by positivity
  have h1 := exists_stepChain_boxBoundary hσ hd (fun k => (h.lo_lt_hi hr hG k).le)
    (fun k => h.side_le G hG k) hp hq
  have hc : ⌈(3 * r / 2 * (G.card : ℝ)) / (3 * r / 25)⌉₊ ≤ 13 * G.card := by
    rw [Nat.ceil_le]
    have : (3 * r / 2 * (G.card : ℝ)) / (3 * r / 25) = 25 / 2 * G.card := by
      field_simp
    rw [this]; push_cast
    have : (0 : ℝ) ≤ G.card := Nat.cast_nonneg _
    linarith
  refine (h1.mono hσ.le ?_)
  calc 3 * d * ⌈(3 * r / 2 * (G.card : ℝ)) / (3 * r / 25)⌉₊ ≤ 3 * d * (13 * G.card) :=
        Nat.mul_le_mul_left _ hc
    _ = 39 * d * G.card := by ring

/-- Total number of balls over all groups: `∑_G 39 d |G| ≤ 39 d m`. -/
theorem sum_chain_length_le : ∑ G ∈ Γ, 39 * d * G.card ≤ 39 * d * s.card := by
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ h.sum_card_le

end IsBoxHulls

/-- The box of a group lies in a sup-ball if all its cubes do. -/
theorem boxHull_subset_closedBall (hr : 0 < r) {G : Finset ι} {x : Vec d} {ρ : ℝ}
    (hG : ∀ i ∈ G, dist (c i) x + 3 * r / 4 ≤ ρ) (hne : G.Nonempty) :
    boxHull r c G ⊆ Metric.closedBall x ρ := by
  intro y hy
  obtain ⟨i0, hi0⟩ := hne
  have hρ : 0 ≤ ρ := by linarith [hG i0 hi0, dist_nonneg (x := c i0) (y := x)]
  rw [Metric.mem_closedBall, dist_pi_le_iff hρ]
  intro k
  have hk : ∀ i ∈ G, |c i k - x k| + 3 * r / 4 ≤ ρ := fun i hi => by
    have := (dist_le_pi_dist (c i) x k)
    rw [Real.dist_eq] at this
    linarith [hG i hi]
  have hlo : x k - ρ ≤ boxLo r c G k := by
    refine le_csInf ((Finset.coe_nonempty.mpr ⟨i0, hi0⟩).image _) ?_
    rintro _ ⟨i, hi, rfl⟩
    linarith [hk i hi, neg_abs_le (c i k - x k)]
  have hhi : boxHi r c G k ≤ x k + ρ := by
    refine csSup_le ((Finset.coe_nonempty.mpr ⟨i0, hi0⟩).image _) ?_
    rintro _ ⟨i, hi, rfl⟩
    linarith [hk i hi, le_abs_self (c i k - x k)]
  rw [Real.dist_eq, abs_le]
  have := hy.1 k
  have := hy.2 k
  constructor <;> linarith

end IsotropicDrift.Foundations
