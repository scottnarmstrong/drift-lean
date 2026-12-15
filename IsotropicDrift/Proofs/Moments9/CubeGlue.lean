/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MomentTopology.FillFamily
public import IsotropicDrift.Proofs.Moments7.Geometry
public import IsotropicDrift.Proofs.Moments9.Env
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import IsotropicDrift.Foundations.GeomTopo.BoxProps
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The cubes of the tree and the sets of the sparse comparison (Section 14)

The sparse comparison and the leaf comparison for the run are stated on open cubes, with the marked
cells meeting the open cube `4U` and with a set containing the fills. The tree reads closed cubes,
the marked cells `marks U` and the box hulls `H_U`. The adapters:

* `mom9_cube_subset_of_scaled`: `tU ⊆ tV` for the closed cubes gives it for the open ones;
* `mom9_mem_marks_iff`: `marks U` are the marked cells meeting the open cube `4U`;
* `mom9_compFill_subset_hull`: the fill of every component of the union of the cubes `1.5q` lies
  in `H_U`;
* `mom9_isClosed_hull`, and `mom9_bound_closure`: a bound `|f x - f y| ≤ B` on a set extends to its
  closure, hence from `(open 2.6U) ∩ W` to `(closed 2.6U) ∩ W` for an open set `W`.
-/

public section

open Set Finset PDE IsotropicDrift.Construction IsotropicDrift.Foundations
open IsotropicDrift.Proofs.Moments6 IsotropicDrift.Moments7

namespace IsotropicDrift.Proofs.Moments9

variable {d : ℕ}

/-- The closed cube `t U` is the closure of the open cube of side `t R_U` about `x_U`. -/
theorem mom9_closure_cube (F : Frame d) {t : ℝ} (ht : 0 < t) {U : LCube d} (hn : 0 < U.n) :
    closure (cube (F.cx U) (t * F.side U)) = F.scaled t U := by
  have hs : 0 < t * F.side U :=
    mul_pos ht (mul_pos (by exact_mod_cast hn) (F.u_pos _))
  rw [Foundations.ConstitutiveCore.closure_cube_eq_pi _ hs]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  refine forall_congr' fun k => ?_
  change _ ↔ |x k - F.cx U k| ≤ t * F.side U / 2
  rw [abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]

/-- Inclusion of closed concentric cubes gives inclusion of the open ones. -/
theorem mom9_cube_subset_of_scaled (F : Frame d) {t : ℝ} (ht : 0 < t) {U V : LCube d}
    (h : F.scaled t U ⊆ F.scaled t V) :
    cube (F.cx U) (t * F.side U) ⊆ cube (F.cx V) (t * F.side V) := by
  intro x hx i _
  have hxi := hx i (Set.mem_univ i)
  have hs : 0 ≤ t * F.side U :=
    mul_nonneg ht.le (mul_nonneg (Nat.cast_nonneg _) (F.u_pos _).le)
  have hx' : |x i - F.cx U i| < t * F.side U / 2 := by
    rw [abs_lt]
    exact ⟨by linarith only [hxi.1], by linarith only [hxi.2]⟩
  -- the corner of `tU` farthest from the centre of `V` in the coordinate `i`
  obtain ⟨c, hc, hfar⟩ : ∃ c : ℝ, |c - F.cx U i| ≤ t * F.side U / 2 ∧
      |c - F.cx V i| = |F.cx U i - F.cx V i| + t * F.side U / 2 := by
    rcases le_total (F.cx V i) (F.cx U i) with hle | hle
    · refine ⟨F.cx U i + t * F.side U / 2, ?_, ?_⟩
      · rw [add_sub_cancel_left, abs_of_nonneg (by linarith only [hs])]
      · rw [abs_of_nonneg (by linarith only [hle, hs]),
          abs_of_nonneg (by linarith only [hle])]
        ring
    · refine ⟨F.cx U i - t * F.side U / 2, ?_, ?_⟩
      · rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by linarith only [hs])]
      · rw [abs_of_nonpos (by linarith only [hle, hs]),
          abs_of_nonpos (by linarith only [hle])]
        ring
  have hmem : Function.update (F.cx U) i c ∈ F.scaled t U := by
    intro k
    change |Function.update (F.cx U) i c k - F.cx U k| ≤ t * F.side U / 2
    by_cases hk : k = i
    · subst hk
      rwa [Function.update_self]
    · rw [Function.update_of_ne hk, sub_self, abs_zero]
      linarith only [hs]
  have hV := h hmem i
  change |Function.update (F.cx U) i c i - F.cx V i| ≤ t * F.side V / 2 at hV
  rw [Function.update_self, hfar] at hV
  have htri := abs_sub_le (x i) (F.cx U i) (F.cx V i)
  have hlt : |x i - F.cx V i| < t * F.side V / 2 := by linarith only [htri, hx', hV]
  rw [abs_lt] at hlt
  exact ⟨by linarith only [hlt.1], by linarith only [hlt.2]⟩

/-- `marks U` are the marked cells of the level below meeting the open cube `4U`. -/
theorem mom9_mem_marks_iff (E : Env d) {U : LCube d} (hn : 0 < U.n) (q : Fin d → ℤ) :
    q ∈ E.marks U ↔ E.marked (U.lev - 1) q ∧
      (momCell (E.fr.u U.lev) q ∩ cube (E.fr.cx U) (4 * E.fr.side U)).Nonempty := by
  classical
  have hu := E.fr.u_pos U.lev
  have hwin : q ∈ near4 U ↔
      (momCell (E.fr.u U.lev) q ∩ closure (cube (E.fr.cx U) (4 * E.fr.side U))).Nonempty :=
    (mom7_window_iff_meets (a := U.c) (q := q) (ℓ := U.n) hu hn).symm
  unfold Env.marks
  rw [Finset.mem_filter, and_comm]
  refine and_congr_right fun _ => ⟨fun hq => ?_, fun h => hwin.mpr ?_⟩
  swap
  · obtain ⟨x, h1, h2⟩ := h
    exact ⟨x, h1, subset_closure h2⟩
  have hn' : (1 : ℝ) ≤ U.n := by exact_mod_cast hn
  have hq' : ∀ k, |(q k : ℝ) - U.c k| ≤ 2 * U.n := by
    intro k
    rw [near4, Fintype.mem_piFinset] at hq
    have h := Finset.mem_Icc.mp (hq k)
    have h1 : (U.c k : ℝ) - 2 * U.n ≤ q k := by exact_mod_cast h.1
    have h2 : (q k : ℝ) ≤ U.c k + 2 * U.n := by exact_mod_cast h.2
    rw [abs_le]
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  -- a point of the cell pulled slightly towards the centre of `U`
  set e : Fin d → ℝ := fun k => ((q k : ℝ) - U.c k) / (8 * U.n) with he
  have hn8 : (0 : ℝ) < 8 * U.n := by linarith only [hn']
  have heabs : ∀ k, |e k| ≤ 1 / 4 := by
    intro k
    rw [he]
    simp only
    rw [abs_div, abs_of_pos hn8, div_le_iff₀ hn8]
    linarith only [hq' k]
  refine ⟨fun k => E.fr.u U.lev * ((q k : ℝ) - e k), ?_, fun k _ => ?_⟩
  · rw [momCell_eq_pi hu]
    intro k _
    have h := abs_le.mp (heabs k)
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [h.2]) hu.le,
      mul_le_mul_of_nonneg_left (by linarith only [h.1]) hu.le⟩
  · have hd : |((q k : ℝ) - e k) - U.c k| < 2 * U.n := by
      have e1 : ((q k : ℝ) - e k) - U.c k = ((q k : ℝ) - U.c k) * (1 - 1 / (8 * U.n)) := by
        rw [he]
        ring
      have h0 : (0 : ℝ) < 1 / (8 * U.n) := div_pos one_pos hn8
      have h1 : 1 / (8 * (U.n : ℝ)) ≤ 1 := by
        rw [div_le_one hn8]
        linarith only [hn']
      rw [e1, abs_mul, abs_of_nonneg (by linarith only [h1] : (0 : ℝ) ≤ 1 - 1 / (8 * U.n))]
      calc |(q k : ℝ) - U.c k| * (1 - 1 / (8 * U.n))
          ≤ 2 * U.n * (1 - 1 / (8 * U.n)) :=
            mul_le_mul_of_nonneg_right (hq' k) (by linarith only [h1])
        _ < 2 * U.n := by
            have : 0 < 2 * (U.n : ℝ) * (1 / (8 * U.n)) :=
              mul_pos (by linarith only [hn']) h0
            linarith only [this]
    rw [abs_lt] at hd
    have m1 := mul_lt_mul_of_pos_left hd.1 hu
    have m2 := mul_lt_mul_of_pos_left hd.2 hu
    change E.fr.u U.lev * ((q k : ℝ) - e k) ∈
      Ioo (E.fr.u U.lev * U.c k - 4 * (U.n * E.fr.u U.lev) / 2)
        (E.fr.u U.lev * U.c k + 4 * (U.n * E.fr.u U.lev) / 2)
    exact ⟨by linarith only [m1], by linarith only [m2]⟩

/-- The fill of a subset of a box lies in the box. -/
private theorem mom9_fill_subset_Icc {S : Set (Vec d)} {lo hi : Vec d} (h : S ⊆ Icc lo hi) :
    fill S ⊆ Icc lo hi := by
  intro x hx
  by_contra hxI
  rw [mem_fill_iff] at hx
  rcases hx with hx | hx
  · exact hxI (h hx)
  -- an unbounded convex set through `x` missing the box
  have key : ∀ H : Set (Vec d), x ∈ H → IsPreconnected H → Disjoint H (Icc lo hi) →
      ¬Bornology.IsBounded H → False := by
    intro H hxH hH hdis hunb
    have hsub : H ⊆ Sᶜ := fun y hy hyS => hdis.le_bot ⟨hy, h hyS⟩
    exact hunb (hx.subset (hH.subset_connectedComponentIn hxH hsub))
  have hunb : ∀ (H : Set (Vec d)) (k : Fin d) (s : ℝ), s = 1 ∨ s = -1 →
      (∀ t : ℝ, 0 ≤ t → Function.update x k (x k + s * t) ∈ H) → ¬Bornology.IsBounded H := by
    intro H k s hs hH hb
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    set t : ℝ := |C| + |x k| + 1 with ht
    have ht0 : 0 ≤ t := by positivity
    have h1 := (norm_le_pi_norm (Function.update x k (x k + s * t)) k).trans (hC _ (hH t ht0))
    rw [Function.update_self, Real.norm_eq_abs] at h1
    have h2 : t - |x k| ≤ |x k + s * t| := by
      have h3 := abs_sub_abs_le_abs_sub (s * t) (-x k)
      have h4 : |s * t| = t := by
        rcases hs with rfl | rfl
        · rw [one_mul, abs_of_nonneg ht0]
        · rw [neg_one_mul, abs_neg, abs_of_nonneg ht0]
      rwa [h4, abs_neg, sub_neg_eq_add, add_comm (s * t)] at h3
    have := le_abs_self C
    linarith only [h1, h2, this, ht]
  rw [Set.mem_Icc, not_and_or] at hxI
  rcases hxI with hlo | hhi
  · rw [Pi.le_def, not_forall] at hlo
    obtain ⟨k, hk⟩ := hlo
    refine key {y | y k < lo k} (not_le.mp hk)
      ((convex_halfSpace_lt (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl) _).isPreconnected)
      (Set.disjoint_left.mpr fun y hy hI => absurd (hI.1 k) (not_le.mpr hy)) ?_
    refine hunb _ k (-1) (Or.inr rfl) fun t ht => ?_
    change Function.update x k (x k + -1 * t) k < lo k
    rw [Function.update_self]
    linarith only [not_le.mp hk, ht]
  · rw [Pi.le_def, not_forall] at hhi
    obtain ⟨k, hk⟩ := hhi
    refine key {y | hi k < y k} (not_le.mp hk)
      ((convex_halfSpace_gt (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl) _).isPreconnected)
      (Set.disjoint_left.mpr fun y hy hI => absurd (hI.2 k) (not_le.mpr hy)) ?_
    refine hunb _ k 1 (Or.inl rfl) fun t ht => ?_
    change hi k < Function.update x k (x k + 1 * t) k
    rw [Function.update_self]
    linarith only [not_le.mp hk, ht]

/-- `H_U` is closed. -/
theorem mom9_isClosed_hull (E : Env d) (U : LCube d) : IsClosed (E.hullSet U) :=
  isClosed_biUnion_finset fun _ _ => (isCompact_boxHull _ _ _).isClosed

/-- **The fills lie in `H_U`**: the fill of the component of `Σ₀` through any of its points. -/
theorem mom9_compFill_subset_hull (E : Env d) (U : LCube d) {x : Vec d}
    (hx : x ∈ cubeUnion (E.center U) (3 * E.fr.u U.lev / 4) (E.marks U)) :
    compFill (E.center U) (3 * E.fr.u U.lev / 4) (E.marks U) x ⊆ E.hullSet U := by
  classical
  have hbox := E.isBoxHulls_groups U
  set u := E.fr.u U.lev with hu
  set S0 := cubeUnion (E.center U) (3 * u / 4) (E.marks U) with hS0
  have hcov : S0 ⊆ E.hullSet U := by
    intro y hy
    obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨G, hG, hqG⟩ := hbox.cover q hq
    exact Set.mem_iUnion₂.mpr ⟨G, hG, cube15_subset_boxHull hqG hyq⟩
  obtain ⟨G, hG, hxG⟩ := Set.mem_iUnion₂.mp (hcov hx)
  set B : Set (Vec d) := ⋃ G' ∈ (E.groups U).erase G, boxHull u (E.center U) G' with hB
  have hBc : IsClosed B := isClosed_biUnion_finset fun _ _ => (isCompact_boxHull _ _ _).isClosed
  have hdis : Disjoint (boxHull u (E.center U) G) B := by
    rw [hB, Set.disjoint_iUnion₂_right]
    intro G' hG'
    obtain ⟨hne, hG''⟩ := Finset.mem_erase.mp hG'
    exact hbox.disjoint_hulls hG hG'' hne.symm
  have hcomp : connectedComponentIn S0 x ⊆ boxHull u (E.center U) G := by
    have hsub : connectedComponentIn S0 x ⊆ boxHull u (E.center U) G ∪ B := by
      intro y hy
      obtain ⟨G', hG', hyG'⟩ := Set.mem_iUnion₂.mp (hcov (connectedComponentIn_subset _ _ hy))
      by_cases h : G' = G
      · exact Or.inl (h ▸ hyG')
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨G', Finset.mem_erase.mpr ⟨h, hG'⟩, hyG'⟩)
    refine (isPreconnected_iff_subset_of_disjoint_closed.mp
      isPreconnected_connectedComponentIn _ _ (isCompact_boxHull _ _ _).isClosed hBc hsub
      (by rw [hdis.inter_eq, Set.inter_empty])).resolve_right fun h => ?_
    exact hdis.le_bot ⟨hxG, h (mem_connectedComponentIn hx)⟩
  intro y hy
  exact Set.mem_iUnion₂.mpr ⟨G, hG, mom9_fill_subset_Icc hcomp hy⟩

/-- A bound for the differences of a continuous function extends to the closure. -/
theorem mom9_bound_closure {f : Vec d → ℝ} (hf : Continuous f) {S : Set (Vec d)} {B : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ B) :
    ∀ x ∈ closure S, ∀ y ∈ closure S, |f x - f y| ≤ B := by
  intro x hx y hy
  have hcl : IsClosed {p : Vec d × Vec d | |f p.1 - f p.2| ≤ B} :=
    isClosed_le ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs continuous_const
  have hsub : S ×ˢ S ⊆ {p : Vec d × Vec d | |f p.1 - f p.2| ≤ B} := fun p hp =>
    h _ hp.1 _ hp.2
  have hmem : (x, y) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  exact closure_minimal hsub hcl hmem

end IsotropicDrift.Proofs.Moments9

end
