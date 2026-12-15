/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.ContractionClaim.ChildGrid
import IsotropicDrift.Foundations.Params.Exponents

/-! # The Section 10 contraction tiling and the cap implication of Section 10 -/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open Foundations.ContractionClaim Foundations.PoincareForms

variable {d : ℕ}

private theorem stage_exponent_le (p : ConstructionParams d) (n : ℕ) :
    p.S.m n ≤ p.S.m (n + 1) := by
  change p.S.mShifted (n + 2) ≤ p.S.mShifted (n + 2 + 1)
  nth_rewrite 2 [ScaleParameters.mShifted]
  have ht := p.K.tau_pos p.S.one_lt_alpha
  exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (p.S.mShifted (n + 2)))
    (by linarith only [ht] : 1 ≤ 1 + p.K.tau p.α / 2)).trans (Nat.le_ceil _)

/-- The parent side is an odd integral multiple of the contraction tile side. -/
theorem contrSide_mul_odd (p : ConstructionParams d) (n : ℕ) :
    let k := p.S.m (n + 1) - p.S.m n - contrExp p n
    (3 : ℝ) ^ k * contrSide p n = p.S.r (n + 1) ∧ Odd ((3 : ℕ) ^ k) := by
  intro k
  have he : contrExp p n ≤ p.S.m (n + 1) - p.S.m n := by unfold contrExp; omega
  have hk : k + (p.S.m n + contrExp p n) = p.S.m (n + 1) := by
    dsimp only [k]
    have := stage_exponent_le p n
    omega
  refine ⟨?_, (show Odd (3 : ℕ) by decide).pow⟩
  unfold contrSide ScaleParameters.r
  rw [← pow_add, ← pow_add, hk]

private def tile_index_equiv (q : ℕ) (d : ℕ) :
    (Fin d → Fin (2 * q + 1)) ≃ ↥(Fintype.piFinset (fun _ : Fin d =>
      Finset.Icc (-(q : ℤ)) (q : ℤ))) where
  toFun i := ⟨fun j => (i j : ℕ) - (q : ℤ), Fintype.mem_piFinset.mpr fun j =>
    Finset.mem_Icc.mpr (by have := (i j).isLt; omega)⟩
  invFun j := fun i =>
    ⟨(j.val i + q).toNat, by
      have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp j.property i)
      omega⟩
  left_inv i := by
    funext j
    apply Fin.ext
    dsimp
    omega
  right_inv j := by
    apply Subtype.ext
    funext i
    have h := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp j.property i)
    dsimp
    omega

/-- The tiles of the contraction test are pairwise disjoint, lie in the parent,
and exhaust its volume. -/
theorem contrTiles_partition (p : ConstructionParams d) (n : ℕ) (y : PDE.Vec d) :
    let V := fun j : Fin d → ℤ => cube (y + contrSide p n • latticePoint j) (contrSide p n)
    (∀ j ∈ contrTiles p n, V j ⊆ cube y (p.S.r (n + 1))) ∧
    (contrTiles p n : Set (Fin d → ℤ)).PairwiseDisjoint V ∧
    volume (cube y (p.S.r (n + 1)) \ ⋃ j ∈ contrTiles p n, V j) = 0 := by
  classical
  intro V
  let k := p.S.m (n + 1) - p.S.m n - contrExp p n
  obtain ⟨hside, q, hq⟩ := contrSide_mul_odd p n
  change (3 : ℕ) ^ k = 2 * q + 1 at hq
  change (3 : ℝ) ^ k * contrSide p n = p.S.r (n + 1) at hside
  have hT : p.S.r (n + 1) = ((2 * q + 1 : ℕ) : ℝ) * contrSide p n := by
    rw [← hside, ← hq, Nat.cast_pow, Nat.cast_ofNat]
  have htiles : contrTiles p n =
      Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(q : ℤ)) (q : ℤ)) := by
    unfold contrTiles
    change Fintype.piFinset (fun _ : Fin d =>
      Finset.Icc (-(((3 ^ k - 1) / 2 : ℕ) : ℤ)) (((3 ^ k - 1) / 2 : ℕ) : ℤ)) = _
    rw [hq, show (2 * q + 1 - 1) / 2 = q by omega]
  let e : (Fin d → Fin (2 * q + 1)) ≃ ↥(contrTiles p n) :=
    (tile_index_equiv q d).trans (Equiv.subtypeEquivRight (fun j => by simp only [htiles]))
  have hcenter (i : Fin d → Fin (2 * q + 1)) :
      childCenter y (contrSide p n) q i = y + contrSide p n • latticePoint (e i).val := by
    funext j
    rw [childCenter_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, latticePoint]
    change y j + contrSide p n * ((i j : ℕ) - (q : ℝ)) =
      y j + contrSide p n * (((i j : ℕ) - (q : ℤ) : ℤ) : ℝ)
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
  obtain ⟨hsub, hdisj, hcover⟩ := child_grid_tiles y hH q
  simp only [hcenter, ← hT] at hsub hdisj hcover
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
    simpa only [V, hi] using hsub i
  · intro a ha b hb hab
    obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨b, hb⟩
    have hij : i ≠ j := by
      intro h
      subst j
      exact hab (congrArg Subtype.val (hi.symm.trans hj))
    simpa only [Function.onFun, hi, hj, V] using hdisj hij
  · have hU : (⋃ i, V (e i).val) = ⋃ j ∈ contrTiles p n, V j := by
      ext x
      simp only [mem_iUnion, exists_prop]
      refine ⟨fun ⟨i, hi⟩ => ⟨(e i).val, (e i).property, hi⟩, ?_⟩
      rintro ⟨j, hj, hx⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      exact ⟨i, by simpa only [hi] using hx⟩
    rw [← hU]
    exact hcover

/-- The tiles of side `H` cover a cube of side `T = r_{n+1}` up to a null set
(Section 10). -/
theorem contrTiles_cover (p : ConstructionParams d) (n : ℕ) (y : PDE.Vec d) :
    volume (cube y (p.S.r (n + 1)) \
      ⋃ j ∈ contrTiles p n, cube (y + contrSide p n • latticePoint j) (contrSide p n)) = 0 :=
  (contrTiles_partition p n y).2.2

/-- Goodness at the next stage prevents a contraction tile of a tested cube
from being stopped (Section 10). -/
theorem not_isStopped_of_good_succ {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {n : ℕ} {z y : Fin d → ℤ} {ω : Realization d}
    (hg : good p kit run (n + 1) z ω)
    (hy : cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)))
    {j : Fin d → ℤ} (hj : j ∈ contrTiles p n) :
    ¬ IsStopped p run n (good p kit run n) (latticePoint y + contrSide p n • latticePoint j) ω := by
  let H := contrSide p n
  let T := p.S.r (n + 1)
  let x := latticePoint y + H • latticePoint j
  have hH : 0 < H := by dsimp [H, contrSide, ScaleParameters.r]; positivity
  have hT : 0 < T := by dsimp [T, ScaleParameters.r]; positivity
  have hHT : H ≤ T := by
    have h := (contrSide_mul_odd p n).1
    change contrSide p n ≤ p.S.r (n + 1)
    rw [← h]
    exact le_mul_of_one_le_left hH.le (one_le_pow₀ (by norm_num))
  have hx : x ∈ cube (latticePoint z) (4 * T) :=
    hy ((contrTiles_partition p n (latticePoint y)).1 j hj (center_mem_cube x hH))
  have hsub : cube x (2 * H) ⊆ cube (latticePoint z) (59 * T) := by
    rw [cube_eq_metric_ball _ (by positivity : 0 < 2 * H),
      cube_eq_metric_ball _ (by positivity : 0 < 59 * T)]
    rw [cube_eq_metric_ball _ (by positivity : 0 < 4 * T), Metric.mem_ball] at hx
    intro w hw
    rw [Metric.mem_ball] at hw ⊢
    have hd := dist_triangle w x (latticePoint z)
    linarith only [hw, hx, hd, hHT, hT]
  exact fun ⟨W, hcard, hmem, hsep, hfail⟩ =>
    ((good_succ p kit run n z ω).mp hg).2.2 n (Nat.lt_succ_self n) (by omega)
      ⟨W, hcard, fun w hw => hsub (hmem w hw), hsep, hfail⟩

end IsotropicDrift.Construction
