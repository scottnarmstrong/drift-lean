/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.BallVolume
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Counting separated points on the unit sphere

Annulus packing: if `x_i` are unit vectors with `|x_i - x_j| > e`, the balls `B(x_i, e/2)` are
pairwise disjoint and lie in the annulus `B_{1+e/2} \ B_{1-e/2}`, so their number is at most
`((1 + e/2)^d - (1 - e/2)^d) / (e/2)^d ≤ 2 d ((2 + e)/e)^(d-1)`.
-/

public section

open PDE Set MeasureTheory

namespace IsotropicDrift.Foundations

private lemma pow_succ_sub_pow_succ_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (n : ℕ) :
    a ^ (n + 1) - b ^ (n + 1) ≤ (n + 1) * (a - b) * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 ≤ a := hb.trans hab
    have h1 : b ^ (n + 1) ≤ a ^ (n + 1) := pow_le_pow_left₀ hb hab _
    have h2 : 0 ≤ a - b := sub_nonneg.mpr hab
    calc a ^ (n + 1 + 1) - b ^ (n + 1 + 1)
        = a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b) := by ring
      _ ≤ a * ((n + 1) * (a - b) * a ^ n) + a ^ (n + 1) * (a - b) := by
          gcongr
      _ = ((n + 1 : ℕ) + 1) * (a - b) * a ^ (n + 1) := by push_cast; ring

/-- **Separated points on the unit sphere.**  At most `2 d ((2 + e)/e)^(d-1)` unit vectors of
`Vec d` can be pairwise more than `e` apart (`0 < e ≤ 1`). -/
theorem card_separated_on_sphere_le {d : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    {ι : Type*} [Fintype ι] (v : ι → Vec d) (hv : ∀ i, vecEuclideanNorm (v i) = 1)
    (hsep : Pairwise fun i j => e < vecEuclideanNorm (v i - v j)) :
    (Fintype.card ι : ℝ) ≤ 2 * d * ((2 + e) / e) ^ (d - 1) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  set r := e / 2 with hrdef
  have hr : 0 < r := half_pos he
  have hr1' : 0 < 1 - r := by linarith only [he1, hrdef]
  have hR : 0 < 1 + r := by linarith only [hr]
  let B (i : ι) := euclideanBall (v i) r
  let S := euclideanBall (0 : Vec (n + 1)) (1 - r)
  have htri (a b c : Vec (n + 1)) :
      vecEuclideanNorm (a - c) ≤ vecEuclideanNorm (a - b) + vecEuclideanNorm (b - c) := by
    rw [← sub_add_sub_cancel a b c]
    exact vecEuclideanNorm_add_le _ _
  have hdis : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    refine disjoint_left.mpr fun x hxi hxj => ?_
    have hi := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hxi
    have hj := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hxj
    have h := htri (v i) x (v j)
    rw [vecEuclideanNorm_sub_comm (v i) x] at h
    have hs := hsep hij
    linarith only [hi, hj, h, hs, hrdef]
  have hdisS : Disjoint (⋃ i, B i) S := by
    refine disjoint_left.mpr fun x hx hxS => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have h1 := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hi
    have h2 : vecEuclideanNorm (x - 0) < 1 - r :=
      (mem_euclideanBall_iff_vecEuclideanNorm_lt hr1').mp hxS
    have h := htri (v i) x 0
    rw [vecEuclideanNorm_sub_comm (v i) x, sub_zero] at h
    rw [sub_zero] at h h2
    have := hv i
    linarith only [h1, h2, h, this]
  have hsub : (⋃ i, B i) ∪ S ⊆ euclideanBall (0 : Vec (n + 1)) (1 + r) := by
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have h1 := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hi
      refine (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr ?_
      have h := htri x (v i) 0
      rw [sub_zero] at h ⊢
      rw [sub_zero] at h
      have := hv i
      linarith only [h1, h, this]
    · refine (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr ?_
      have h2 := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr1').mp hx
      linarith only [h2, hr]
  have hsubU : (⋃ i, B i) ⊆ euclideanBall (0 : Vec (n + 1)) (1 + r) :=
    (subset_union_left).trans hsub
  have hfinU : volume (⋃ i, B i) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_euclideanBall_ne_top _ hR.le) (measure_mono hsubU)
  have hvol := measureReal_mono hsub (volume_euclideanBall_ne_top _ hR.le)
  rw [measureReal_union hdisS (measurableSet_euclideanBall _ _) hfinU
    (volume_euclideanBall_ne_top _ hr1'.le),
    measureReal_iUnion_fintype hdis (fun i => measurableSet_euclideanBall (v i) r)
      (fun i => volume_euclideanBall_ne_top (v i) hr.le)] at hvol
  let u := volume.real (euclideanBall (0 : Vec (n + 1)) 1)
  have hu : 0 < u := volume_euclideanBall_toReal_pos _ zero_lt_one
  have hball (i : ι) : volume.real (B i) = r ^ (n + 1) * u :=
    volume_euclideanBall_toReal_eq_unit_mul_of_pos (v i) hr
  have hbig : volume.real (euclideanBall (0 : Vec (n + 1)) (1 + r)) = (1 + r) ^ (n + 1) * u :=
    volume_euclideanBall_toReal_eq_unit_mul_of_pos _ hR
  have hsm : volume.real S = (1 - r) ^ (n + 1) * u :=
    volume_euclideanBall_toReal_eq_unit_mul_of_pos _ hr1'
  simp only [hball, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hbig, hsm] at hvol
  have hle : (Fintype.card ι : ℝ) * r ^ (n + 1) + (1 - r) ^ (n + 1) ≤ (1 + r) ^ (n + 1) := by
    have : ((Fintype.card ι : ℝ) * r ^ (n + 1) + (1 - r) ^ (n + 1)) * u ≤ (1 + r) ^ (n + 1) * u := by
      linarith only [hvol]
    exact le_of_mul_le_mul_right this hu
  have hgeo := pow_succ_sub_pow_succ_le hr1'.le (by linarith only [hr] : 1 - r ≤ 1 + r) n
  have hcard : (Fintype.card ι : ℝ) * r ^ (n + 1) ≤ (n + 1) * (2 * r) * (1 + r) ^ n := by
    have : (1 + r) - (1 - r) = 2 * r := by ring
    rw [this] at hgeo
    linarith only [hle, hgeo]
  have e1 : (2 + e) / e = (1 + r) / r := by rw [hrdef]; field_simp
  have h3 : (Fintype.card ι : ℝ) * r ^ n ≤ 2 * (n + 1) * (1 + r) ^ n := by
    have : ((Fintype.card ι : ℝ) * r ^ n) * r ≤ (2 * (n + 1) * (1 + r) ^ n) * r := by
      calc _ = (Fintype.card ι : ℝ) * r ^ (n + 1) := by ring
        _ ≤ (n + 1) * (2 * r) * (1 + r) ^ n := hcard
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hr
  rw [e1, Nat.add_sub_cancel, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hr n)]
  push_cast
  exact h3

end IsotropicDrift.Foundations
