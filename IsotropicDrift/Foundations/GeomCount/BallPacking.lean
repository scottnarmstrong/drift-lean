/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Measure.BallVolume
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/-! # Volume packing for separated points in a round ball -/

public section

open PDE Set MeasureTheory

namespace IsotropicDrift.Foundations

/-- Points of mutual Euclidean distance at least e in the
closed ball of radius R number at most (1 + 2R/e)^d.
packing step for separated trigger normals, generalized to translated
balls. The proof uses `PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos`
and `measureReal_iUnion_fintype`. -/
theorem ext_X_50 {d : ℕ} {ι : Type*} [Fintype ι]
    (z : Vec d) (v : ι → Vec d) {R e : ℝ} (hR : 0 ≤ R) (he : 0 < e)
    (hv : ∀ i, vecEuclideanNorm (v i - z) ≤ R)
    (hsep : Pairwise fun i j => e ≤ vecEuclideanNorm (v i - v j)) :
    (Fintype.card ι : ℝ) ≤ (1 + 2 * R / e) ^ d := by
  classical
  let r := e / 2
  let B (i : ι) := euclideanBall (v i) r
  have hr : 0 < r := half_pos he
  have ht : 0 < R + r := add_pos_of_nonneg_of_pos hR hr
  have htri (a b c : Vec d) :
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
    unfold r at hi hj
    linarith only [hi, hj, h, hs]
  have hsub : (⋃ i, B i) ⊆ euclideanBall z (R + r) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have h := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hi
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt ht).mpr
      ((htri x (v i) z).trans_lt ((add_lt_add_of_lt_of_le h (hv i)).trans_eq (add_comm _ _)))
  have hvol := measureReal_mono hsub (volume_euclideanBall_ne_top z ht.le)
  rw [measureReal_iUnion_fintype hdis
    (fun i => measurableSet_euclideanBall (v i) r)
    (fun i => volume_euclideanBall_ne_top (v i) hr.le)] at hvol
  let u := volume.real (euclideanBall (0 : Vec d) 1)
  have hu : 0 < u := volume_euclideanBall_toReal_pos _ zero_lt_one
  have hball (i : ι) : volume.real (B i) = r ^ d * u :=
    volume_euclideanBall_toReal_eq_unit_mul_of_pos (v i) hr
  have hbig : volume.real (euclideanBall z (R + r)) = (R + r) ^ d * u :=
    volume_euclideanBall_toReal_eq_unit_mul_of_pos _ ht
  simp only [hball, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hbig] at hvol
  rw [← mul_assoc] at hvol
  have hle : (Fintype.card ι : ℝ) * r ^ d ≤ (R + r) ^ d :=
    (mul_le_mul_iff_left₀ hu).mp hvol
  have heq : (R + r) / r = 1 + 2 * R / e := by
    unfold r
    field_simp
    ring
  rw [← heq, div_pow]
  exact (le_div_iff₀ (pow_pos hr _)).mpr hle

/-- A bounded subset has a finite separated net with the volume-packing
cardinal bound. -/
theorem exists_finite_separated_ball_cover {d : ℕ} (z : Vec d) {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 < e) {S : Set (Vec d)}
    (hS : ∀ x ∈ S, vecEuclideanNorm (x - z) ≤ R) :
    ∃ t : Finset (Vec d), (↑t : Set (Vec d)) ⊆ S ∧
      (↑t : Set (Vec d)).Pairwise (fun x y => e ≤ vecEuclideanNorm (x - y)) ∧
      (t.card : ℝ) ≤ (1 + 2 * R / e) ^ d ∧
      ∀ x ∈ S, ∃ y ∈ t, x ∈ euclideanBall y e := by
  classical
  let sep : Vec d → Vec d → Prop := fun x y => e ≤ vecEuclideanNorm (x - y)
  let good : Finset (Vec d) → Prop := fun t => ↑t ⊆ S ∧ (↑t : Set (Vec d)).Pairwise sep
  let N : Set ℕ := {n | ∃ t : Finset (Vec d), good t ∧ t.card = n}
  have hpack (t : Finset (Vec d)) (ht : good t) : (t.card : ℝ) ≤ (1 + 2 * R / e) ^ d := by
    rw [← Fintype.card_coe]
    exact ext_X_50 z (fun x : t => x.val) hR he (fun x => hS x.val (ht.1 x.property))
      (by
        intro i j hij
        exact ht.2 i.property j.property (fun h => hij (Subtype.ext h)))
  have hN : BddAbove N := by
    refine ⟨⌈(1 + 2 * R / e) ^ d⌉₊, ?_⟩
    rintro n ⟨t, ht, rfl⟩
    exact_mod_cast (hpack t ht).trans (Nat.le_ceil _)
  let J := hN.finite.toFinset
  have hJ : J.Nonempty := by
    refine ⟨0, hN.finite.mem_toFinset.mpr ?_⟩
    exact ⟨∅, by simp only [good, Finset.coe_empty, empty_subset, pairwise_empty, and_self], rfl⟩
  obtain ⟨t, ht, hcard⟩ := hN.finite.mem_toFinset.mp (Finset.max'_mem J hJ)
  refine ⟨t, ht.1, ht.2, hpack t ht, fun x hx => ?_⟩
  by_contra hcover
  have hs (y : Vec d) (hy : y ∈ t) : e ≤ vecEuclideanNorm (x - y) :=
    le_of_not_gt fun hlt => hcover ⟨y, hy, (mem_euclideanBall_iff_vecEuclideanNorm_lt he).mpr hlt⟩
  have hxt : x ∉ t := by
    intro h
    have hh := hs x h
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at hh
    exact he.not_ge hh
  have ht' : good (insert x t) := by
    change (↑(insert x t) : Set (Vec d)) ⊆ S ∧ (↑(insert x t) : Set (Vec d)).Pairwise sep
    rw [Finset.coe_insert]
    exact ⟨insert_subset hx ht.1, ht.2.insert_of_notMem hxt fun y hy => by
      have hy' := hs y hy
      exact ⟨hy', by simpa only [sep, vecEuclideanNorm_sub_comm y x] using hy'⟩⟩
  have hmax : (insert x t).card ≤ J.max' hJ :=
    Finset.le_max' J _ (hN.finite.mem_toFinset.mpr ⟨insert x t, ht', rfl⟩)
  rw [Finset.card_insert_of_notMem hxt, ← hcard] at hmax
  omega

/-- A tube of length L and radius r contains at most
`(L / r + 1) * (1 + 4 * r / e)^d` points separated by e. For the unit
lattice and r ≥ 1 this bounds the cylinder count by a dimensional
constant times `(L + r) * r^(d - 1)`. -/
theorem card_separated_points_in_tube_le {d : ℕ} {ι : Type*} [Fintype ι]
    (z u : Vec d) (hu : vecEuclideanNorm u ≤ 1) (v : ι → Vec d)
    {L r e : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (he : 0 < e)
    (hmem : ∀ i, ∃ t ∈ Icc 0 L, vecEuclideanNorm (v i - (z + t • u)) ≤ r)
    (hsep : Pairwise fun i j => e ≤ vecEuclideanNorm (v i - v j)) :
    (Fintype.card ι : ℝ) ≤ (L / r + 1) * (1 + 4 * r / e) ^ d := by
  classical
  choose t ht hnear using hmem
  let n := ⌊L / r⌋₊ + 1
  let k (i : ι) : Fin n := ⟨⌊t i / r⌋₊,
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (ht i).2 hr.le))⟩
  let I (j : Fin n) := {i : ι // k i = j}
  have hcount (j : Fin n) : (Fintype.card (I j) : ℝ) ≤ (1 + 4 * r / e) ^ d := by
    have hlocal (i : I j) : vecEuclideanNorm (v i - (z + ((j.val : ℝ) * r) • u)) ≤ 2 * r := by
      have hfloor : ⌊t i / r⌋₊ = j.val := congrArg Fin.val i.property
      have hlow := Nat.floor_le (div_nonneg (ht i).1 hr.le)
      have hhigh := Nat.lt_floor_add_one (t i / r)
      rw [hfloor] at hlow hhigh
      have ha : 0 ≤ t i - (j.val : ℝ) * r := sub_nonneg.mpr ((le_div_iff₀ hr).mp hlow)
      have hb : t i - (j.val : ℝ) * r ≤ r := by
        have h := (div_lt_iff₀ hr).mp hhigh
        linarith only [h]
      have heq : v i - (z + ((j.val : ℝ) * r) • u) =
          (v i - (z + t i • u)) + (t i - (j.val : ℝ) * r) • u := by
        rw [sub_smul]
        abel
      rw [heq]
      calc
        _ ≤ vecEuclideanNorm (v i - (z + t i • u)) +
            vecEuclideanNorm ((t i - (j.val : ℝ) * r) • u) := vecEuclideanNorm_add_le _ _
        _ ≤ r + r := by
          rw [vecEuclideanNorm_smul, abs_of_nonneg ha]
          exact add_le_add (hnear i) ((mul_le_of_le_one_right ha hu).trans hb)
        _ = _ := (two_mul r).symm
    simpa only [show 2 * (2 * r) = 4 * r by ring] using
      ext_X_50 (z + ((j.val : ℝ) * r) • u) (fun i : I j => v i)
        (by positivity : 0 ≤ 2 * r) he hlocal
        (fun i j hij => hsep (fun h => hij (Subtype.ext h)))
  calc
    _ = ∑ j : Fin n, (Fintype.card (I j) : ℝ) := by
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv k), Fintype.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _j : Fin n, (1 + 4 * r / e) ^ d := Finset.sum_le_sum fun j _ => hcount j
    _ = (n : ℝ) * (1 + 4 * r / e) ^ d := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [n, Nat.cast_add, Nat.cast_one, add_le_add_iff_right] using
        Nat.floor_le (div_nonneg hL hr.le)

end IsotropicDrift.Foundations
