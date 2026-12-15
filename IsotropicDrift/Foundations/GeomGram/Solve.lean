/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomGram.Gram
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Solving the normal equations

For nearly orthogonal unit normals `v i` the equations `v i ⬝ w = b i` have exactly one
solution `w` in the span of the normals, with `(1 - (n - 1) ε) |w| ^ 2 ≤ ∑ b i ^ 2`. This gives
the radius bound `|w|⁻¹ ≥ H / √(2d)` of the intersection of spheres and the tangential part of a
further unit normal (Section 7 of an earlier version, proof of Proposition p.fixed, (E2)).
(solvability and the unit tangent; the Euclidean `ℓ²` bounds, uniqueness, the radius bound and the
decomposition statement are new).
-/

public section

open PDE
open scoped BigOperators

namespace IsotropicDrift.Foundations

variable {d : ℕ} {ι : Type*}

/-- A vector orthogonal to every member of a family is orthogonal to its span. -/
theorem vecDot_eq_zero_of_mem_span {v : ι → Vec d} {z w : Vec d}
    (hz : ∀ i, vecDot (v i) z = 0) (hw : w ∈ Submodule.span ℝ (Set.range v)) :
    vecDot w z = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hz i
  | zero => simp only [vecDot_eq_dotProduct, zero_dotProduct]
  | add x y _ _ hx hy =>
    simp only [vecDot_eq_dotProduct, add_dotProduct] at hx hy ⊢
    rw [hx, hy, add_zero]
  | smul a x _ hx =>
    simp only [vecDot_eq_dotProduct, smul_dotProduct] at hx ⊢
    rw [hx, smul_zero]

/-- A vector in the span of a family is determined by its dot products with the family. -/
theorem eq_of_mem_span_of_vecDot_eq {v : ι → Vec d} {w w' : Vec d}
    (hw : w ∈ Submodule.span ℝ (Set.range v)) (hw' : w' ∈ Submodule.span ℝ (Set.range v))
    (h : ∀ i, vecDot (v i) w = vecDot (v i) w') : w = w' := by
  have hz : ∀ i, vecDot (v i) (w - w') = 0 := fun i => by
    rw [vecDot_eq_dotProduct, dotProduct_sub, sub_eq_zero]
    exact h i
  have h0 := vecDot_eq_zero_of_mem_span hz (Submodule.sub_mem _ hw hw')
  rw [vecDot_eq_dotProduct, dotProduct_self_eq_zero, sub_eq_zero] at h0
  exact h0

variable [Fintype ι]

/-- Size of the solution of the normal equations: a vector `w` in the span of nearly orthogonal
unit vectors satisfies `(1 - (n - 1) ε) |w| ^ 2 ≤ ∑ (v i ⬝ w) ^ 2`. -/
theorem vecEuclideanNorm_sq_le_of_mem_span (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    {w : Vec d} (hw : w ∈ Submodule.span ℝ (Set.range v))
    {b : ι → ℝ} (hb : ∀ i, vecDot (v i) w = b i) :
    (1 - ((Fintype.card ι : ℝ) - 1) * ε) * vecEuclideanNorm w ^ 2 ≤ ∑ i, b i ^ 2 := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  have hww : vecEuclideanNorm w ^ 2 = ∑ i, a i * b i := by
    rw [← vecDot_self_eq_sq]
    conv_lhs => arg 2; rw [← ha]
    rw [vecDot_sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [vecDot_comm w (v i), hb]
  have hlow := le_vecEuclideanNorm_sq_sum_smul v hunit hε hpair a
  rw [ha] at hlow
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [← hww] at hcs
  have hB : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases (sq_nonneg (vecEuclideanNorm w)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact hB
  rcases le_or_gt (1 - ((Fintype.card ι : ℝ) - 1) * ε) 0 with hk | hk
  · exact (mul_nonpos_of_nonpos_of_nonneg hk hpos.le).trans hB
  refine le_of_mul_le_mul_right ?_ hpos
  calc
    _ = (1 - ((Fintype.card ι : ℝ) - 1) * ε) * (vecEuclideanNorm w ^ 2) ^ 2 := by ring
    _ ≤ (1 - ((Fintype.card ι : ℝ) - 1) * ε) * ((∑ i, a i ^ 2) * ∑ i, b i ^ 2) :=
      mul_le_mul_of_nonneg_left hcs hk.le
    _ = ((1 - ((Fintype.card ι : ℝ) - 1) * ε) * ∑ i, a i ^ 2) * ∑ i, b i ^ 2 := by ring
    _ ≤ vecEuclideanNorm w ^ 2 * ∑ i, b i ^ 2 := mul_le_mul_of_nonneg_right hlow hB
    _ = _ := mul_comm _ _

/-- When `(n - 1) ε < 1`, the normal equations `v i ⬝ w = b i` have exactly one solution in the
span of the normals. -/
theorem existsUnique_mem_span_vecDot_eq (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsize : ((Fintype.card ι : ℝ) - 1) * ε < 1) (b : ι → ℝ) :
    ∃! w : Vec d, w ∈ Submodule.span ℝ (Set.range v) ∧ ∀ i, vecDot (v i) w = b i := by
  let G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    Matrix.mulVecLin (Matrix.of fun i j => vecDot (v i) (v j))
  have hG : ∀ a i, G a i = vecDot (v i) (∑ j, a j • v j) := fun a i => by
    rw [vecDot_sum_smul]
    simp only [G, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hinj : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).mpr fun a ha => ?_
    have hmem : (∑ j, a j • v j) ∈ Submodule.span ℝ (Set.range v) :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨a, rfl⟩
    have h0 : (∑ j, a j • v j) = 0 := by
      refine eq_of_mem_span_of_vecDot_eq hmem (Submodule.zero_mem _) fun i => ?_
      rw [← hG, ha, vecDot_eq_dotProduct, dotProduct_zero, Pi.zero_apply]
    exact funext (Fintype.linearIndependent_iff.mp
      (linearIndependent_of_abs_dot_small v hunit hε hpair hsize) a h0)
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.mp hinj b
  have hmem : (∑ j, a j • v j) ∈ Submodule.span ℝ (Set.range v) :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨a, rfl⟩
  have hsol : ∀ i, vecDot (v i) (∑ j, a j • v j) = b i := fun i => by rw [← hG, ha]
  refine ⟨_, ⟨hmem, hsol⟩, fun w hw => ?_⟩
  exact eq_of_mem_span_of_vecDot_eq hw.1 hmem fun i => by rw [hw.2, hsol]

/-- With `(n - 1) ε ≤ 1 / 2` and data bounded by `A`, the solution of the normal equations in
the span satisfies `|w| ≤ √(2n) A`. -/
theorem exists_mem_span_dot_eq_norm_le_sqrt (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsmall : ((Fintype.card ι : ℝ) - 1) * ε ≤ 1 / 2)
    (b : ι → ℝ) {A : ℝ} (hA : 0 ≤ A) (hb : ∀ i, |b i| ≤ A) :
    ∃ w : Vec d, w ∈ Submodule.span ℝ (Set.range v) ∧
      (∀ i, vecDot (v i) w = b i) ∧
      vecEuclideanNorm w ≤ Real.sqrt (2 * Fintype.card ι) * A := by
  obtain ⟨w, ⟨hw, hsol⟩, -⟩ :=
    existsUnique_mem_span_vecDot_eq v hunit hε hpair (hsmall.trans_lt (by norm_num)) b
  refine ⟨w, hw, hsol, ?_⟩
  have hsq := vecEuclideanNorm_sq_le_of_mem_span v hunit hε hpair hw hsol
  have hB : ∑ i, b i ^ 2 ≤ (Fintype.card ι : ℝ) * A ^ 2 := by
    have h : ∀ i, b i ^ 2 ≤ A ^ 2 := fun i =>
      sq_le_sq.mpr (by rw [abs_of_nonneg hA]; exact hb i)
    refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hhalf : (1 / 2 : ℝ) * vecEuclideanNorm w ^ 2 ≤
      (1 - ((Fintype.card ι : ℝ) - 1) * ε) * vecEuclideanNorm w ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hsmall]) (sq_nonneg _)
  have h2 : vecEuclideanNorm w ^ 2 ≤ (Real.sqrt (2 * Fintype.card ι) * A) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hhalf, hsq, hB]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hA) h2

/-- A diagonal dominance bound `(n - 1) ε ≤ 1 / 2` may always be used with a nonnegative `ε`. -/
private theorem pairwise_max_zero {v : ι → Vec d} {ε : ℝ}
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsmall : ((Fintype.card ι : ℝ) - 1) * ε ≤ 1 / 2) :
    (Pairwise fun i j => |vecDot (v i) (v j)| ≤ max ε 0) ∧
      ((Fintype.card ι : ℝ) - 1) * max ε 0 ≤ 1 / 2 := by
  refine ⟨fun i j hij => (hpair hij).trans (le_max_left _ _), ?_⟩
  rcases le_total 0 ε with h | h
  · rwa [max_eq_left h]
  · rw [max_eq_right h, mul_zero]
    norm_num

/-- Normal coordinates with diagonal dominance realize arbitrary prescribed inner products, with
the linear size bound `|w| ≤ 2 n A`. The sharper Euclidean bound is
`exists_mem_span_dot_eq_norm_le_sqrt`. -/
theorem exists_mem_span_dot_eq_of_diagonal_dominance (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ}
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsmall : ((Fintype.card ι : ℝ) - 1) * ε ≤ 1 / 2)
    (b : ι → ℝ) {A : ℝ} (hb : ∀ i, |b i| ≤ A) :
    ∃ w : Vec d, w ∈ Submodule.span ℝ (Set.range v) ∧
      (∀ i, vecDot (v i) w = b i) ∧
      vecEuclideanNorm w ≤ 2 * (Fintype.card ι : ℝ) * A := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · refine ⟨0, Submodule.zero_mem _, fun i => isEmptyElim i, ?_⟩
    rw [vecEuclideanNorm_zero_vec, Fintype.card_eq_zero, Nat.cast_zero, mul_zero, zero_mul]
  have hA : 0 ≤ A := (abs_nonneg _).trans (hb i₀)
  obtain ⟨hpair', hsmall'⟩ := pairwise_max_zero hpair hsmall
  obtain ⟨w, hw, hsol, hn⟩ := exists_mem_span_dot_eq_norm_le_sqrt v hunit
    (le_max_right ε 0) hpair' hsmall' b hA hb
  refine ⟨w, hw, hsol, hn.trans (mul_le_mul_of_nonneg_right ?_ hA)⟩
  have hsq : (2 * Fintype.card ι : ℝ) ≤ (2 * (Fintype.card ι : ℝ)) ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero (2 * Fintype.card ι)
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- The radius bound `|w|⁻¹ ≥ H / √(2d)` (Section 7 of an earlier version, (E2), "by the Gram bound its radius is
`|w|⁻¹ ≥ H / √(2d)`"): if the nonempty family of normals has `(n - 1) ε ≤ 1 / 2`, the radii
satisfy `b i ≥ H > 0`, and `w` in the span solves `v i ⬝ w = (b i)⁻¹`, then `w ≠ 0`,
`|w| ≤ √(2d) / H` and `H / √(2d) ≤ |w|⁻¹`. -/
theorem sphere_radius_bound_of_vecDot_eq_inv [Nonempty ι] (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsmall : ((Fintype.card ι : ℝ) - 1) * ε ≤ 1 / 2)
    {b : ι → ℝ} {H : ℝ} (hH : 0 < H) (hb : ∀ i, H ≤ b i)
    {w : Vec d} (hw : w ∈ Submodule.span ℝ (Set.range v))
    (hsol : ∀ i, vecDot (v i) w = (b i)⁻¹) :
    w ≠ 0 ∧ vecEuclideanNorm w ≤ Real.sqrt (2 * d) / H ∧
      H / Real.sqrt (2 * d) ≤ (vecEuclideanNorm w)⁻¹ := by
  have hsize : ((Fintype.card ι : ℝ) - 1) * ε < 1 := hsmall.trans_lt (by norm_num)
  have hcard := card_le_of_abs_dot_small v hunit hε hpair hsize
  have hA : ∀ i, |(b i)⁻¹| ≤ H⁻¹ := fun i => by
    rw [abs_of_pos (inv_pos.mpr (hH.trans_le (hb i)))]
    exact inv_anti₀ hH (hb i)
  obtain ⟨w', hw', hsol', hn⟩ := exists_mem_span_dot_eq_norm_le_sqrt v hunit hε hpair
    hsmall (fun i => (b i)⁻¹) (inv_nonneg.mpr hH.le) hA
  have he : w = w' := eq_of_mem_span_of_vecDot_eq hw hw' fun i => by rw [hsol, hsol']
  rw [← he, ← div_eq_mul_inv] at hn
  have hne : w ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h := hsol i
    rw [h0, vecDot_eq_dotProduct, dotProduct_zero] at h
    exact (inv_pos.mpr (hH.trans_le (hb i))).ne h
  have hpos : 0 < vecEuclideanNorm w :=
    lt_of_le_of_ne (vecEuclideanNorm_nonneg w)
      (Ne.symm fun h => hne (vecEuclideanNorm_eq_zero_iff.mp h))
  have hbound : vecEuclideanNorm w ≤ Real.sqrt (2 * d) / H := by
    refine hn.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) hH.le)
    exact_mod_cast Nat.mul_le_mul_left 2 hcard
  refine ⟨hne, hbound, ?_⟩
  have h := inv_anti₀ hpos hbound
  rwa [inv_div] at h

/-- Splitting of a vector `n` into its component `w` in the span of the normals and the
component `e` orthogonal to all of them, with `|w| ^ 2 ≤ 2 card δ ^ 2` when `|v i ⬝ n| ≤ δ`. -/
theorem exists_normal_decomposition (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsmall : ((Fintype.card ι : ℝ) - 1) * ε ≤ 1 / 2)
    (n : Vec d) {δ : ℝ} (hdot : ∀ i, |vecDot (v i) n| ≤ δ) :
    ∃ w e : Vec d, n = w + e ∧ w ∈ Submodule.span ℝ (Set.range v) ∧
      (∀ i, vecDot (v i) e = 0) ∧ vecDot n e = vecEuclideanNorm e ^ 2 ∧
      vecEuclideanNorm w ^ 2 ≤ 2 * (Fintype.card ι : ℝ) * δ ^ 2 ∧
      vecEuclideanNorm e ^ 2 = vecEuclideanNorm n ^ 2 - vecEuclideanNorm w ^ 2 := by
  obtain ⟨w, ⟨hw, hsol⟩, -⟩ := existsUnique_mem_span_vecDot_eq v hunit hε hpair
    (hsmall.trans_lt (by norm_num)) (fun i => vecDot (v i) n)
  have horth : ∀ i, vecDot (v i) (n - w) = 0 := fun i => by
    rw [vecDot_eq_dotProduct, dotProduct_sub, sub_eq_zero]
    exact (hsol i).symm
  have hwe : vecDot w (n - w) = 0 := vecDot_eq_zero_of_mem_span horth hw
  have hsplit : n = w + (n - w) := (add_sub_cancel w n).symm
  refine ⟨w, n - w, hsplit, hw, horth, ?_, ?_, ?_⟩
  · conv_lhs => arg 1; rw [hsplit]
    rw [← vecDot_self_eq_sq]
    simp only [vecDot_eq_dotProduct] at hwe ⊢
    rw [add_dotProduct, hwe, zero_add]
  · have hsq := vecEuclideanNorm_sq_le_of_mem_span v hunit hε hpair hw hsol
    have hB : ∑ i, vecDot (v i) n ^ 2 ≤ (Fintype.card ι : ℝ) * δ ^ 2 := by
      have h : ∀ i, vecDot (v i) n ^ 2 ≤ δ ^ 2 := fun i =>
        sq_le_sq.mpr ((hdot i).trans (le_abs_self δ))
      refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hhalf : (1 / 2 : ℝ) * vecEuclideanNorm w ^ 2 ≤
        (1 - ((Fintype.card ι : ℝ) - 1) * ε) * vecEuclideanNorm w ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hsmall]) (sq_nonneg _)
    linarith only [hhalf, hsq, hB]
  · have h := vecEuclideanNorm_add_sq w (n - w)
    rw [← hsplit, hwe] at h
    linarith only [h]

/-- A unit normal `n` nearly orthogonal to the selected normals (`2 card δ ^ 2 ≤ 1 / 100`) has a
component `e` orthogonal to all of them with `|e| ≥ 0.99`; in particular there are fewer than `d`
selected normals (Section 7 of an earlier version, (E2), "so the projection `e` onto `ker N` has length at least
`0.99`; in particular `m < d`"). -/
theorem exists_tangential_part_of_small_dots (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsmall : ((Fintype.card ι : ℝ) - 1) * ε ≤ 1 / 2)
    (n : Vec d) (hn : vecEuclideanNorm n = 1) {δ : ℝ}
    (hdot : ∀ i, |vecDot (v i) n| ≤ δ)
    (hδ : 2 * (Fintype.card ι : ℝ) * δ ^ 2 ≤ 1 / 100) :
    ∃ e : Vec d, n - e ∈ Submodule.span ℝ (Set.range v) ∧ (∀ i, vecDot (v i) e = 0) ∧
      99 / 100 ≤ vecEuclideanNorm e ∧ vecEuclideanNorm e ≤ 1 ∧
      vecDot n e = vecEuclideanNorm e ^ 2 ∧ Fintype.card ι < d := by
  obtain ⟨w, e, hsplit, hw, horth, hne, hwsq, hesq⟩ :=
    exists_normal_decomposition v hunit hε hpair hsmall n hdot
  rw [hn, one_pow] at hesq
  have hlow : 99 / 100 ≤ vecEuclideanNorm e := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (vecEuclideanNorm_nonneg e) ?_
    rw [hesq]
    linarith only [hwsq, hδ]
  have hup : vecEuclideanNorm e ≤ 1 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_one ?_
    rw [hesq, one_pow]
    exact sub_le_self _ (sq_nonneg _)
  have he0 : e ≠ 0 := by
    intro h
    rw [h, vecEuclideanNorm_zero_vec] at hlow
    norm_num at hlow
  have hli := linearIndependent_of_abs_dot_small v hunit hε hpair
    (hsmall.trans_lt (by norm_num))
  refine ⟨e, ?_, horth, hlow, hup, hne,
    card_lt_of_linearIndependent_of_orthogonal hli he0 horth⟩
  rw [hsplit, add_sub_cancel_right]
  exact hw

/-- A unit normal nearly orthogonal to the selected normals has a unit tangential direction with
dot product at most `-0.99` against it. -/
theorem exists_unit_tangent_of_small_dots (v : ι → Vec d)
    (hunit : ∀ i, vecEuclideanNorm (v i) = 1) {ε : ℝ}
    (hpair : Pairwise fun i j => |vecDot (v i) (v j)| ≤ ε)
    (hsmall : ((Fintype.card ι : ℝ) - 1) * ε ≤ 1 / 2)
    (n : Vec d) (hn : vecEuclideanNorm n = 1) {δ : ℝ}
    (hdot : ∀ i, |vecDot (v i) n| ≤ δ)
    (hδ : 2 * (Fintype.card ι : ℝ) * δ ^ 2 ≤ 1 / 100) :
    ∃ z : Vec d, vecEuclideanNorm z = 1 ∧ (∀ i, vecDot (v i) z = 0) ∧
      vecDot n z ≤ -(99 / 100 : ℝ) := by
  obtain ⟨hpair', hsmall'⟩ := pairwise_max_zero hpair hsmall
  obtain ⟨e, -, horth, hlow, -, hne, -⟩ := exists_tangential_part_of_small_dots v hunit
    (le_max_right ε 0) hpair' hsmall' n hn hdot hδ
  have hpos : 0 < vecEuclideanNorm e := lt_of_lt_of_le (by norm_num) hlow
  refine ⟨(-(vecEuclideanNorm e)⁻¹) • e, ?_, fun i => ?_, ?_⟩
  · rw [vecEuclideanNorm_smul, abs_neg, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_mul_cancel₀ hpos.ne'
  · have h := horth i
    rw [vecDot_eq_dotProduct] at h ⊢
    rw [dotProduct_smul, h, smul_zero]
  · have h : vecDot n ((-(vecEuclideanNorm e)⁻¹) • e) = -vecEuclideanNorm e := by
      rw [vecDot_eq_dotProduct, dotProduct_smul, ← vecDot_eq_dotProduct, hne, smul_eq_mul,
        neg_mul, sq, inv_mul_cancel_left₀ hpos.ne']
    rw [h]
    exact neg_le_neg hlow

end IsotropicDrift.Foundations
