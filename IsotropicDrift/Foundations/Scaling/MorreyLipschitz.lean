/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.MorreySobolev
public import IsotropicDrift.Foundations.Scaling.HolderNorm

/-! # The Lipschitz endpoint of Morrey

Lipschitz representatives from buffered balls agree wherever their domains
overlap. A subdivision of each line segment keeps the local Lipschitz
constant on the entire convex domain.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE MeasureTheory Set Filter
open scoped ENNReal

variable {d : ℕ}

private theorem holder_one_of_cover {ι : Type*} {U : Set (Vec d)} {V : ι → Set (Vec d)}
    {v : Vec d → ℝ} {K : ℝ} (hU : Convex ℝ U)
    (ho : ∀ i, IsOpen (V i)) (hc : U ⊆ ⋃ i, V i)
    (hv : ∀ i, EuclideanHolderSeminormLE (V i) v 1 K) :
    EuclideanHolderSeminormLE U v 1 K := by
  intro x hx y hy
  let S := segment ℝ x y
  have hS : S ⊆ U := hU.segment_subset hx hy
  have hcompact : IsCompact S := by
    dsimp only [S]
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨δ, hδ, hsmall⟩ := lebesgue_number_lemma_of_metric hcompact ho (hS.trans hc)
  obtain ⟨m, hm⟩ := exists_nat_gt (‖x - y‖ / δ)
  have hmpos : 0 < (m : ℝ) := (div_nonneg (norm_nonneg _) hδ.le).trans_lt hm
  let t (j : ℕ) := (j : ℝ) / m
  let w (j : ℕ) := x + t j • (y - x)
  have hw₀ : w 0 = x := by simp [w, t]
  have hwm : w m = y := by simp [w, t, hmpos.ne']
  have hwS {j : ℕ} (hj : j ≤ m) : w j ∈ S := by
    change x + t j • (y - x) ∈ segment ℝ x y
    apply (convex_segment (𝕜 := ℝ) x y).add_smul_sub_mem (left_mem_segment ℝ x y)
      (right_mem_segment ℝ x y)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hmpos.le,
      (div_le_one₀ hmpos).mpr (Nat.cast_le.mpr hj)⟩
  have hstep (j : ℕ) : w (j + 1) - w j = (m : ℝ)⁻¹ • (y - x) := by
    have ht : t (j + 1) - t j = (m : ℝ)⁻¹ := by
      simp only [t, Nat.cast_add, Nat.cast_one, add_div, one_div]
      ring
    dsimp only [w]
    rw [add_sub_add_left_eq_sub, ← sub_smul, ht]
  have hnear (j : ℕ) : w (j + 1) ∈ Metric.ball (w j) δ := by
    rw [Metric.mem_ball, dist_eq_norm, hstep, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hmpos), norm_sub_rev, ← div_eq_inv_mul]
    exact (div_lt_iff₀ hmpos).mpr (by
      have h := (div_lt_iff₀ hδ).mp hm
      simpa only [mul_comm] using h)
  have hterm (j : ℕ) (hj : j ∈ Finset.range m) :
      dist (v (w j)) (v (w (j + 1))) ≤
        K * ((m : ℝ)⁻¹ * vecEuclideanNorm (x - y)) := by
    obtain ⟨i, hi⟩ := hsmall (w j) (hwS (Finset.mem_range.mp hj).le)
    have he := hv i (w (j + 1)) (hi (hnear j)) (w j) (hi (Metric.mem_ball_self hδ))
    rw [hstep, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hmpos),
      vecEuclideanNorm_sub_comm y x, Real.rpow_one] at he
    simpa only [dist_comm (v (w j)) (v (w (j + 1))), Real.dist_eq] using he
  rw [Real.rpow_one, ← Real.dist_eq, ← hw₀, ← hwm]
  calc
    _ ≤ ∑ j ∈ Finset.range m, dist (v (w j)) (v (w (j + 1))) :=
      dist_le_range_sum_dist (fun j => v (w j)) m
    _ ≤ ∑ _j ∈ Finset.range m, K * ((m : ℝ)⁻¹ * vecEuclideanNorm (x - y)) :=
      Finset.sum_le_sum hterm
    _ = K * vecEuclideanNorm (w 0 - w m) := by
      rw [hw₀, hwm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hmpos.ne']

/-- A W¹∞ function on an open convex set has a Euclidean Lipschitz
representative. This applies to full balls and cubes at every scale. -/
theorem exists_lipschitz_on_convex_of_w1p_top (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Convex ℝ U →
      ∀ u : W1pFunction U ∞, ∃ v : Vec d → ℝ, v =ᵐ[volumeOn U] u.toFun ∧
        EuclideanHolderSeminormLE U v 1
          (C * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) ∞ (volumeOn U)).toReal) := by
  classical
  obtain ⟨C, hC, hrule⟩ := exists_holder_on_halfBall_of_w1p hd
    (show (d : ℝ≥0∞) < ∞ by finiteness)
  refine ⟨C, hC, ?_⟩
  intro U hU hconv u
  let K := C * (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) ∞ (volumeOn U)).toReal
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlocal (x : U) : ∃ r : ℝ, 0 < r ∧ euclideanBall x.val r ⊆ U := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x x.property
    exact ⟨r, hr, (euclideanBall_subset_supBall hr).trans hball⟩
  choose r hr hrU using hlocal
  let V (x : U) := euclideanBall x.val (r x / 2)
  have hVopen (x : U) : IsOpen (V x) := isOpen_euclideanBall _ _
  have hVcenter (x : U) : x.val ∈ V x := center_mem_euclideanBall _ (half_pos (hr x))
  have hVU (x : U) : V x ⊆ U := (euclideanBall_mono (half_pos (hr x)).le
    (by linarith only [hr x])).trans (hrU x)
  have hcover : U ⊆ ⋃ x : U, V x := fun x hx => mem_iUnion.mpr
    ⟨⟨x, hx⟩, hVcenter ⟨x, hx⟩⟩
  have hp (x : U) : ∃ f : Vec d → ℝ, f =ᵐ[volumeOn (V x)] u.toFun ∧
      EuclideanHolderSeminormLE (V x) f 1 K := by
    let ux := u.restrict (isOpen_euclideanBall x.val (r x)) (hrU x)
    obtain ⟨f, hfae, hf⟩ := hrule x.val (r x) (hr x) ux
    simp only [ENNReal.toReal_top, div_zero, sub_zero] at hf
    refine ⟨f, hfae, hf.mono_const ?_⟩
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact ENNReal.toReal_mono u.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono (hrU x) le_rfl))
  choose f hf hLip using hp
  obtain ⟨v, hvae, hmatch⟩ := exists_ae_eq_of_continuous_representatives
    hVopen hVcenter hVU (fun i => (hLip i).continuousOn zero_lt_one hK) hf
  refine ⟨v, hvae, holder_one_of_cover hconv hVopen hcover ?_⟩
  intro i x hx y hy
  rw [hmatch i hx, hmatch i hy]
  exact hLip i x hx y hy

end IsotropicDrift.Foundations.Scaling
