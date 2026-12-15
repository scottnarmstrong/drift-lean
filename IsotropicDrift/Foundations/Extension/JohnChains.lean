/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.JohnPaths
public import IsotropicDrift.Foundations.Extension.ChainAverages

/-!
# Fixed-ratio chains on a John path

Section 4 of an earlier version. Discretize the part of a John path between
times (t/2) and (t), comparing concentric-scale endpoint means with
a gradient integral over a ball about the source point.
-/

public section

open MeasureTheory Set Metric PDE

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

/-- One dyadic step on a John path costs the first-order scaled integral
of the gradient in the ball of radius (2t) about the initial point. -/
theorem exists_abs_average_sub_average_le_john_step (d : ℕ) {c : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {V : Set (Vec d)} {T t : ℝ}, 0 < t → t ≤ T → ∀
      {x : Vec d} {γ : ℝ → Vec d}, γ 0 = x → LipschitzOnWith 1 γ (Icc 0 T) →
      (∀ s ∈ Icc 0 T, c * s ≤ infDist (γ s) Vᶜ) →
      ∀ u : W1pFunction V 1,
        |integralAverage (ball (γ (t / 2)) (c * (t / 2) / 8)) u.toFun -
          integralAverage (ball (γ t) (c * t / 8)) u.toFun| ≤
          K * (t / t ^ d) * ∫ y in ball x (2 * t) ∩ V, vecEuclideanNorm (u.grad y) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / c)
  have hN₀ : 0 < (N : ℝ) := (div_pos (by norm_num) hc).trans hN
  let K := ((c / 8) ^ d)⁻¹ * ((2 : ℝ) ^ d * Real.sqrt (d : ℝ)) *
    ((6 * (N : ℝ) + 9) * (c / 8))
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro V T t ht htT x γ h₀ hlip hdep u
  let r := c * t / 8
  let D := ball x (2 * t) ∩ V
  let s (k : Fin (N + 1)) : ℝ := t / 2 + (k.val : ℝ) * (t / (2 * N))
  have hr : 0 < r := by dsimp [r]; positivity
  have hfrac : 0 ≤ t / (2 * (N : ℝ)) := by positivity
  have hst (k : Fin (N + 1)) : t / 2 ≤ s k ∧ s k ≤ t := by
    have hk : (k.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hfrac), ?_⟩
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hk hfrac) _).trans_eq
      (by field_simp; ring)
  have hseq (k : Fin (N + 1)) : s k ∈ Icc 0 T :=
    ⟨(half_pos ht).le.trans (hst k).1, (hst k).2.trans htT⟩
  let z := γ ∘ s
  have hz₀ : z 0 = γ (t / 2) := by
    simp only [z, Function.comp_apply, s, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
  have hz₁ : z (Fin.last N) = γ t := by
    apply congrArg γ
    dsimp only [s]
    simp only [Fin.val_last]
    field_simp
    ring
  have htstep : t / (2 * (N : ℝ)) ≤ r := by
    have h := (div_le_iff₀ hc).mp hN.le
    apply (div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mpr
    have hmul := mul_le_mul_of_nonneg_right h ht.le
    dsimp only [r]
    nlinarith only [hmul]
  have hzstep (k : Fin N) : dist (z k.castSucc) (z k.succ) ≤ r := by
    have h := hlip.dist_le_mul (s k.castSucc) (hseq _) (s k.succ) (hseq _)
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
    have he : s k.castSucc - s k.succ = -(t / (2 * (N : ℝ))) := by
      simp only [s, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [he, abs_neg, abs_of_nonneg hfrac] at h
    exact h.trans htstep
  have hzD (k : Fin (N + 1)) : ball (z k) (3 * r / 2) ⊆ D := by
    have hxd := hlip.dist_le_mul (s k) (hseq k) 0 ⟨le_rfl, ht.le.trans htT⟩
    rw [h₀, NNReal.coe_one, one_mul, Real.dist_eq, sub_zero, abs_of_nonneg (hseq k).1] at hxd
    have hdr := hdep (s k) (hseq k)
    have hclr : 3 * r / 2 ≤ infDist (z k) Vᶜ := by
      calc
        _ ≤ c * (t / 2) := by dsimp [r]; nlinarith only [mul_pos hc ht]
        _ ≤ c * s k := mul_le_mul_of_nonneg_left (hst k).1 hc.le
        _ ≤ _ := hdr
    have hrt : r ≤ t / 8 := by dsimp [r]; nlinarith [mul_le_of_le_one_left ht.le hc₁]
    intro y hy
    have hyd := mem_ball.mp hy
    refine ⟨mem_ball.mpr ((dist_triangle y (z k) x).trans_lt ?_), ?_⟩
    · change dist y (z k) + dist (γ (s k)) x < 2 * t
      linarith only [hyd, hxd, (hst k).2, hrt, ht]
    · exact ball_infDist_compl_subset (ball_subset_ball hclr hy)
  have hsmall : ball (z 0) (r / 2) ⊆ D := (ball_subset_ball (by linarith)).trans (hzD 0)
  have hlarge : ball (z (Fin.last N)) r ⊆ D :=
    (ball_subset_ball (by linarith)).trans (hzD _)
  have h := abs_average_sub_average_le_of_cubeChain z hr le_rfl
    (show r / 2 ≤ r by linarith) inter_subset_right hsmall hlarge hzD hzstep u
  rw [hz₀, hz₁] at h
  have hr₂ : r / 2 = c * (t / 2) / 8 := by dsimp [r]; ring
  rw [hr₂] at h
  refine h.trans_eq ?_
  have he : r = (c / 8) * t := by dsimp [r]; ring
  change (r ^ d)⁻¹ * _ * (2 * (c * (t / 2) / 8) + 2 * r + (6 * N + 6) * r) * _ = _
  rw [← hr₂, he, mul_pow, mul_inv_rev]
  dsimp only [K, D]
  ring

end IsotropicDrift.Foundations.Extension
