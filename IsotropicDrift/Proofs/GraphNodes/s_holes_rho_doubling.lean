/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# Graph node `s.holes#rho-doubling`

Section 7: the upper window end `ϱ_k = r_{k-1}^{-2.25τ} r_k` of generation `k` satisfies
`ϱ_k ≥ r̂_β` for every label of generation `k`, `ϱ_{k+1} ≥ 2 ϱ_k` for every `k ≥ 0`, and
`∑_{k ≤ n} ϱ_k ≤ 2 ϱ_n`.

`ScaleParameters.mShifted j` is `m_{j-2}`, so `r_{k-1} = 3^{mShifted (k+1)}` also at `k = 0`.
"Base scale large" is `m_{-2} ≥ 40` and `r_0^{τ/4} ≥ 3`; the last theorem states it for every
large base exponent.
-/

@[expose] public section

namespace IsotropicDrift.GraphNodes

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- `ϱ_k = r_{k-1}^{-2.25τ} r_k` (Section 7), with `r_{-1}` at `k = 0`. -/
noncomputable def graphNodeRho (S : ScaleParameters K α) (k : ℕ) : ℝ :=
  ((3 : ℝ) ^ S.mShifted (k + 1)) ^ (-(2.25 * K.tau α)) * (3 : ℝ) ^ S.mShifted (k + 2)

theorem graphNodeRho_pos (S : ScaleParameters K α) (k : ℕ) : 0 < graphNodeRho S k :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity)

/-- For `k ≥ 1`, `ϱ_k = r_{k-1}^{-2.25τ} r_k` in the stage indices. -/
theorem graphNodeRho_eq (S : ScaleParameters K α) {k : ℕ} (hk : 1 ≤ k) :
    graphNodeRho S k = S.r (k - 1) ^ (-(2.25 * K.tau α)) * S.r k := by
  unfold graphNodeRho ScaleParameters.r ScaleParameters.m
  rw [show k - 1 + 2 = k + 1 by omega]

/-- `ϱ_k ≥ r̂_β` for every label `β` of generation `k` of an admissible hierarchy. -/
theorem graphNode_cRad_mul_radius_le_rho {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) {β : Label d} (hβ : β ∈ H) :
    cRad d * β.radius ≤ graphNodeRho S β.generation := by
  have h9 : 9 ≤ β.generation := (hH.1.1 β hβ).2.1
  rw [graphNodeRho_eq S (le_trans (by norm_num) h9)]
  exact (hH.2.2.1 β hβ).2

/-- `ϱ_{k+1} ≥ 2 ϱ_k` for every `k ≥ 0`, when `m_{-2} ≥ 40` and `r_0^{τ/4} ≥ 3`. -/
theorem graphNode_two_mul_rho_le (S : ScaleParameters K α) (hm : 40 ≤ S.mBase)
    (hbase : 3 ≤ S.r 0 ^ (K.tau α / 4)) (k : ℕ) :
    2 * graphNodeRho S k ≤ graphNodeRho S (k + 1) := by
  have ht : 0 < K.tau α := K.tau_pos S.one_lt_alpha
  have htm : K.tau α ≤ 1 / 128 := (K.tau_bounds (α := α)).1
  have hexp : ∀ j, S.mShifted j = Scales.exponent (K.tau α) S.mBase j :=
    fun j => Construction.mShifted_eq_exponent S j
  have hmono : Monotone S.mShifted := by
    intro i j hij
    rw [hexp, hexp]
    exact (Scales.exponent_strictMono ht S.one_le_mBase).monotone hij
  -- the three radii `a = r_{k-1} ≤ b = r_k ≤ c = r_{k+1}`
  set a : ℝ := (3 : ℝ) ^ S.mShifted (k + 1) with ha
  set b : ℝ := (3 : ℝ) ^ S.mShifted (k + 2) with hb
  set c : ℝ := (3 : ℝ) ^ S.mShifted (k + 3) with hc
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hb1 : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hab : a ≤ b := pow_le_pow_right₀ (by norm_num) (hmono (Nat.le_succ _))
  have hr0b : S.r 0 ≤ b :=
    pow_le_pow_right₀ (by norm_num) (hmono (show 0 + 2 ≤ k + 2 by omega))
  have hr00 : 0 ≤ S.r 0 := by unfold ScaleParameters.r; positivity
  have hent : ∀ j, ((3 : ℝ) ^ S.mShifted j) ^ (K.tau α / 2) * (3 : ℝ) ^ S.mShifted j ≤
        (3 : ℝ) ^ S.mShifted (j + 1) ∧
      (3 : ℝ) ^ S.mShifted (j + 1) ≤
        3 * ((3 : ℝ) ^ S.mShifted j) ^ (K.tau α / 2) * (3 : ℝ) ^ S.mShifted j := by
    intro j
    have hi := (Scales.entrance_a ht htm hm).1 j
    have hr : Scales.radius (K.tau α) S.mBase j = (3 : ℝ) ^ S.mShifted j := by
      rw [Scales.radius, hexp]
    have hs : Scales.scaleRatio (K.tau α) S.mBase j =
        (3 : ℝ) ^ S.mShifted (j + 1) / (3 : ℝ) ^ S.mShifted j := by
      rw [Scales.scaleRatio, pow_sub₀ (3 : ℝ) (by norm_num)
        ((Scales.exponent_strictMono ht S.one_le_mBase).monotone (Nat.le_succ j)),
        ← div_eq_mul_inv, hexp, hexp]
    rw [hr, hs] at hi
    have h0 : (0 : ℝ) < (3 : ℝ) ^ S.mShifted j := by positivity
    exact ⟨(le_div_iff₀ h0).mp hi.1, (div_le_iff₀ h0).mp hi.2⟩
  have hlow : b ^ (K.tau α / 2) * b ≤ c := (hent (k + 2)).1
  have hup : b ≤ 3 * a ^ (K.tau α / 2) * a := (hent (k + 1)).2
  -- `L_{k-1} ≤ 3 b^{τ/2}`
  have hL : b ≤ 3 * b ^ (K.tau α / 2) * a :=
    hup.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha0.le hab (by positivity)) (by norm_num)) ha0.le)
  set s : ℝ := 2.25 * K.tau α with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 / 50 := by rw [hs]; linarith only [htm]
  -- `a^{-s} ≤ (3 b^{τ/2})^s b^{-s}`
  have h1 : a ^ (-s) ≤ (3 * b ^ (K.tau α / 2)) ^ s * b ^ (-s) := by
    have hX : 0 < 3 * b ^ (K.tau α / 2) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hb0 _)
    have h := Real.rpow_le_rpow_of_nonpos (div_pos hb0 hX)
      ((div_le_iff₀ hX).mpr (by rw [mul_comm a]; exact hL)) (neg_nonpos.mpr hs0)
    rw [Real.div_rpow hb0.le hX.le, Real.rpow_neg hX.le, div_inv_eq_mul] at h
    rwa [mul_comm]
  -- `2 (3 b^{τ/2})^s ≤ b^{τ/2}`
  have h2 : 2 * (3 * b ^ (K.tau α / 2)) ^ s ≤ b ^ (K.tau α / 2) := by
    have h3s : (3 : ℝ) ^ s ≤ 3 / 2 := by
      have h50 : (3 : ℝ) ^ s ≤ (3 : ℝ) ^ ((1 : ℝ) / 50) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
      have h51 : (3 : ℝ) ^ ((1 : ℝ) / 50) ≤ 3 / 2 := by
        have h := Real.rpow_le_rpow (z := (1 : ℝ) / 50) (by norm_num : (0 : ℝ) ≤ 3)
          (show (3 : ℝ) ≤ (3 / 2) ^ (50 : ℕ) by norm_num) (by norm_num)
        rwa [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
          show ((50 : ℕ) : ℝ) * (1 / 50) = 1 by norm_num, Real.rpow_one] at h
      exact h50.trans h51
    have hq : 3 ≤ b ^ (K.tau α / 4) :=
      hbase.trans (Real.rpow_le_rpow hr00 hr0b (by positivity))
    have hbs : (b ^ (K.tau α / 2)) ^ s ≤ b ^ (K.tau α / 4) := by
      rw [← Real.rpow_mul hb0.le]
      refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
      have h := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ K.tau α / 2 by positivity)
      linarith only [h, ht]
    have hsq : b ^ (K.tau α / 4) * b ^ (K.tau α / 4) = b ^ (K.tau α / 2) := by
      rw [← Real.rpow_add hb0]
      ring_nf
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hb0.le _)]
    have hq0 : 0 ≤ b ^ (K.tau α / 4) := Real.rpow_nonneg hb0.le _
    calc 2 * ((3 : ℝ) ^ s * (b ^ (K.tau α / 2)) ^ s)
        = (2 * (3 : ℝ) ^ s) * (b ^ (K.tau α / 2)) ^ s := (mul_assoc _ _ _).symm
      _ ≤ 3 * b ^ (K.tau α / 4) := by
          exact mul_le_mul (by linarith only [h3s]) hbs
            (Real.rpow_nonneg (Real.rpow_nonneg hb0.le _) _) (by norm_num)
      _ ≤ b ^ (K.tau α / 4) * b ^ (K.tau α / 4) := mul_le_mul_of_nonneg_right hq hq0
      _ = b ^ (K.tau α / 2) := hsq
  change 2 * (a ^ (-s) * b) ≤ b ^ (-s) * c
  calc 2 * (a ^ (-s) * b)
      ≤ 2 * ((3 * b ^ (K.tau α / 2)) ^ s * b ^ (-s) * b) := by
        gcongr
    _ = b ^ (-s) * ((2 * (3 * b ^ (K.tau α / 2)) ^ s) * b) := by ring
    _ ≤ b ^ (-s) * (b ^ (K.tau α / 2) * b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hb0.le)
          (Real.rpow_nonneg hb0.le _)
    _ ≤ b ^ (-s) * c := mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hb0.le _)

/-- A sequence of nonnegative terms which at least doubles has partial sums at most twice the
last term. -/
theorem graphNode_sum_le_two_mul_of_doubling {f : ℕ → ℝ} (h0 : 0 ≤ f 0)
    (h : ∀ k, 2 * f k ≤ f (k + 1)) (n : ℕ) : ∑ k ∈ Finset.range (n + 1), f k ≤ 2 * f n := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    linarith only [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, h n]

/-- `∑_{k ≤ n} ϱ_k ≤ 2 ϱ_n`. -/
theorem graphNode_sum_rho_le (S : ScaleParameters K α) (hm : 40 ≤ S.mBase)
    (hbase : 3 ≤ S.r 0 ^ (K.tau α / 4)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), graphNodeRho S k ≤ 2 * graphNodeRho S n :=
  graphNode_sum_le_two_mul_of_doubling (graphNodeRho_pos S 0).le
    (graphNode_two_mul_rho_le S hm hbase) n

/-- **`s.holes#rho-doubling`** (Section 7), for every large base exponent: `ϱ_k` bounds
`r̂_β` on generation `k`, `ϱ_{k+1} ≥ 2 ϱ_k` for all `k ≥ 0`, and `∑_{k ≤ n} ϱ_k ≤ 2 ϱ_n`. -/
theorem graphNode_s_holes_rho_doubling (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase →
      (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H → ∀ β ∈ H,
        cRad d * β.radius ≤ graphNodeRho S β.generation) ∧
      (∀ k : ℕ, 2 * graphNodeRho S k ≤ graphNodeRho S (k + 1)) ∧
      ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), graphNodeRho S k ≤ 2 * graphNodeRho S n := by
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 3
    (show 0 < K.tau α / 4 by have := K.tau_pos hα; positivity)
  refine ⟨max 40 M, fun S hS => ?_⟩
  have hm : 40 ≤ S.mBase := (le_max_left _ _).trans hS
  have hbase : 3 ≤ S.r 0 ^ (K.tau α / 4) := hM S ((le_max_right _ _).trans hS) 0
  exact ⟨fun _ _ hH _ hβ => graphNode_cRad_mul_radius_le_rho hH hβ,
    graphNode_two_mul_rho_le S hm hbase, graphNode_sum_rho_le S hm hbase⟩

end IsotropicDrift.GraphNodes

end
