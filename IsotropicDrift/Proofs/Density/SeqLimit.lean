/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Limits of sequences with geometrically decaying increments

If `|m_{n+1} - m_n| ≤ c_n` and `c_{n+1} ≤ c_n / 2`, then `m_n` converges to a limit `L`
with `|m_n - L| ≤ 2 c_n` (the tail sums in Section 15).
-/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

private theorem tail_bound {m c : ℕ → ℝ} (hc : ∀ n, c (n + 1) ≤ c n / 2)
    (hstep : ∀ n, |m (n + 1) - m n| ≤ c n) (n : ℕ) :
    ∀ N, |m (n + N) - m n| ≤ 2 * c n - 2 * c (n + N) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := hstep (n + N)
    have h2 := hc (n + N)
    have h3 : |m (n + (N + 1)) - m n| ≤ |m (n + N) - m n| + c (n + N) := by
      calc
        _ = |(m (n + N + 1) - m (n + N)) + (m (n + N) - m n)| := by
          rw [← add_assoc]
          congr 1
          ring
        _ ≤ |m (n + N + 1) - m (n + N)| + |m (n + N) - m n| := abs_add_le _ _
        _ ≤ _ := by linarith only [h1]
    rw [← add_assoc] at *
    linarith only [h3, ih, h2]

private theorem tendsto_zero_of_halving {c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n)
    (hc : ∀ n, c (n + 1) ≤ c n / 2) : Tendsto c atTop (𝓝 0) := by
  have hle : ∀ n, c n ≤ c 0 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc
        c (n + 1) ≤ c n / 2 := hc n
        _ ≤ c 0 * (1 / 2) ^ n * (1 / 2) := by linarith only [ih]
        _ = _ := by ring
  have h0 : Tendsto (fun n : ℕ => c 0 * (1 / 2 : ℝ) ^ n) atTop (𝓝 (c 0 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at h0
  exact squeeze_zero hc0 hle h0

/-- A sequence with geometrically decaying increments converges, with tail bound `2 c_n`. -/
theorem exists_limit_of_halving_steps {m c : ℕ → ℝ} (hc0 : ∀ n, 0 ≤ c n)
    (hc : ∀ n, c (n + 1) ≤ c n / 2) (hstep : ∀ n, |m (n + 1) - m n| ≤ c n) :
    ∃ L, Tendsto m atTop (𝓝 L) ∧ ∀ n, |m n - L| ≤ 2 * c n := by
  have hz := tendsto_zero_of_halving hc0 hc
  have hcau : CauchySeq m := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (hz.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))).exists
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Real.dist_eq]
    have := tail_bound hc hstep N j
    linarith only [this, hN, hc0 (N + j)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨L, hL, fun n => ?_⟩
  have hlim : Tendsto (fun N => |m (n + N) - m n|) atTop (𝓝 |L - m n|) :=
    ((hL.comp (tendsto_atTop_mono (fun N => Nat.le_add_left N n) tendsto_id)).sub_const _).abs
  have hle : |L - m n| ≤ 2 * c n := by
    refine le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
    have := tail_bound hc hstep n N
    linarith only [this, hc0 (n + N)]
  rwa [abs_sub_comm] at hle

end IsotropicDrift.Construction

end
