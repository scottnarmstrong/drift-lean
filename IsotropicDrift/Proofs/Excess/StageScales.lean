/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Proofs.Excess.NearIdentity
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Basic
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Foundations.EnergyCore.ScaleBudget
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Enlargement.ScaleBounds

/-! # The base scale of Section 12

"The base scale is so large that all constants are absorbed": the finitely many conditions on the
scales used in the proof of Proposition `p.energy`, and their validity for large base exponents. -/

public section

open Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The conditions on the scales. `A` collects the dimensional constants, `B` is the base of the
stage-dependent exponential factors. -/
structure StageScales {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (A B cDepth cNext : ℝ) : Prop where
  base : 40 ≤ S.mBase
  hole : gHole S ≤ 1 / 100000000
  const : ∀ n, A ≤ S.r n ^ (K.tau α / (10000 * d))
  poly : ∀ n, A * (S.m n : ℝ) ^ (10 * (d : ℝ) + 10) ≤ S.r n ^ (K.tau α / (10000 * d))
  depth : ∀ n, cDepth ^ (n + 1) ≤ S.r n ^ (K.tau α / 1000)
  stage : ∀ n : ℕ, (2 : ℝ) ^ (B * ((n : ℝ) + 10) ^ 2) ≤ S.r n ^ (K.tau α / 10000)
  payNext : ∀ n,
    S.r n ^ (K.tau α / 100) * (S.r n ^ (-(1.2 * K.tau α)) +
        2 * S.r n ^ (-K.tau α / 2) * S.eps n + cNext * S.r n ^ (-(2.55 * K.tau α)) +
        S.r n ^ (2 * K.delta1 α - K.tau α / 8) * S.eps n) ≤ S.eps (n + 1) / 2
  payPrev : ∀ n,
    S.r n ^ (K.tau α / 100) * (S.r n ^ (-(1.025 * K.tau α)) +
        S.r n ^ (-K.tau α / 2) * S.eps n + S.r n ^ (-(1.43 * K.tau α))) ≤ S.eps n / 2

theorem scale_r_pos {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (n : ℕ) :
    0 < S.r n := by
  unfold ScaleParameters.r
  positivity

theorem scale_one_le_r {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (n : ℕ) :
    1 ≤ S.r n := by
  unfold ScaleParameters.r
  exact one_le_pow₀ (by norm_num)

theorem excess_scale_m_mono {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) :
    Monotone S.m := by
  intro i j hij
  simp only [ScaleParameters.m, mShifted_eq_exponent]
  exact (Scales.exponent_strictMono (K.tau_pos S.one_lt_alpha) S.one_le_mBase).monotone
    (Nat.add_le_add_right hij 2)

theorem scale_r_mono {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) :
    Monotone S.r := fun _ _ h => by
  unfold ScaleParameters.r
  exact pow_le_pow_right₀ (by norm_num) (excess_scale_m_mono S h)

private theorem eventually_const_mul_m_rpow {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α)
    (A : ℝ) {e s : ℝ} (hs : 0 < s) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → ∀ n,
      A * (S.m n : ℝ) ^ e ≤ S.r n ^ s := by
  obtain ⟨M, H⟩ := ScaleParameters.eventually_m_rpow_le_r_rpow K hα (e + 1) hs
  refine ⟨max M ⌈A⌉₊, fun S hS n => le_trans ?_ (H S ((le_max_left _ _).trans hS) n)⟩
  have hbase : S.mBase ≤ S.m n := by
    simp only [ScaleParameters.m, mShifted_eq_exponent]
    exact (Nat.le_add_right _ _).trans
      (Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (n + 2))
  have hAm : A ≤ (S.m n : ℝ) :=
    (Nat.le_ceil A).trans (by exact_mod_cast ((le_max_right _ _).trans hS).trans hbase)
  have hm1 : (1 : ℝ) ≤ S.m n := by exact_mod_cast S.one_le_mBase.trans hbase
  have hm0 : (0 : ℝ) < S.m n := zero_lt_one.trans_le hm1
  rw [Real.rpow_add hm0, Real.rpow_one, mul_comm ((S.m n : ℝ) ^ e)]
  exact mul_le_mul_of_nonneg_right hAm (Real.rpow_nonneg hm0.le _)

/-- All the conditions hold for large base exponents. -/
theorem eventually_stageScales {K : DimensionalConstants d} {α : ℝ} (hd : 3 ≤ d) (hα : 1 < α)
    (A B cDepth cNext : ℝ) (hNext : 0 ≤ cNext) :
    ∀ᶠ m in atTop, ∀ S : ScaleParameters K α, S.mBase = m → StageScales S A B cDepth cNext := by
  have hτ := K.tau_pos hα
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : 0 < K.tau α / (10000 * d) := div_pos hτ (mul_pos (by norm_num) hd0)
  obtain ⟨M1, H1⟩ := enlargement_gHole_threshold (d := d) (K := K) hα
    (ε := 1 / 100000000) (by norm_num)
  obtain ⟨M2, H2⟩ := ScaleParameters.eventually_const_le_r_rpow K hα A hs
  obtain ⟨M3, H3⟩ := eventually_const_mul_m_rpow (K := K) hα A
    (e := 10 * (d : ℝ) + 10) hs
  obtain ⟨M4, H4⟩ := ScaleParameters.eventually_stage_pow_le_r_rpow K hα cDepth
    (show 0 < K.tau α / 1000 by positivity)
  obtain ⟨M5, H5⟩ := ScaleParameters.eventually_two_rpow_stage_le_r_rpow K hα B
    (show 0 < K.tau α / 10000 by positivity)
  obtain ⟨M6, H6⟩ := Foundations.EnergyCore.next_side_scale_payment (K := K) hd hα cNext hNext
  obtain ⟨M7, H7⟩ := Foundations.EnergyCore.previous_side_scale_payment (K := K) hα
  filter_upwards [eventually_ge_atTop 40, eventually_ge_atTop M1, eventually_ge_atTop M2,
    eventually_ge_atTop M3, eventually_ge_atTop M4, eventually_ge_atTop M5,
    eventually_ge_atTop M6, eventually_ge_atTop M7] with m h0 h1 h2 h3 h4 h5 h6 h7 S hS
  subst hS
  have hL : ∀ n, S.bigL n ≤ 3 * S.r n ^ (K.tau α / 2) := by
    intro n
    have hi := ((Scales.entrance_a hτ K.tau_bounds.1 h0).1 (n + 2)).2
    have hle := (Scales.exponent_strictMono hτ S.one_le_mBase).monotone (Nat.le_succ (n + 2))
    rw [Scales.radius, Scales.scaleRatio, pow_sub₀ (3 : ℝ) (by norm_num) hle] at hi
    simpa only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent,
      ScaleParameters.bigL, div_eq_mul_inv, Nat.add_assoc] using hi
  exact ⟨h0, H1 S h1, H2 S h2, H3 S h3, H4 S h4, H5 S h5,
    fun n => H6 S h6 n (hL n), H7 S h7⟩

end IsotropicDrift.Construction

end
