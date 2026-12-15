/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackTools.TestFunctions
public import PDEFoundation.Sobolev.H1.Basic
import IsotropicDrift.Foundations.HarnackCore.LevelGradient
import IsotropicDrift.Foundations.SobolevAdapt.ChainRule
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Weak chain rule for the test powers

The positive floor and cap in Section 9 make the
outer functions Lipschitz. The weak gradient vanishes at the corner.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools

private theorem exists_lipschitzOnWith_rpow_Ici {a p : ℝ} (ha : 0 < a) (hp : p ≤ 1) :
    ∃ K : NNReal, LipschitzOnWith K (fun x : ℝ => x ^ p) (Ici a) := by
  let B := |p| * a ^ (p - 1)
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ha.le _)
  refine ⟨Real.toNNReal B, ?_⟩
  apply (convex_Ici a).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun x => p * x ^ (p - 1))
    (fun x hx => (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hx).ne')).hasDerivWithinAt)
  intro x hx
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal _ hB, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (ha.le.trans hx) _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx (sub_nonpos.mpr hp))
    (abs_nonneg _)

private theorem exists_lipschitzOnWith_rpow_Icc {a N : ℝ} (ha : 0 < a) (haN : a < N) (p : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (fun x : ℝ => x ^ p) (Icc a N) := by
  by_cases hp : p ≤ 1
  · obtain ⟨K, hK⟩ := exists_lipschitzOnWith_rpow_Ici ha hp
    exact ⟨K, hK.mono Icc_subset_Ici_self⟩
  let B := |p| * N ^ (p - 1)
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (ha.trans haN).le _)
  refine ⟨Real.toNNReal B, ?_⟩
  apply (convex_Icc a N).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun x => p * x ^ (p - 1))
    (fun x hx => (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hx.1).ne')).hasDerivWithinAt)
  intro x hx
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal _ hB, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (ha.le.trans hx.1) _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (ha.le.trans hx.1) hx.2 (sub_nonneg.mpr (le_of_not_ge hp))) (abs_nonneg _)

private theorem exists_lipschitzWith_clamped_rpow {a p : ℝ} (ha : 0 < a) (hp : p ≤ 1) :
    ∃ K : NNReal, LipschitzWith K (fun x : ℝ => max x a ^ p) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_rpow_Ici ha hp
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  refine (hK.dist_le_mul _ (le_max_right x a) _ (le_max_right y a)).trans ?_
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  simpa only [NNReal.coe_one, one_mul, id_eq] using (LipschitzWith.id.max_const a).dist_le_mul x y

private theorem exists_lipschitzWith_clamped_capped_rpow {a N : ℝ} (ha : 0 < a) (haN : a < N)
    (p : ℝ) : ∃ K : NNReal, LipschitzWith K (fun x : ℝ => max x a * min (max x a) N ^ (p - 1)) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_rpow_Icc ha haN p
  let P (x : ℝ) := min (max x a) N
  have hP : LipschitzWith 1 P := (LipschitzWith.id.max_const a).min_const N
  have hp : ∀ x, P x ∈ Icc a N := fun x => ⟨le_min (le_max_right x a) haN.le, min_le_right _ _⟩
  have hfirst : LipschitzWith K (fun x : ℝ => P x ^ p) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hK.dist_le_mul _ (hp x) _ (hp y)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one, one_mul] using hP.dist_le_mul x y)
        K.coe_nonneg)
  have hpos : LipschitzWith 1 (fun x : ℝ => max (x - N) 0) := by
    have hsub : LipschitzWith 1 (fun x : ℝ => x - N) :=
      LipschitzWith.of_dist_le_mul fun x y => by rw [dist_sub_right, NNReal.coe_one, one_mul]
    exact hsub.max_const 0
  have he (x : ℝ) : max x a * min (max x a) N ^ (p - 1) =
      P x ^ p + N ^ (p - 1) * max (x - N) 0 := by
    by_cases hx : x ≤ N
    · simp only [P, min_eq_left (max_le hx haN.le), max_eq_right (sub_nonpos.mpr hx), mul_zero, add_zero]
      conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add (ha.trans_le (le_max_right x a)),
        Real.rpow_one]
    · have hx' : N ≤ x := (lt_of_not_ge hx).le
      rw [show P x = N from min_eq_right (hx'.trans (le_max_left x a)),
        max_eq_left (haN.le.trans hx'), min_eq_right hx', max_eq_left (sub_nonneg.mpr hx')]
      rw [show N ^ p = N * N ^ (p - 1) by
        conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add (ha.trans haN), Real.rpow_one]]
      ring
  let c := Real.toNNReal (N ^ (p - 1))
  have hc : (c : ℝ) = N ^ (p - 1) := Real.coe_toNNReal _ (Real.rpow_nonneg (ha.trans haN).le _)
  have htail : LipschitzWith c (fun x : ℝ => N ^ (p - 1) * max (x - N) 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (ha.trans haN).le _), hc]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hpos.dist_le_mul x y)
      (Real.rpow_nonneg (ha.trans haN).le _)
  refine ⟨K + c, ?_⟩
  rw [funext he]
  exact hfirst.add htail

private theorem exists_power_test_lipschitz {a N : ℝ} (ha : 0 < a) (haN : a < N) (t : ℝ) :
    (∃ K : NNReal, LipschitzWith K (fun x => testG t N (max x a))) ∧
    (∃ K : NNReal, LipschitzWith K (fun x => testZ t N (max x a))) := by
  by_cases ht : t < 1
  · simpa only [testG, testZ, ht, ↓reduceIte] using
      And.intro (exists_lipschitzWith_clamped_rpow ha (p := t - 1) (by linarith only [ht]))
        (exists_lipschitzWith_clamped_rpow ha (p := t / 2) (by linarith only [ht]))
  · simp only [testG, testZ, ht, ↓reduceIte]
    constructor
    · have e : t - 1 - 1 = t - 2 := by ring
      simpa only [e] using exists_lipschitzWith_clamped_capped_rpow ha haN (t - 1)
    · have e : t / 2 - 1 = (t - 2) / 2 := by ring
      simpa only [e] using exists_lipschitzWith_clamped_capped_rpow ha haN (t / 2)

/-- The two powers in Section 9 are admissible Sobolev compositions with the
stated weak gradients, including the level where the cap is reached. -/
theorem exists_power_compositions {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ⊤) (u : H1Function U)
    {a N t : ℝ} (ha : 0 < a) (haN : a < N) (hlow : ∀ᵐ x ∂volume.restrict U, a < u.toFun x) :
    ∃ G Z : H1Function U,
      (∀ᵐ x ∂volume.restrict U, G.toFun x = testG t N (u.toFun x) ∧
        Z.toFun x = testZ t N (u.toFun x) ∧
        G.grad x = testG' t N (u.toFun x) • u.grad x ∧
        Z.grad x = testZ' t N (u.toFun x) • u.grad x) := by
  obtain ⟨⟨KG, hG⟩, ⟨KZ, hZ⟩⟩ := exists_power_test_lipschitz ha haN t
  let G := SobolevAdapt.compLipschitz hU u hG (Or.inr hfin)
  let Z := SobolevAdapt.compLipschitz hU u hZ (Or.inr hfin)
  refine ⟨G, Z, ?_⟩
  filter_upwards [hlow, ae_grad_eq_zero_on_level hU hfin u N] with x hx hlevel
  refine ⟨congrArg (testG t N) (max_eq_left hx.le), congrArg (testZ t N) (max_eq_left hx.le),
    ?_, ?_⟩
  all_goals
    by_cases hN : u.toFun x = N
    · funext i
      simp only [G, Z, SobolevAdapt.compLipschitz, hlevel hN, smul_zero, Pi.zero_apply, mul_zero]
    · have he (P : ℝ → ℝ) : (fun y => P (max y a)) =ᶠ[𝓝 (u.toFun x)] P :=
        (lt_mem_nhds hx).mono fun y hy => congrArg P (max_eq_left hy.le)
      first
      | change (deriv (fun y => testG t N (max y a)) (u.toFun x)) • u.grad x = _
        rw [(he (testG t N)).deriv_eq, (hasDerivAt_testG (ha.trans hx) hN).deriv]
      | change (deriv (fun y => testZ t N (max y a)) (u.toFun x)) • u.grad x = _
        rw [(he (testZ t N)).deriv_eq, (hasDerivAt_testZ (ha.trans hx) hN).deriv]

end IsotropicDrift.Foundations.HarnackCore

end
