/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SobolevAdapt.WeakProduct
public import PDEFoundation.Sobolev.W1p.Basic
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import PDEFoundation.Measure.FiniteVectorConvergence

/-! # Sobolev multipliers

The gauge fields in Section 2 of an earlier version.
On finite-measure domains the zero-trace product uses the Dirichlet Sobolev
inequality and Hölder. The product on a full `H¹` space uses the additional
integrability of the input value, as supplied on the manuscript's cubes.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.SobolevAdapt

open PDE MeasureTheory Filter
open scoped ENNReal Topology

/-- On a finite-measure domain, a Sobolev representative with exponent at
least two also represents an `H¹` function. -/
noncomputable def w1pToH1 {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    (hfin : volume U ≠ ⊤) (hp : 2 ≤ p) (a : W1pFunction U p) : H1Function U :=
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hfin.lt_top⟩
  { toFun := a.toFun
    grad := a.grad
    memL2 := a.memLp.mono_exponent hp
    gradMemL2 := fun i => (a.gradMemLp i).mono_exponent hp
    hasWeakGradient := a.hasWeakGradient }

/-- The `H¹` product when the value of the second factor has the Hölder
integrability required to multiply the gradient of the first factor. -/
noncomputable def mulH1 {d : ℕ} {U : Set (Vec d)} {p q : ℝ≥0∞}
    [ENNReal.HolderTriple p q 2] (hU : IsOpen U) (hfin : volume U ≠ ⊤) (hp : 2 ≤ p)
    (a : W1pFunction U p) (ha : MemLpOn U ∞ a.toFun)
    (u : H1Function U) (hu : MemLpOn U q u.toFun) : H1Function U where
  toFun := fun x => a.toFun x * u.toFun x
  grad := fun x i => a.toFun x * u.grad x i + u.toFun x * a.grad x i
  memL2 := (ha.fun_mul u.memL2)
  gradMemL2 := fun i =>
    (ha.fun_mul (u.gradMemL2 i)).add (hu.fun_mul (a.gradMemLp i))
  hasWeakGradient := hasWeakGradientOn_mul hU (w1pToH1 hfin hp a) u

/-- The critical Dirichlet embedding for the representative value. -/
theorem memLp_sobolevConjugate_two_of_h10 {d : ℕ} (hd : 3 ≤ d) {U : Set (Vec d)}
    (u : H10Function U) :
    MemLpOn U (ENNReal.ofReal (sobolevConjugate d 2)) u.toH1Function.toFun := by
  have h := eLpNormOn_sobolevConjugate_two_le_euclideanFieldELpNormOn hd u
  exact lt_of_le_of_lt h (ENNReal.mul_lt_top ENNReal.coe_lt_top
    u.toH1Function.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_lt_top)

private theorem approx_toFun_tendsto_of_h10 {d : ℕ} (hd : 3 ≤ d) {U : Set (Vec d)}
    (hU : IsOpen U) (hfin : volume U ≠ ⊤) (u : H10Function U) {q : ℝ≥0∞}
    (hq : q ≤ ENNReal.ofReal (sobolevConjugate d 2)) :
    Tendsto (fun n => eLpNorm (fun x => u.toH1Function.toFun x - u.approx n x)
      q (volumeOn U)) atTop (𝓝 0) := by
  let v (n : ℕ) := H10Function.ofContDiff hU (u.approx_smooth n)
    (u.approx_hasCompactSupport n) (u.approx_support_subset n)
  let s := ENNReal.ofReal (sobolevConjugate d 2)
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hfin.lt_top⟩
  have hgrad := tendsto_eLpNorm_vecEuclideanNorm_sub_zero_of_coordinate
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (F := fun n => (v n).toH1Function.grad) (G := u.toH1Function.grad)
    (fun n i => ((v n).toH1Function.gradMemL2 i).aestronglyMeasurable.sub
      (u.toH1Function.gradMemL2 i).aestronglyMeasurable)
    u.tendsto_approx_grad
  have hs : Tendsto (fun n => eLpNorm (fun x => u.approx n x - u.toH1Function.toFun x)
      s (volumeOn U)) atTop (𝓝 0) := by
    have hb := ENNReal.Tendsto.const_mul (a := (zeroBoundarySobolevConstantTwo d : ℝ≥0∞))
      hgrad (Or.inr ENNReal.coe_ne_top)
    rw [mul_zero] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => bot_le) (fun n =>
        eLpNormOn_sobolevConjugate_two_le_euclideanFieldELpNormOn hd (Ch4Infra.h10Sub (v n) u))
  by_cases hq0 : q = 0
  · have hzero (n : ℕ) : eLpNorm (fun x => u.toH1Function.toFun x - u.approx n x)
        q (volumeOn U) = 0 := by
      rw [hq0]
      exact eLpNorm_exponent_zero (u.toH1Function.memL2.aestronglyMeasurable.sub
        ((v n).toH1Function.memL2.aestronglyMeasurable))
    simpa only [hzero] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  have hpow : (volumeOn U) Set.univ ^ (1 / q.toReal - 1 / s.toReal) ≠ ⊤ := by
    have hsTop : s ≠ ⊤ := ENNReal.ofReal_ne_top
    have hqPos : 0 < q.toReal := ENNReal.toReal_pos hq0 (ne_top_of_le_ne_top hsTop hq)
    have hle := ENNReal.toReal_mono hsTop hq
    refine (ENNReal.rpow_lt_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le hqPos hle)) (measure_ne_top _ _)).ne
  have hb := ENNReal.Tendsto.mul_const hs (Or.inr hpow)
  rw [zero_mul] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
    (fun n => ?_)
  rw [eLpNorm_sub_swap]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq
    (((v n).toH1Function.memL2.aestronglyMeasurable).sub u.toH1Function.memL2.aestronglyMeasurable)

private theorem memH10_mul_of_exponent {d : ℕ} (hd : 3 ≤ d) {U : Set (Vec d)}
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 2]
    (hU : IsOpen U) (hfin : volume U ≠ ⊤) (hp : 2 ≤ p)
    (hq : q ≤ ENNReal.ofReal (sobolevConjugate d 2))
    (a : W1pFunction U p) (ha : MemLpOn U ∞ a.toFun) (u : H10Function U) :
    MemH10 U (fun x => a.toFun x * u.toH1Function.toFun x) := by
  let : IsFiniteMeasure (volumeOn U) :=
    ⟨by simpa only [volumeOn, Measure.restrict_apply_univ] using hfin.lt_top⟩
  let v (n : ℕ) := H10Function.ofContDiff hU (u.approx_smooth n)
    (u.approx_hasCompactSupport n) (u.approx_support_subset n)
  let w := mulH1 hU hfin hp a ha u.toH1Function
    ((memLp_sobolevConjugate_two_of_h10 hd u).mono_exponent hq)
  let F (n : ℕ) := mulH1 hU hfin hp a ha (v n).toH1Function
    ((memLp_sobolevConjugate_two_of_h10 hd (v n)).mono_exponent hq)
  change MemH10 U w.toFun
  refine memH10_of_tendsto_H1 hU w F (fun n => ?_) ?_ ?_
  · refine ⟨Ch4Infra.toH10OfCompact hU (F n) (u.approx_support_subset n)
      (u.approx_hasCompactSupport n) (fun x _ hx => ?_), rfl⟩
    change a.toFun x * u.approx n x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · have ht := u.tendsto_approx.congr fun n => eLpNorm_sub_swap _ _
    refine (tendsto_eLpNorm_mul_zero (r := 2) (by norm_num) ha ht).congr fun n => ?_
    congr 1
    funext x
    exact mul_sub _ _ _
  · intro i
    have ht := (u.tendsto_approx_grad i).congr fun n => eLpNorm_sub_swap _ _
    have h₁ := tendsto_eLpNorm_mul_zero (r := 2) (by norm_num) ha ht
    have h₂ := tendsto_eLpNorm_mul_zero (r := 2) (by norm_num) (a.gradMemLp i)
      (approx_toFun_tendsto_of_h10 hd hU hfin u hq)
    have hsum := h₁.add h₂
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le) (fun n => ?_)
    have heq : (fun x => w.grad x i - (F n).grad x i) =
        (fun x => a.toFun x * (u.toH1Function.grad x i - (v n).toH1Function.grad x i)) +
        (fun x => a.grad x i * (u.toH1Function.toFun x - u.approx n x)) := by
      funext x
      simp only [w, F, mulH1, Pi.add_apply, v, H10Function.ofContDiff_toFun]
      ring
    rw [heq]
    exact eLpNorm_add_le (by norm_num)

/-- The Hölder exponents for multiplying a `2d` derivative into `L²`. -/
theorem holderTriple_two_mul_dim (d : ℕ) (hd : 3 ≤ d) :
    ENNReal.HolderTriple (ENNReal.ofReal (2 * d))
      (ENNReal.ofReal (2 * d / ((d : ℝ) - 1))) 2 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (2 : ℝ) * d := by positivity
  have hq : 0 < (2 : ℝ) * d / ((d : ℝ) - 1) := div_pos hp (by linarith)
  constructor
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hq.le)]
  congr 1
  rw [inv_div]
  field_simp
  ring

/-- A bounded `W^{1,2d}` coefficient multiplies `H¹₀` on an open
finite-measure domain. In particular this applies on every bounded open domain. -/
theorem memH10_mul {d : ℕ} (hd : 3 ≤ d) {U : Set (Vec d)} (hU : IsOpen U)
    (hfin : volume U ≠ ⊤) (a : W1pFunction U (ENNReal.ofReal (2 * d)))
    (ha : MemLpOn U ∞ a.toFun) (u : H10Function U) :
    MemH10 U (fun x => a.toFun x * u.toH1Function.toFun x) := by
  let : ENNReal.HolderTriple (ENNReal.ofReal (2 * d))
      (ENNReal.ofReal (2 * d / ((d : ℝ) - 1))) 2 := holderTriple_two_mul_dim d hd
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  apply memH10_mul_of_exponent (q := ENNReal.ofReal (2 * d / ((d : ℝ) - 1)))
    hd hU hfin _ _ a ha u
  · rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · apply ENNReal.ofReal_le_ofReal
    unfold sobolevConjugate
    rw [mul_comm (2 : ℝ) (d : ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

end IsotropicDrift.Foundations.SobolevAdapt
