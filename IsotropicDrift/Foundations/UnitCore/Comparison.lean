/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Sobolev.H1.Mean
import IsotropicDrift.Foundations.Truncation.PositivePart
import IsotropicDrift.Foundations.Truncation.CompositionTrace
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds

/-!
# Bounds from zero-trace testing

The exterior collar in Section 13, has zero drift. Cutting at
levels that already bound the solution on the drift support gives uniform
bounds on the whole repair ball using interior values and Sobolev trace.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift Truncation

variable {d : ℕ} {W : Set (Vec d)} {a : CoeffField d} {F : Vec d → Vec d}

private theorem ae_le_of_flux_zero_above (hd : 3 ≤ d) (hW : IsOpen W) (hfin : volume W ≠ ∞)
    {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ᵐ x ∂volumeOn W, ∀ v : Vec d,
      κ * vecNormSq v ≤ vecDot v (matVecMul (a x) v))
    {u : H1Function W} (hu : IsWeakDivergenceFormH10SolutionOn a W u 0 F)
    {k : ℝ} (htrace : MemH10 W (fun x => max (u x - k) 0))
    (hF : ∀ᵐ x ∂volumeOn W, k < u x → F x = 0) :
    ∀ᵐ x ∂volumeOn W, u x ≤ k := by
  let φ := ofMemH10 hW (positivePart hW hfin u k) htrace
  have hgrad (x : Vec d) : φ.grad x = {y | k < u y}.indicator u.grad x := rfl
  obtain ⟨hint, heq⟩ := hu φ
  have hzero : ∫ x in W, vecDot (F x) (φ.grad x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hF] with x hx
    by_cases h : k < u x
    · simp [hx h, vecDot]
    · rw [hgrad, indicator_of_notMem (show x ∉ {y | k < u y} from h)]
      simp [vecDot]
  have hflux : ∫ x in W, vecDot (matVecMul (a x) (u.grad x)) (φ.grad x) = 0 := by
    simpa only [Pi.zero_apply, zero_mul, integral_zero, hzero, sub_zero] using heq
  have henergy : κ * ‖φ.gradMemL2.toHilbertVectorLp‖ ^ 2 ≤ 0 := by
    rw [← hflux, ← setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp φ.gradMemL2,
      ← integral_const_mul]
    refine integral_mono_ae
      ((integrableOn_vecNormSq_of_memVectorL2On φ.gradMemL2).const_mul κ)
      hint.flux_integrable ?_
    filter_upwards [hell] with x hx
    rw [hgrad]
    by_cases h : k < u x
    · rw [indicator_of_mem (show x ∈ {y | k < u y} from h), vecDot_comm]
      exact hx _
    · rw [indicator_of_notMem (show x ∉ {y | k < u y} from h)]
      simp [vecNormSq, vecDot]
  have hn : ‖φ.gradMemL2.toHilbertVectorLp‖ = 0 := by
    by_contra h
    exact (not_lt_of_ge henergy) (mul_pos hκ (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))))
  filter_upwards [ae_eq_zero_of_grad_norm_zero hd φ hn] with x hx
  change max (u x - k) 0 = 0 at hx
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx)

/-- Negating the unknown and flux preserves the homogeneous weak equation. -/
theorem neg_divergence_form [IsFiniteMeasure (volumeOn W)] {u : H1Function W}
    (hu : IsWeakDivergenceFormH10SolutionOn a W u 0 F) :
    IsWeakDivergenceFormH10SolutionOn a W (H1Function.const 0 - u) 0 (fun x => -F x) := by
  intro φ
  obtain ⟨hi, he⟩ := hu φ
  have hdif (x : Vec d) :
      vecDot (matVecMul (a x) ((H1Function.const 0 - u).grad x)) (φ.grad x) =
        -vecDot (matVecMul (a x) (u.grad x)) (φ.grad x) := by
    change vecDot ((a x).mulVec (0 - u.grad x)) (φ.grad x) = _
    rw [zero_sub, Matrix.mulVec_neg]
    simp only [vecDot, matVecMul_apply, Matrix.mulVec, dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hFneg (x : Vec d) : vecDot (-F x) (φ.grad x) = -vecDot (F x) (φ.grad x) := by
    simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  refine ⟨⟨?_, hi.source_integrable, ?_⟩, ?_⟩
  · exact hi.flux_integrable.neg.congr (Eventually.of_forall fun x => (hdif x).symm)
  · exact hi.forcing_integrable.neg.congr (Eventually.of_forall fun x => (hFneg x).symm)
  · simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] at he
    simp only [hdif, hFneg, Pi.zero_apply, zero_mul, integral_zero, zero_sub, integral_neg,
      he, neg_neg]

/-- Interior bounds on the drift support propagate to the whole domain by
testing the equation at those levels (Section 13). -/
theorem ae_mem_Icc_of_unit_trace_of_drift_support (hd : 3 ≤ d) (hW : IsOpen W)
    (hfin : volume W ≠ ∞) {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ᵐ x ∂volumeOn W, ∀ v : Vec d,
      κ * vecNormSq v ≤ vecDot v (matVecMul (a x) v))
    {u : H1Function W}
    (hu : IsWeakDivergenceFormH10SolutionOn a W u 0 (fun x => u x • F x))
    (htrace : MemH10 W (fun x => u x - 1)) {l k : ℝ} (hl : l ≤ 1) (hk : 1 ≤ k)
    (hF : ∀ᵐ x ∂volumeOn W, F x ≠ 0 → u x ∈ Icc l k) :
    ∀ᵐ x ∂volumeOn W, u x ∈ Icc l k := by
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hfin
  have hL (c : ℝ) : LipschitzWith 1 (fun t : ℝ => t - c) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right]
  obtain ⟨q, hq, _⟩ := exists_h10_comp_of_trace_one hW hfin u htrace
    ((hL k).max_const 0) (max_eq_right (sub_nonpos.mpr hk))
  have hup := ae_le_of_flux_zero_above hd hW hfin hκ hell hu ⟨q, hq⟩ ?_
  · let v : H1Function W := H1Function.const 0 - u
    have hLneg : LipschitzWith 1 (fun t : ℝ => -t - -l) := by
      have hn : LipschitzWith 1 (fun t : ℝ => -t) := LipschitzWith.id.neg
      simpa only [mul_one, Function.comp_def] using (hL (-l)).comp hn
    obtain ⟨p, hp, _⟩ := exists_h10_comp_of_trace_one hW hfin u htrace
      (hLneg.max_const 0) (max_eq_right (sub_nonpos.mpr (neg_le_neg hl)))
    have hv : MemH10 W (fun x => max (v x - -l) 0) := by
      refine ⟨p, hp.trans ?_⟩
      funext x
      change max (-u x - -l) 0 = max ((0 - u x) - -l) 0
      rw [zero_sub]
    have hlo := ae_le_of_flux_zero_above hd hW hfin hκ hell (neg_divergence_form hu) hv ?_
    · filter_upwards [hlo, hup] with x hx hy
      change 0 - u x ≤ -l at hx
      exact ⟨by linarith only [hx], hy⟩
    · filter_upwards [hF] with x hx h
      change -l < 0 - u x at h
      have hzero : F x = 0 := by
        by_contra hne
        exact (not_le_of_gt (show u x < l by linarith only [h])) (hx hne).1
      simp only [hzero, smul_zero, neg_zero]
  · filter_upwards [hF] with x hx h
    have hzero : F x = 0 := by
      by_contra hne
      exact (not_le_of_gt h) (hx hne).2
    rw [hzero, smul_zero]

end IsotropicDrift.Foundations.UnitCore
