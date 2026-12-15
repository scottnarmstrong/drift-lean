/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import IsotropicDrift.Foundations.Truncation.PositivePart
import IsotropicDrift.Foundations.UnitCore.Comparison

/-!
# Weak comparison with a supersolution

The positive-part test allows the supersolution sign of a padded
conductor potential to serve in the maximum principle on a punctured
repair domain. No boundary continuity is required.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Filter Set

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift Truncation

variable {d : ℕ} {U : Set (Vec d)} {a : CoeffField d}

/-- Weak maximum principle with a supersolution and a zero-trace
positive-part test. This is the sign version of the comparison in
Section 13, usable for padded conductors. -/
theorem ae_le_of_supersolution_trace_order (hd : 3 ≤ d) (hU : IsOpen U)
    (hfin : volume U ≠ ⊤) {κ M : ℝ} (hκ : 0 < κ) (ha : IsBoundedCoercive a U κ M)
    {u b : H1Function U}
    (hu : IsWeakDivergenceFormH10SolutionOn a U u 0 0)
    (hb : ∀ φ : H10Function U, (∀ᵐ x ∂volumeOn U, 0 ≤ φ x) →
      0 ≤ ∫ x in U, vecDot (matVecMul (a x) (b.grad x)) (φ.grad x))
    (htrace : MemH10 U (fun x => max (u x - b x) 0)) :
    ∀ᵐ x ∂volumeOn U, u x ≤ b x := by
  let w := u - b
  have htrace' : MemH10 U (positivePart hU hfin w 0).toFun := by
    change MemH10 U (fun x => max (u x - b x - 0) 0)
    simpa only [sub_zero] using htrace
  let φ := ofMemH10 hU (positivePart hU hfin w 0) htrace'
  have hval (x : Vec d) : φ x = max (u x - b x) 0 := by
    change max (u x - b x - 0) 0 = _
    rw [sub_zero]
  have hgrad (x : Vec d) : φ.grad x = {y | 0 < w y}.indicator w.grad x := rfl
  have hφ : ∀ᵐ x ∂volumeOn U, 0 ≤ φ x := Eventually.of_forall fun x =>
    (hval x).symm ▸ le_max_right _ _
  have hle := hb φ hφ
  obtain ⟨hint, heq⟩ := hu φ
  have he (x : Vec d) :
      vecDot (matVecMul (a x) (w.grad x)) (φ.grad x) =
        vecDot (matVecMul (a x) (u.grad x)) (φ.grad x) -
          vecDot (matVecMul (a x) (b.grad x)) (φ.grad x) := by
    change vecDot ((a x).mulVec (u.grad x - b.grad x)) (φ.grad x) = _
    rw [Matrix.mulVec_sub]
    simp only [vecDot, matVecMul_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib]
  have hflux : (∫ x in U, vecDot (matVecMul (a x) (w.grad x)) (φ.grad x)) ≤ 0 := by
    have hbint := integrableOn_vecDot_of_memVectorL2On
      (ha.memVectorL2On_matVecMul b.gradMemL2) φ.gradMemL2
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub, neg_zero, vecDot, Finset.sum_const_zero] at heq
    simp_rw [he]
    rw [integral_sub hint.flux_integrable hbint]
    exact sub_nonpos.mpr (heq.trans_le hle)
  have henergy : κ * ‖φ.gradMemL2.toHilbertVectorLp‖ ^ 2 ≤
      ∫ x in U, vecDot (matVecMul (a x) (w.grad x)) (φ.grad x) := by
    rw [← setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp φ.gradMemL2, ← integral_const_mul]
    refine integral_mono_ae ((integrableOn_vecNormSq_of_memVectorL2On φ.gradMemL2).const_mul κ)
      (integrableOn_vecDot_of_memVectorL2On (ha.memVectorL2On_matVecMul w.gradMemL2) φ.gradMemL2) ?_
    filter_upwards [ha.coercive] with x hx
    rw [hgrad]
    by_cases hh : 0 < w x
    · rw [indicator_of_mem (show x ∈ {y | 0 < w y} from hh), vecDot_comm]
      exact hx _
    · rw [indicator_of_notMem (show x ∉ {y | 0 < w y} from hh)]
      simp [vecNormSq, vecDot]
  have hn : ‖φ.gradMemL2.toHilbertVectorLp‖ = 0 := by
    by_contra h
    exact (not_lt_of_ge (henergy.trans hflux))
      (mul_pos hκ (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))))
  filter_upwards [ae_eq_zero_of_grad_norm_zero hd φ hn] with x hx
  rw [show φ.toH1Function.toFun x = max (u x - b x) 0 from hval x] at hx
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx)

/-- Compare both signs of a harmonic function to the same supersolution. -/
theorem ae_abs_le_of_supersolution (hd : 3 ≤ d) (hU : IsOpen U)
    (hfin : volume U ≠ ⊤) {κ M : ℝ} (hκ : 0 < κ) (ha : IsBoundedCoercive a U κ M)
    {u b : H1Function U}
    (hu : IsWeakDivergenceFormH10SolutionOn a U u 0 0)
    (hb : ∀ φ : H10Function U, (∀ᵐ x ∂volumeOn U, 0 ≤ φ x) →
      0 ≤ ∫ x in U, vecDot (matVecMul (a x) (b.grad x)) (φ.grad x))
    (hpos : MemH10 U (fun x => max (u x - b x) 0))
    (hneg : MemH10 U (fun x => max (-u x - b x) 0)) :
    ∀ᵐ x ∂volumeOn U, |u x| ≤ b x := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  let v := (H1Function.const 0 : H1Function U) - u
  have he : (fun x : Vec d => -(0 : Vec d → Vec d) x) = 0 := funext fun x => neg_zero
  have hv : IsWeakDivergenceFormH10SolutionOn a U v 0 0 := by
    simpa only [he] using neg_divergence_form hu
  have hvx (x : Vec d) : v x = -u x := zero_sub _
  have ht : MemH10 U (fun x => max (v x - b x) 0) := by
    simpa only [hvx] using hneg
  filter_upwards [ae_le_of_supersolution_trace_order hd hU hfin hκ ha hu hb hpos,
    ae_le_of_supersolution_trace_order hd hU hfin hκ ha hv hb ht] with x hu hv
  rw [hvx] at hv
  exact abs_le.mpr ⟨neg_le.mp hv, hu⟩

end IsotropicDrift.Foundations.UnitCore
