/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
import IsotropicDrift.Foundations.CoarseGrained.H10Linear
import IsotropicDrift.Foundations.MainDeduction.EquationScale
import IsotropicDrift.Foundations.PoincareForms.ZeroPoincareCube
import IsotropicDrift.Foundations.Params.Exponents
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Module
import PDEFoundation.Sobolev.H1.Pairing

/-! The constant-coefficient correction in Section 5.
Both the Hölder and Sobolev cases use the same correction estimate for an L² source. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.MainDeduction

open PDE

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

private theorem dot_sub_left (a b c : Vec d) : vecDot (a - b) c = vecDot a c - vecDot b c := by
  simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem dot_smul_one (k : ℝ) (a b : Vec d) :
    vecDot (matVecMul (k • (1 : Mat d)) a) b = k * vecDot a b := by
  change vecDot ((k • (1 : Mat d)).mulVec a) b = _
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem dot_zero_left (v : Vec d) : vecDot 0 v = 0 := by
  simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

private theorem constant_weak (w : H1Function U) (φ : H10Function U) {k : ℝ}
    {F : Vec d → ℝ}
    (h : IsWeakSolution U (fun _ => k • (1 : Mat d)) 0 F w) :
    k * (∫ x in U, vecDot (w.grad x) (φ.grad x)) = ∫ x in U, F x * φ.toFun x := by
  simpa only [dot_smul_one, integral_const_mul, Pi.zero_apply, dot_zero_left, zero_mul,
    integral_zero, add_zero] using (h φ).2.2.2

/-- Two solutions with the same trace have a zero-trace difference solving
the Poisson equation in Section 5. The function and its gradient
are both compared almost everywhere on the domain. -/
theorem constant_solution_difference {g : W1pFunction U p} {w uhom : H1Function U}
    {σ ρbar ahom : ℝ} (hσ : 0 < σ) (ha : 0 < ahom) {f : Vec d → ℝ}
    (hw : HasBoundaryValues w g) (hu : HasBoundaryValues uhom g)
    (hws : IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 (fun x => ρbar * f x) w)
    (hus : IsWeakSolution U (fun _ => ahom • (1 : Mat d)) 0 f uhom) :
    ∃ v : H10Function U,
      v.toFun =ᵐ[volume.restrict U] (fun x => w.toFun x - uhom.toFun x) ∧
      v.grad =ᵐ[volume.restrict U] (fun x => w.grad x - uhom.grad x) ∧
      IsWeakSolution U (fun _ => (1 : Mat d)) 0 (fun x => (ρbar / σ - 1 / ahom) * f x)
        v.toH1Function := by
  obtain ⟨w₀, hwv, hwg⟩ := hw
  obtain ⟨u₀, huv, hug⟩ := hu
  obtain ⟨v, hv⟩ := Foundations.exists_h10_sub w₀ u₀
  have hvv : v.toFun =ᵐ[volume.restrict U] (fun x => w.toFun x - uhom.toFun x) := by
    filter_upwards [hwv, huv] with x hx hy
    rw [hv, H1Function.sub_toFun]
    change w₀.toFun x - u₀.toFun x = _
    rw [← hx, ← hy, sub_sub_sub_cancel_right]
  have hvg : v.grad =ᵐ[volume.restrict U] (fun x => w.grad x - uhom.grad x) := by
    filter_upwards [hwg, hug] with x hx hy
    rw [hv, H1Function.sub_grad]
    change w₀.grad x - u₀.grad x = _
    rw [← hx, ← hy, sub_sub_sub_cancel_right]
  refine ⟨v, hvv, hvg, fun φ => ?_⟩
  have hW := integrableOn_vecDot_of_memVectorL2On w.gradMemL2 φ.toH1Function.gradMemL2
  have hH := integrableOn_vecDot_of_memVectorL2On uhom.gradMemL2 φ.toH1Function.gradMemL2
  have hF := (hus φ).2.2.1
  have hsrc (k : ℝ) : (∫ x in U, (k * f x) * φ.toFun x) = k * (∫ x in U, f x * φ.toFun x) := by
    simp only [mul_assoc, integral_const_mul]
  have h₁ := constant_weak w φ hws
  have h₂ := constant_weak uhom φ hus
  rw [hsrc] at h₁
  have hl : (∫ x in U, vecDot (v.grad x) (φ.grad x)) =
      (∫ x in U, vecDot (w.grad x) (φ.grad x)) -
        (∫ x in U, vecDot (uhom.grad x) (φ.grad x)) := by
    rw [← integral_sub hW hH]
    apply integral_congr_ae
    filter_upwards [hvg] with x hx
    rw [hx, dot_sub_left]
  have hweak : (∫ x in U, vecDot (v.grad x) (φ.grad x)) =
      (∫ x in U, ((ρbar / σ - 1 / ahom) * f x) * φ.toFun x) := by
    rw [hl, hsrc]
    apply (mul_right_inj' (show σ * ahom ≠ 0 from mul_ne_zero hσ.ne' ha.ne')).mp
    field_simp
    linear_combination ahom * h₁ - σ * h₂
  have hone (z : Vec d) : matVecMul (1 : Mat d) z = z := Matrix.one_mulVec z
  simp only [hone, Pi.zero_apply, dot_zero_left, zero_mul, integral_zero, add_zero, mul_assoc]
  refine ⟨integrableOn_vecDot_of_memVectorL2On v.gradMemL2 φ.toH1Function.gradMemL2,
    ?_, ?_, ?_⟩
  · exact integrable_zero _ ℝ (volume.restrict U)
  · exact hF.const_mul (ρbar / σ - 1 / ahom)
  · simpa only [mul_assoc] using hweak

private theorem quotient_error {σ ρbar ahom ε : ℝ} (hσ : 1 / 2 ≤ σ)
    (hρ₁ : 1 / 2 ≤ ρbar) (hρ₂ : ρbar ≤ 2) (ha : 1 / 4 ≤ ahom)
    (h : |σ / (ρbar * ahom) - 1| ≤ ε) :
    |ρbar / σ - 1 / ahom| ≤ 4 * ε := by
  have hs : 0 < σ := by linarith only [hσ]
  have hr : 0 < ρbar := by linarith only [hρ₁]
  have hp : 0 < ahom := by linarith only [ha]
  have hq : ρbar / σ ≤ 4 := (div_le_iff₀ hs).mpr (by linarith only [hρ₂, hσ])
  have he : ρbar / σ - 1 / ahom =
      -(ρbar / σ) * (σ / (ρbar * ahom) - 1) := by
    field_simp [hr.ne', hs.ne', hp.ne']
    ring
  rw [he, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hr.le hs.le)]
  exact mul_le_mul hq h (abs_nonneg _) (by norm_num)

/-- The correction is bounded by the printed factor R^(2-τ/4) times the
volume-normalized L² source norm (Section 5). The stage-radius and
reference-scalar bounds are Section 3. -/
theorem correction_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (m : ℕ),
      let U := triadicCube d m
      let r := S.r (S.stage m)
      (3 : ℝ) ^ ((1 - K.tau α) * m) ≤ r →
      ∀ {p : ℝ≥0∞} {g : W1pFunction U p} {w uhom : H1Function U}
        {σ ρbar ahom : ℝ} {f : Vec d → ℝ},
        1 / 2 ≤ σ → 1 / 2 ≤ ρbar → ρbar ≤ 2 → 1 / 4 ≤ ahom →
        |σ / (ρbar * ahom) - 1| ≤ r ^ (-(K.tau α / 2)) →
        MemLp f 2 (volume.restrict U) →
        HasBoundaryValues w g → HasBoundaryValues uhom g →
        IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 (fun x => ρbar * f x) w →
        IsWeakSolution U (fun _ => ahom • (1 : Mat d)) 0 f uhom →
        avgLpNorm 2 U (fun x => w.toFun x - uhom.toFun x) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((2 - K.tau α / 4) * m)) * avgLpNorm 2 U f := by
  obtain ⟨C, hC, hP⟩ := Foundations.PoincareForms.exists_triadicCube_dirichlet_bound d hd
  refine ⟨4 * C, by positivity, ?_⟩
  intro K α S m U r hstage p g w uhom σ ρbar ahom f hσ hρ₁ hρ₂ ha href hf hw hu hws hus
  let τ := K.tau α
  have ht : 0 < τ := K.tau_pos S.one_lt_alpha
  have ht₂ : τ ≤ 1 / 2 := K.tau_bounds.1.trans (by norm_num)
  have hexp : ((1 - τ) * m) * (-(τ / 2)) ≤ -(τ / 4 * m) := by
    have hh := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - τ by linarith only [ht₂])
      (show 0 ≤ τ / 2 * m by positivity)
    linarith only [hh]
  have hdec : r ^ (-(τ / 2)) ≤ (3 : ℝ) ^ (-(τ / 4 * m)) := calc
    _ ≤ ((3 : ℝ) ^ ((1 - τ) * m)) ^ (-(τ / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hstage (by linarith only [ht])
    _ ≤ _ := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  let k := ρbar / σ - 1 / ahom
  have hk : |k| ≤ 4 * (3 : ℝ) ^ (-(τ / 4 * m)) :=
    (quotient_error hσ hρ₁ hρ₂ ha href).trans (mul_le_mul_of_nonneg_left hdec (by norm_num))
  obtain ⟨v, hv, -, hweak⟩ :=
    constant_solution_difference (by linarith only [hσ]) (by linarith only [ha]) hw hu hws hus
  have hone (z : Vec d) : matVecMul (1 : Mat d) z = z := Matrix.one_mulVec z
  have hv' := hP m v (fun x => k * f x) (hf.const_smul k) fun φ => by
    simpa only [hone, Pi.zero_apply, dot_zero_left, zero_mul, integral_zero, add_zero] using (hweak φ).2.2.2
  have hfun : avgLpNorm 2 U v.toFun = avgLpNorm 2 U (fun x => w.toFun x - uhom.toFun x) :=
    eLpNorm_congr_ae (Measure.ae_smul_measure hv (volume U)⁻¹)
  rw [← hfun]
  rw [avgLpNorm_const_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hv' 
  refine hv'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have halg : C * (3 : ℝ) ^ (2 * m) * (4 * (3 : ℝ) ^ (-(τ / 4 * m))) =
      4 * C * (3 : ℝ) ^ ((2 - τ / 4) * m) := by
    rw [← Real.rpow_natCast]
    calc
      _ = 4 * C * ((3 : ℝ) ^ (↑(2 * m) : ℝ) * (3 : ℝ) ^ (-(τ / 4 * m))) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        congr 2
        push_cast
        ring
  exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq halg

end IsotropicDrift.MainDeduction

end
