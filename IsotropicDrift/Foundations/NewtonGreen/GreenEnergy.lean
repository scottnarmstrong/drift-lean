/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.GreenSolve
public import PDEFoundation.Measure.EuclideanFieldMeasurability

/-! # Ball Green energy at the solve scale

The L² part of Section 9 of an earlier version, equation O.1, follows from the Green gradient
bound and the volume of the solve ball.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The gradient energy norm is at most a constant times the L^{2d} norm of
the interior load, with the scale factor R^((d+1)/2). -/
theorem eLpNorm_ballGreenGradientPotential_two_le (hd : 3 ≤ d) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ {f : Vec d → ℝ},
      MemLp f (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict (euclideanBall c (θ * R))) →
      eLpNorm (fun x => vecEuclideanNorm (fun i => ballGreenGradientPotential c R θ f i x))
          2 (volume.restrict (euclideanBall c R)) ≤
        ENNReal.ofReal (C * R ^ (((d : ℝ) + 1) / 2) *
          (eLpNorm f (ENNReal.ofReal (2 * (d : ℝ)))
            (volume.restrict (euclideanBall c (θ * R)))).toReal) := by
  obtain ⟨A, hA, ha⟩ := ballGreenGradientPotential_bounds (by omega : 2 ≤ d) hθ hθ'
  let V := (volume (euclideanBall (0 : Vec d) 1)).toReal
  let C := Real.sqrt V * (Real.sqrt d * A)
  refine ⟨C, by positivity, fun c R hR f hf => ?_⟩
  let B := euclideanBall c R
  let S := euclideanBall c (θ * R)
  let μ := volume.restrict B
  let N := (eLpNorm f (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict S)).toReal
  let g (x : Vec d) : Vec d := fun i => ballGreenGradientPotential c R θ f i x
  have hg : AEStronglyMeasurable (fun x => vecEuclideanNorm (g x)) μ :=
    aestronglyMeasurable_vecEuclideanNorm_of_coord (fun i =>
      aestronglyMeasurable_pairing (measurable_ballGreenDeriv c R i) hf.aestronglyMeasurable)
  let M := Real.sqrt d * (A * R ^ (1 / 2 : ℝ) * N)
  have hM : 0 ≤ M := by dsimp [M, N]; positivity
  have h := eLpNorm_le_of_ae_bound hg (p := 2) (C := M) (by
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c R)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm (g x)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (ha c hR hf i).1 x (euclideanBall_subset_euclideanClosedBall _ _ hx))
  refine h.trans_eq ?_
  have hvol : μ univ = ENNReal.ofReal (R ^ d * V) := by
    rw [show μ univ = volume B by simp [μ]]
    rw [← volume_euclideanBall_toReal_eq_unit_mul_of_pos c hR,
      ENNReal.ofReal_toReal (volume_euclideanBall_ne_top c hR.le)]
  rw [hvol, show (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  congr 1
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  rw [Real.mul_rpow (pow_nonneg hR.le d) hV, ← Real.rpow_natCast, ← Real.rpow_mul hR.le,
    ← Real.sqrt_eq_rpow]
  unfold C M
  calc
    _ = Real.sqrt V * (Real.sqrt d * A) *
        (R ^ ((d : ℝ) * (1 / 2)) * R ^ (1 / 2 : ℝ)) * N := by ring
    _ = _ := by
      rw [← Real.rpow_add hR, show (d : ℝ) * (1 / 2) + 1 / 2 = (d + 1) / 2 by ring]

/-- The solve-scale energy bound for the weak gradient of any Dirichlet solution
with an interior L^{2d} load. -/
theorem eLpNorm_ballGreen_h10_grad_le (hd : 3 ≤ d) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ {f : Vec d → ℝ},
      MemLp f (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict (euclideanBall c (θ * R))) →
      ∀ (u : H10Function (euclideanBall c R)),
        IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
          u.toH1Function ((euclideanBall c (θ * R)).indicator f) 0 →
        eLpNorm (fun x => vecEuclideanNorm (u.toH1Function.grad x)) 2
          (volume.restrict (euclideanBall c R)) ≤
          ENNReal.ofReal (C * R ^ (((d : ℝ) + 1) / 2) *
            (eLpNorm f (ENNReal.ofReal (2 * (d : ℝ)))
              (volume.restrict (euclideanBall c (θ * R)))).toReal) := by
  obtain ⟨C, hC, h⟩ := eLpNorm_ballGreenGradientPotential_two_le hd hθ hθ'
  refine ⟨C, hC, fun c R hR f hf u hu => ?_⟩
  rw [eLpNorm_congr_ae ((ae_eq_ballGreen_h10_solution hd hR hθ hθ' hf u hu).2.mono
    (fun x hx => congrArg vecEuclideanNorm hx))]
  exact h c hR hf

end

end IsotropicDrift.Foundations.NewtonGreen
