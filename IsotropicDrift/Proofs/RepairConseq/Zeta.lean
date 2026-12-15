/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Foundations.CapacityCutoff.Ball
import PDEFoundation.Sobolev.Ch4.LipschitzWeak
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Weak gradient of the installation cutoff -/

public section

open PDE PDE.Ch4Infra MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem quotientDistBalls_eucLip (F : Set (Vec d × ℝ)) (c : Vec d) :
    EucLip 1 (fun x => quotientDistBalls F x c) := by
  have h (x y : Vec d) :
      quotientDistBalls F x c ≤ vecEuclideanNorm (x - y) + quotientDistBalls F y c := by
    refine (quotientDistBalls_le_prefix F x y c).trans (add_le_add_left ?_ _)
    rw [vecEuclideanNorm_sub_comm x y]
    split_ifs
    · exact vecEuclideanNorm_nonneg _
    · exact le_rfl
  intro x y
  have h₁ := h x y
  have h₂ := h y x
  rw [vecEuclideanNorm_sub_comm y x] at h₂
  rw [one_mul]
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- Existence of the weak gradient of the cutoff: `ζ_γ` is a Lipschitz function of
`dist_n`; this uses only that `dist_n(·, x_γ)` is 1-Lipschitz (`l.quotient`(a), a theorem about
the concrete quotient distance; the hypothesis `hLip` of the statement is replaced by the admissibility of `ℋ_n`, which makes the family locally finite). -/
theorem zeta_hasWeakGradient (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) (hγ : 0 < γ.radius)
    (hH : IsAdmissibleHierarchy c.p.S n (c.st n).labels) :
    ∃ dz : PDE.Vec d → PDE.Vec d, VecMemLp ⊤ Set.univ dz ∧
      PDE.HasWeakGradientOn Set.univ (c.zeta n γ) dz := by
  -- The one-step comparison also holds for families without local finiteness.
  have _ := hH
  have hab : (1.26 : ℝ) * γ.radius < 1.47 * γ.radius := by linarith only [hγ]
  have hdiff : (1.47 : ℝ) * γ.radius - 1.26 * γ.radius = 0.21 * γ.radius := by ring
  have heq : c.zeta n γ = fun x =>
      Foundations.HarnackTools.ramp (1.26 * γ.radius) (1.47 * γ.radius)
        (distN c.p (c.st n).labels x γ.center) := by
    funext x
    rw [RepairCtx.zeta, Foundations.HarnackTools.ramp, hdiff]
  have hq : EucLip 1 (fun x => distN c.p (c.st n).labels x γ.center) :=
    quotientDistBalls_eucLip _ _
  have hlip := (Foundations.CapacityCutoff.ramp_comp_capacity_bounds hq hab).1
  rw [← heq, hdiff] at hlip
  have hL : 0 ≤ (0.21 * γ.radius)⁻¹ := by positivity
  refine ⟨classicalGradient (c.zeta n γ), ?_, fun i =>
    hlip.hasWeakPartialDerivOn_univ hL i⟩
  intro i
  rw [Measure.restrict_univ]
  refine memLp_top_of_bound
    (measurable_fderiv_apply_const ℝ (c.zeta n γ) (basisVec i)).aestronglyMeasurable
    (0.21 * γ.radius)⁻¹ ?_
  filter_upwards [hlip.ae_differentiableAt hL] with x hx
  exact hlip.abs_partialDeriv_le hL hx i



end IsotropicDrift.Construction
