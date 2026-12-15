/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Foundations.CapacityCutoff.Ball
import PDEFoundation.Sobolev.Ch4.LipschitzWeak
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The installation cutoff `ζ_γ` as a ramp of `dist_n` (Section 13)

`ζ_γ` is the ramp `(.21 R)⁻¹ (1.47 R - dist_n)_+ ∧ 1` of the stage quotient distance. This file records
its value, the sublevel set containing its support, its (Euclidean) Lipschitz bound, the gradient bound,
and the vanishing of the gradient on the collapsed balls `B_{4 r̂_β}(x_β)`.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem distN_eq (c : RepairCtx d) (n : ℕ) :
    distN c.p (c.st n).labels = quotientDistBalls
      ((fun β : Label d => (β.center, (4 * cRad d) * β.radius)) '' (c.st n).labels) := rfl

private theorem quotientDistBalls_le_euclid (F : Set (Vec d × ℝ)) (x y : Vec d) :
    quotientDistBalls F x y ≤ vecEuclideanNorm (x - y) := by
  classical
  apply (quotientDistBalls_le_paidLength F (P := [x, y]) ⟨rfl, rfl⟩).trans
  rw [paidLength_cons_cons, vecEuclideanNorm_sub_comm y x]
  change (if ∃ B ∈ F, x ∈ closedEBall B.1 B.2 ∧ y ∈ closedEBall B.1 B.2
    then 0 else vecEuclideanNorm (x - y)) + 0 ≤ _
  rw [add_zero]
  split_ifs
  · exact vecEuclideanNorm_nonneg _
  · exact le_rfl

private theorem quotientDistBalls_eq_of_mem {F : Set (Vec d × ℝ)} {B : Vec d × ℝ} (hB : B ∈ F)
    {x y : Vec d} (hx : x ∈ closedEBall B.1 B.2) (hy : y ∈ closedEBall B.1 B.2) (z : Vec d) :
    quotientDistBalls F x z = quotientDistBalls F y z := by
  classical
  have h₁ := quotientDistBalls_le_prefix F x y z
  have h₂ := quotientDistBalls_le_prefix F y x z
  have c₁ : ∃ B' ∈ F, x ∈ closedEBall B'.1 B'.2 ∧ y ∈ closedEBall B'.1 B'.2 := ⟨B, hB, hx, hy⟩
  have c₂ : ∃ B' ∈ F, y ∈ closedEBall B'.1 B'.2 ∧ x ∈ closedEBall B'.1 B'.2 := ⟨B, hB, hy, hx⟩
  simp only [c₁, ↓reduceIte, zero_add] at h₁
  simp only [c₂, ↓reduceIte, zero_add] at h₂
  exact le_antisymm h₁ h₂

private theorem zeta_eq_ramp (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) :
    c.zeta n γ = fun x =>
      Foundations.HarnackTools.ramp (1.26 * γ.radius) (1.47 * γ.radius)
        (distN c.p (c.st n).labels x γ.center) := by
  funext x
  have hdiff : (1.47 : ℝ) * γ.radius - 1.26 * γ.radius = 0.21 * γ.radius := by ring
  rw [RepairCtx.zeta, Foundations.HarnackTools.ramp, hdiff]

private theorem distN_eucLip (c : RepairCtx d) (n : ℕ) (z : Vec d) :
    EucLip 1 (fun x => distN c.p (c.st n).labels x z) := by
  have h (x y : Vec d) :
      distN c.p (c.st n).labels x z ≤ vecEuclideanNorm (x - y) + distN c.p (c.st n).labels y z := by
    refine (quotientDistBalls_le_prefix _ x y z).trans (add_le_add_left ?_ _)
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

/-- The stage quotient distance to a point is continuous. -/
theorem distN_continuous (c : RepairCtx d) (n : ℕ) (z : Vec d) :
    Continuous (fun x => distN c.p (c.st n).labels x z) :=
  (distN_eucLip c n z).continuous zero_le_one

/-- The facts on the cutoff `ζ_γ` used by the sweep (Section 13): the value `1` where
`dist_n(·, x_γ) ≤ 1.26 R`, the support in the sublevel `dist_n ≤ 1.47 R`, the gradient
`classicalGradient ζ_γ` (a weak gradient, bounded by `(.21 R)⁻¹` in the Euclidean norm everywhere)
and its vanishing on the open balls `B_{4 r̂_β}(x_β)`, `β ∈ ℋ_n`. -/
theorem zeta_ramp_facts (c : RepairCtx d) (n : ℕ) (γ : GroupBall d) (hγ : 0 < γ.radius) :
    (∀ x, distN c.p (c.st n).labels x γ.center ≤ 1.26 * γ.radius → c.zeta n γ x = 1) ∧
    tsupport (c.zeta n γ) ⊆ {x | distN c.p (c.st n).labels x γ.center ≤ 1.47 * γ.radius} ∧
    (VecMemLp ⊤ Set.univ (classicalGradient (c.zeta n γ)) ∧
      HasWeakGradientOn Set.univ (c.zeta n γ) (classicalGradient (c.zeta n γ))) ∧
    (∀ x, vecEuclideanNorm (classicalGradient (c.zeta n γ) x) ≤ (0.21 * γ.radius)⁻¹) ∧
    (∀ β ∈ (c.st n).labels, ∀ x ∈ eBall β.center (4 * (cRad d * β.radius)),
      classicalGradient (c.zeta n γ) x = 0) := by
  have hab : (1.26 : ℝ) * γ.radius < 1.47 * γ.radius := by linarith only [hγ]
  have hdiff : (1.47 : ℝ) * γ.radius - 1.26 * γ.radius = 0.21 * γ.radius := by ring
  have heq := zeta_eq_ramp c n γ
  have hq := distN_eucLip c n γ.center
  obtain ⟨hlip, -, h1, hs, hg⟩ := Foundations.CapacityCutoff.ramp_comp_capacity_bounds hq hab
  rw [← heq, hdiff] at hlip hg
  rw [← heq] at hs
  have h1' : ∀ x, distN c.p (c.st n).labels x γ.center ≤ 1.26 * γ.radius → c.zeta n γ x = 1 := by
    intro x hx
    rw [heq]; exact h1 x hx
  have hL : 0 ≤ (0.21 * γ.radius)⁻¹ := by positivity
  refine ⟨h1', hs, ⟨?_, fun i => hlip.hasWeakPartialDerivOn_univ hL i⟩, hg, ?_⟩
  · intro i
    rw [Measure.restrict_univ]
    refine memLp_top_of_bound
      (measurable_fderiv_apply_const ℝ (c.zeta n γ) (basisVec i)).aestronglyMeasurable
      (0.21 * γ.radius)⁻¹ ?_
    filter_upwards [hlip.ae_differentiableAt hL] with x hx
    exact hlip.abs_partialDeriv_le hL hx i
  · intro β hβ x hx
    have hU : IsOpen (eBall β.center (4 * (cRad d * β.radius))) := by
      have : eBall β.center (4 * (cRad d * β.radius)) =
          (fun y => vecEuclideanNorm (y - β.center)) ⁻¹' Iio (4 * (cRad d * β.radius)) := rfl
      rw [this]
      exact isOpen_Iio.preimage (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    have hconst : ∀ y ∈ eBall β.center (4 * (cRad d * β.radius)),
        c.zeta n γ y = c.zeta n γ x := by
      intro y hy
      have hmem : ((β.center, (4 * cRad d) * β.radius) : Vec d × ℝ) ∈
          ((fun β : Label d => (β.center, (4 * cRad d) * β.radius)) '' (c.st n).labels) :=
        ⟨β, hβ, rfl⟩
      have hx' : x ∈ closedEBall β.center ((4 * cRad d) * β.radius) := by
        have : vecEuclideanNorm (x - β.center) < 4 * (cRad d * β.radius) := hx
        change vecEuclideanNorm (x - β.center) ≤ _
        rw [mul_assoc]; exact this.le
      have hy' : y ∈ closedEBall β.center ((4 * cRad d) * β.radius) := by
        have : vecEuclideanNorm (y - β.center) < 4 * (cRad d * β.radius) := hy
        change vecEuclideanNorm (y - β.center) ≤ _
        rw [mul_assoc]; exact this.le
      rw [heq]
      simp only
      rw [distN_eq, quotientDistBalls_eq_of_mem hmem hx' hy' γ.center]
    have hev : (c.zeta n γ) =ᶠ[nhds x] fun _ => c.zeta n γ x :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hconst
    funext i
    rw [classicalGradient_apply, hev.fderiv_eq]
    simp

/-- `ζ_γ = 1` on `B_{1.26 R}(x_γ)` (Section 13), since `dist_n ≤ |·|`. -/
theorem zeta_eq_one_of_mem_eBall (c : RepairCtx d) (n : ℕ) (γ : GroupBall d)
    (hγ : 0 < γ.radius) : ∀ x ∈ eBall γ.center (1.26 * γ.radius), c.zeta n γ x = 1 := by
  intro x hx
  refine (zeta_ramp_facts c n γ hγ).1 x ?_
  rw [distN_eq]
  exact (quotientDistBalls_le_euclid _ _ _).trans (show vecEuclideanNorm (x - γ.center) < _ from hx).le

end IsotropicDrift.Construction

end
