/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Tactic.LinearCombination

/-! # Cutoffs for harmonic approximation

The ramp in Section 8 is one on the retained ball and is constant on each of
the smaller sampling balls. Its support bound uses the paid length.
-/

public section

open Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem closedEBall_closed (z : Vec d) (r : ℝ) : IsClosed (closedEBall z r) :=
  isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem closedEBall_nonempty (z : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    (closedEBall z r).Nonempty := by
  refine ⟨z, ?_⟩
  change vecEuclideanNorm (z - z) ≤ r
  rwa [sub_self, (vecEuclideanNorm_eq_zero_iff.mpr rfl : vecEuclideanNorm (0 : Vec d) = 0)]

private theorem quotientDistSet_finite (F : Set (Vec d × ℝ)) {G : Set (Vec d)}
    (hG : G.Nonempty) (x : Vec d) : quotientDistSet F G x ≠ ∞ := by
  obtain ⟨y, hy⟩ := hG
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf₂_le y hy)

/-- The cutoff of Section 8, with the Lipschitz bound relative to the radius
of the retained ball. -/
theorem exists_harmonicSamplingRamp (F : Set (Vec d × ℝ)) (hF : IsLocallyFiniteBalls F)
    (z : Vec d) {a : ℝ} (ha : 0 < a)
    (hR : 10 * meetingRadius F univ ≤ ENNReal.ofReal (0.44 * a))
    (hpaid : ∀ x y (P : List (Vec d)), IsPolygonPath x y P →
      10 * meetingRadius F univ ≤ ENNReal.ofReal (vecEuclideanNorm (x - y)) →
      0.76 * vecEuclideanNorm (x - y) ≤ paidLength F P) :
    ∃ ζ : Vec d → ℝ, (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x ∈ closedEBall z a, ζ x = 1) ∧
      (∀ x y, |ζ x - ζ y| ≤ (3 / a) * vecEuclideanNorm (x - y)) ∧
      (∀ B ∈ F, ∀ x ∈ closedEBall B.1 B.2, ∀ y ∈ closedEBall B.1 B.2, ζ x = ζ y) ∧
      tsupport ζ ⊆ closedEBall z (1.44 * a) := by
  let G := closedEBall z a
  let D (x : Vec d) := (quotientDistSet F G x).toReal
  let ζ (x : Vec d) := max (1 - (3 / a) * D x) 0
  have hG := closedEBall_nonempty z ha.le
  have hquot := quotientDist_lipschitz_constant F hF G (closedEBall_closed z a) hG
  have hM : 0 ≤ 3 / a := by positivity
  refine ⟨ζ, fun x => ⟨le_max_right _ _, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact max_le (sub_le_self _ (mul_nonneg hM ENNReal.toReal_nonneg)) zero_le_one
  · intro x hx
    have hz : quotientDistBalls F x x = 0 := by
      refine le_antisymm ?_ (quotientDistBalls_nonneg F x x)
      exact (quotientDistBalls_le_paidLength F (P := [x]) ⟨rfl, rfl⟩).trans (by rfl)
    have hD : quotientDistSet F G x = 0 := by
      apply le_antisymm _ bot_le
      change (⨅ y ∈ G, ENNReal.ofReal (quotientDistBalls F x y)) ≤ 0
      simpa only [hz, ENNReal.ofReal_zero] using
        (iInf₂_le x hx : (⨅ y ∈ G, ENNReal.ofReal (quotientDistBalls F x y)) ≤ _)
    simp only [ζ, D, hD, ENNReal.toReal_zero, mul_zero, sub_zero, max_eq_left zero_le_one]
  · have hLip (x y : Vec d) : D x ≤ D y + vecEuclideanNorm (x - y) := by
      have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨quotientDistSet_finite F hG y, ENNReal.ofReal_ne_top⟩) (hquot.1 x y)
      rwa [ENNReal.toReal_add (quotientDistSet_finite F hG y) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (vecEuclideanNorm_nonneg _)] at ht
    intro x y
    have hD : |D x - D y| ≤ vecEuclideanNorm (x - y) := by
      apply abs_le.mpr
      have h₁ := hLip x y
      have h₂ := hLip y x
      rw [vecEuclideanNorm_sub_comm y x] at h₂
      constructor <;> linarith only [h₁, h₂]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - (3 / a) * D x - (1 - (3 / a) * D y) = (3 / a) * (D y - D x) by ring,
      abs_mul, abs_of_nonneg hM, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hD hM
  · intro B hB x hx y hy
    simp only [ζ, D, hquot.2 B hB x hx y hy]
  · apply closure_minimal _ (closedEBall_closed z _)
    intro x hx
    by_contra hout
    change ¬ vecEuclideanNorm (x - z) ≤ 1.44 * a at hout
    have hdist : ENNReal.ofReal (a / 3) ≤ quotientDistSet F G x := by
      apply le_iInf₂
      intro y hy
      change vecEuclideanNorm (y - z) ≤ a at hy
      have hxy : 0.44 * a ≤ vecEuclideanNorm (x - y) := by
        have ht := vecEuclideanNorm_add_le (x - y) (y - z)
        rw [show x - y + (y - z) = x - z by abel] at ht
        linarith only [lt_of_not_ge hout, hy, ht]
      apply ENNReal.ofReal_le_ofReal
      apply le_quotientDistBalls
      intro P hP
      have h := hpaid x y P hP (hR.trans (ENNReal.ofReal_le_ofReal hxy))
      linarith only [h, hxy, ha]
    have hD := ENNReal.toReal_mono (quotientDistSet_finite F hG x) hdist
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ a / 3)] at hD
    have hh : 1 ≤ (3 / a) * D x := calc
      1 = (3 / a) * (a / 3) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hD hM
    exact hx (max_eq_right (sub_nonpos.mpr hh))

end IsotropicDrift.Construction

end
