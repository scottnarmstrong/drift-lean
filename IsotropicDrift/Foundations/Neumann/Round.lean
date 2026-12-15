/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Energy
public import IsotropicDrift.Foundations.Neumann.AnnulusPoincare

/-!
# Neumann solvability and the energy bound on round domains

This supplies the weak round-annulus problems used in sections 02,
04 and 07. The ball case supplies the weak gradient projection from
Section 10 of an earlier version, with its constant-one L² bound.
-/

@[expose] public section

open PDE MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

private theorem volume_roundAnnulus_pos (hd : 0 < d) (z : Vec d) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : 0 < volume (roundAnnulus z a b) :=
  (isOpen_roundAnnulus z a b).measure_pos volume (roundAnnulus_nonempty hd z ha hab)

private theorem volume_roundAnnulus_lt_top (z : Vec d) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    volume (roundAnnulus z a b) < ∞ :=
  lt_of_le_of_lt (measure_mono (roundAnnulus_subset_ball z a hb))
    (isOpenBoundedConvexDomain_euclideanBall z hb).volume_lt_top

/-- For a fixed annular template, the scalar Neumann cost is bounded by a
template constant times the physical scale. The flux cost has constant one. -/
theorem exists_weakSolution_on_scaled_roundAnnulus
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ {f : Vec d → ℝ} (hf : MemL2On (roundAnnulus z (r*a) (r*b)) f)
        (_hf₀ : MeanZeroOn (roundAnnulus z (r*a) (r*b)) f)
        {F : Vec d → Vec d} (hF : GradMemLpOn (roundAnnulus z (r*a) (r*b)) 2 F),
      ∃ u : H1Function (roundAnnulus z (r*a) (r*b)),
        MeanZeroOn (roundAnnulus z (r*a) (r*b)) u ∧ IsWeakSolution u f F ∧
        Real.sqrt (∫ x in roundAnnulus z (r*a) (r*b), vecNormSq (u.grad x)) ≤
          C * r * ‖hf.toLp f‖ + ‖hF.toHilbertVectorLp‖ := by
  obtain ⟨P, hP, hp⟩ := exists_centered_poincare_on_scaled_roundAnnulus hd ha hab
  refine ⟨Real.sqrt P, Real.sqrt_nonneg _, fun z r hr f hf hf₀ F hF => ?_⟩
  have hb := ha.trans hab
  refine exists_weakSolution_of_poincare
    (volume_roundAnnulus_pos (by omega) z (mul_nonneg hr.le ha.le) (mul_lt_mul_of_pos_left hab hr))
    (volume_roundAnnulus_lt_top z (r*a) (mul_pos hr hb))
    (mul_nonneg (Real.sqrt_nonneg P) hr.le) ?_ hf hf₀ hF
  intro u
  rw [mul_pow, Real.sq_sqrt hP]
  exact hp z r hr u

/-- Weak Neumann solutions on a round annulus differ by a constant almost
everywhere. This includes shells of arbitrary center and radius. -/
theorem IsWeakSolution.ae_eq_add_const_on_roundAnnulus
    (hd : 2 ≤ d) (z : Vec d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {u v : H1Function (roundAnnulus z a b)} {f : Vec d → ℝ} {F : Vec d → Vec d}
    (hu : IsWeakSolution u f F) (hv : IsWeakSolution v f F) :
    u.toFun =ᵐ[volumeOn (roundAnnulus z a b)]
      fun x => v x + integralAverage (roundAnnulus z a b) (u - v).toFun := by
  obtain ⟨C, _, h⟩ := exists_centered_poincare_on_roundAnnulus hd ha hab
  exact hu.ae_eq_add_const_of_poincare (volume_roundAnnulus_lt_top z a (ha.trans hab)) (h z) hv

/-- On a ball of arbitrary center and radius, the scalar Neumann bound is
linear in the radius and the flux bound has constant one. -/
theorem exists_weakSolution_on_euclideanBall
    (z : Vec d) {r : ℝ} (hr : 0 < r)
    {f : Vec d → ℝ} (hf : MemL2On (euclideanBall z r) f)
    (hf₀ : MeanZeroOn (euclideanBall z r) f)
    {F : Vec d → Vec d} (hF : GradMemLpOn (euclideanBall z r) 2 F) :
    ∃ u : H1Function (euclideanBall z r),
      MeanZeroOn (euclideanBall z r) u ∧ IsWeakSolution u f F ∧
      Real.sqrt (∫ x in euclideanBall z r, vecNormSq (u.grad x)) ≤
        ((2 : ℝ) ^ d * (2 * r)) * ‖hf.toLp f‖ + ‖hF.toHilbertVectorLp‖ :=
  exists_weakSolution_on_boundedConvexDomain (isOpenBoundedConvexDomain_euclideanBall z hr)
    (by positivity) (hasEuclideanDiameterLE_euclideanBall z hr) (euclideanBall_nonempty z hr)
    hf hf₀ hF

end IsotropicDrift.Foundations.Neumann
