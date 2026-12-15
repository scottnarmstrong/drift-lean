/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.PatchExtension
public import IsotropicDrift.Foundations.Extension.BoundaryGeometry
public import PDEFoundation.Geometry.C1BoundaryBall

/-!
# Extensions on smooth domains and round collars

Section 4 of an earlier version. The graph-chart construction applies to smooth bounded
domains, with dedicated entry points for round balls and concentric collars.
-/

public section

namespace IsotropicDrift.Foundations.Extension

open PDE Set
open scoped ENNReal NNReal

/-- Bounded open domains with C¹ boundary admit bounded linear whole-space Sobolev
extension for every finite exponent. -/
theorem exists_w1p_extension_of_hasC1Boundary {n : ℕ} {V : Set (Vec (n + 1))}
    (hV : IsOpen V) (hb : Bornology.IsBounded V) (hc : HasC1Boundary V) {p : ℝ} (hp : 1 ≤ p) :
    haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ (C : ℝ≥0)
      (E : W1pFunction V (ENNReal.ofReal p) →ₗ[ℝ]
        W1pFunction (univ : Set (Vec (n + 1))) (ENNReal.ofReal p)),
      ∀ u, EqOn (E u).toFun u.toFun V ∧ EqOn (E u).grad u.grad V ∧
        w1pNorm univ p (E u) ≤ (C : ℝ≥0∞) * w1pNorm V p u :=
  exists_w1p_extension_of_lipschitz_graph_boundary hV hb
    (hasLipschitzGraphBoundary_of_hasC1Boundary hV hc) hp

/-- A round collar, with arbitrary center and strictly ordered positive radii,
admits bounded whole-space Sobolev extension. -/
theorem exists_w1p_extension_roundAnnulus {n : ℕ} (c : Vec (n + 1)) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {p : ℝ} (hp : 1 ≤ p) :
    haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ (C : ℝ≥0)
      (E : W1pFunction (roundAnnulus c a b) (ENNReal.ofReal p) →ₗ[ℝ]
        W1pFunction (univ : Set (Vec (n + 1))) (ENNReal.ofReal p)),
      ∀ u, EqOn (E u).toFun u.toFun (roundAnnulus c a b) ∧ EqOn (E u).grad u.grad (roundAnnulus c a b) ∧
        w1pNorm univ p (E u) ≤ (C : ℝ≥0∞) * w1pNorm (roundAnnulus c a b) p u :=
  exists_w1p_extension_of_hasC1Boundary (isOpen_roundAnnulus c a b)
    (isBounded_roundAnnulus c a (ha.trans hab)) (hasC1Boundary_roundAnnulus c ha hab) hp

/-- Every round ball, including an isolated obstacle component, admits bounded
whole-space Sobolev extension. -/
theorem exists_w1p_extension_euclideanBall {n : ℕ} (c : Vec (n + 1)) {r : ℝ}
    (hr : 0 < r) {p : ℝ} (hp : 1 ≤ p) :
    haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ (C : ℝ≥0)
      (E : W1pFunction (euclideanBall c r) (ENNReal.ofReal p) →ₗ[ℝ]
        W1pFunction (univ : Set (Vec (n + 1))) (ENNReal.ofReal p)),
      ∀ u, EqOn (E u).toFun u.toFun (euclideanBall c r) ∧ EqOn (E u).grad u.grad (euclideanBall c r) ∧
        w1pNorm univ p (E u) ≤ (C : ℝ≥0∞) * w1pNorm (euclideanBall c r) p u :=
  exists_w1p_extension_of_hasC1Boundary (isOpen_euclideanBall c r)
    (Metric.isBounded_ball.subset (euclideanBall_subset_supBall hr))
    (hasC1Boundary_euclideanBall c r) hp

end IsotropicDrift.Foundations.Extension
