/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.SphericalReflection
public import IsotropicDrift.Foundations.Neumann.SphereTransport
public import PDEFoundation.Ambient.CoefficientField

/-!
# Data on a reflected spherical collar

The scalar coefficient and flux on the reflected side include the
Jacobian and the pullback derivative. The resulting fields retain the
finite-exponent memberships needed in Section 4 of an earlier version.
-/

@[expose] public section

open MeasureTheory PDE Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {r a : ℝ} {b : Bool}

noncomputable section

/-- The reflected scalar coefficient is one on the physical side and
the conformal weight on the other side. -/
def reflectedWeight (d : ℕ) (r a : ℝ) (b : Bool) (x : Vec d) : ℝ := by
  classical
  exact if x ∈ signedSphereSide b r a false then (inversionFactor r x) ^ (d - 2) else 1

/-- The perturbative coefficient after reflecting the Laplacian. -/
def reflectedCoeff (d : ℕ) (r a : ℝ) (b : Bool) : CoeffField d :=
  fun x => reflectedWeight d r a b x • (1 : Mat d)

/-- The scalar forcing is reflected with the absolute Jacobian. -/
def reflectedSource (r a : ℝ) (b : Bool) (f : Vec d → ℝ) : Vec d → ℝ :=
  (signedSphereSide b r a true).indicator f +
    (signedSphereSide b r a false).indicator
      (fun x => (inversionFactor r x) ^ d * f (sphereInversion r x))

/-- The flux is reflected with the conformal weight times its gradient
pullback. This definition uses the positive weak-testing convention. -/
def reflectedFlux (r a : ℝ) (b : Bool) (F : Vec d → Vec d) : Vec d → Vec d :=
  (signedSphereSide b r a true).indicator F +
    (signedSphereSide b r a false).indicator
      (fun x => (inversionFactor r x) ^ (d - 2) • pullbackGradient (sphereInversion r) F x)

/-- The coefficient acts by scalar multiplication on every vector. -/
theorem matVecMul_reflectedCoeff (x ξ : Vec d) :
    matVecMul (reflectedCoeff d r a b x) ξ = reflectedWeight d r a b x • ξ := by
  change (reflectedWeight d r a b x • (1 : Mat d)).mulVec ξ = _
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The weight equals one on the physical side. -/
theorem reflectedWeight_of_true {x : Vec d} (hx : x ∈ signedSphereSide b r a true) :
    reflectedWeight d r a b x = 1 := by
  have h := (Set.disjoint_left.mp (disjoint_signedSphereSides (d := d) b r a) hx)
  exact ite_eq_right h

/-- The weight equals the conformal factor to the power d−2 on the reflected side. -/
theorem reflectedWeight_of_false {x : Vec d} (hx : x ∈ signedSphereSide b r a false) :
    reflectedWeight d r a b x = (inversionFactor r x) ^ (d - 2) :=
  ite_eq_left hx

/-- The reflected weight is Borel measurable. -/
theorem measurable_reflectedWeight :
    Measurable (reflectedWeight d r a b : Vec d → ℝ) := by
  have ht : Measurable (inversionFactor r : Vec d → ℝ) :=
    measurable_const.div continuous_vecNormSq.measurable
  exact (ht.pow_const _).piecewise (isOpen_signedSphereSide b r a false).measurableSet measurable_const

private theorem inversionFactor_nonneg (x : Vec d) : 0 ≤ inversionFactor r x :=
  div_nonneg (sq_nonneg _) (vecNormSq_nonneg _)

private theorem inversionFactor_le (ha : 0 < a) {x : Vec d} (hx : x ∈ sphereCollar r a) :
    inversionFactor r x ≤ r ^ 2 / a ^ 2 := by
  have hx' : a < vecEuclideanNorm (x - 0) := hx.1
  rw [sub_zero] at hx'
  apply div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha)
  rw [← vecEuclideanNorm_sq]
  exact pow_le_pow_left₀ ha.le hx'.le 2

private theorem memLp_weighted (p : ℝ≥0∞) {S : Set (Vec d)} (hS : MeasurableSet S)
    {g k : Vec d → ℝ} (hg : MemLp g p (volumeOn S)) (hk : Measurable k)
    {M : ℝ} (hkM : ∀ x ∈ S, |k x| ≤ M) :
    MemLp (fun x => k x * g x) p (volumeOn S) := by
  refine (hg.norm.const_mul M).mono' (hk.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hkM x hx) (abs_nonneg _)

private theorem memLp_inversionFactor_pow_mul {S : Set (Vec d)} (hS : MeasurableSet S)
    (hSub : S ⊆ sphereCollar r a) (ha : 0 < a) (p : ℝ≥0∞) (n : ℕ)
    {g : Vec d → ℝ} (hg : MemLp g p (volumeOn S)) :
    MemLp (fun x => (inversionFactor r x) ^ n * g x) p (volumeOn S) := by
  have ht : Measurable (inversionFactor r : Vec d → ℝ) :=
    measurable_const.div continuous_vecNormSq.measurable
  refine memLp_weighted p hS hg (ht.pow_const _) (M := (r ^ 2 / a ^ 2) ^ n)
    fun x hx => ?_
  rw [abs_of_nonneg (pow_nonneg (inversionFactor_nonneg x) _)]
  apply pow_le_pow_left₀ (inversionFactor_nonneg x)
  exact inversionFactor_le ha (hSub hx)

private theorem memLp_collar_indicator {S : Set (Vec d)} (hS : MeasurableSet S)
    (hSub : S ⊆ sphereCollar r a) {p : ℝ≥0∞} {g : Vec d → ℝ}
    (hg : MemLp g p (volumeOn S)) : MemLp (S.indicator g) p (volumeOn (sphereCollar r a)) := by
  change MemLp (S.indicator g) p (volume.restrict (sphereCollar r a))
  rw [memLp_indicator_iff_restrict hS, Measure.restrict_restrict hS, inter_eq_left.mpr hSub]
  exact hg

private theorem true_subset_collar :
    signedSphereSide (d := d) b r a true ⊆ sphereCollar r a := fun _ hx => hx.1

private theorem false_subset_collar :
    signedSphereSide (d := d) b r a false ⊆ sphereCollar r a := fun _ hx => hx.1

/-- The reflected scalar source belongs to the same Lᵖ space as the
source on the physical side. -/
theorem memLp_reflectedSource {p : ℝ≥0∞} (ha : 0 < a) (har : a < r)
    {f : Vec d → ℝ} (hf : MemLp f p (volumeOn (signedSphereSide b r a true))) :
    MemLp (reflectedSource r a b f) p (volumeOn (sphereCollar r a)) := by
  obtain ⟨J, _, hJ, _, hmap, _⟩ := exists_sphereInversion_collar_bounds (d := d) ha har b
  have h₁ := isOpen_signedSphereSide (d := d) b r a true
  have h₂ := isOpen_signedSphereSide (d := d) b r a false
  have hcomp := (memLp_comp_and_eLpNorm_le_of_map_volumeOn_le hJ
    (measurable_sphereInversion r) hmap hf).1
  exact (memLp_collar_indicator h₁.measurableSet true_subset_collar hf).add
    (memLp_collar_indicator h₂.measurableSet false_subset_collar
      (memLp_inversionFactor_pow_mul h₂.measurableSet false_subset_collar ha p d hcomp))

private theorem indicator_coord (S : Set (Vec d)) (G : Vec d → Vec d) (x : Vec d) (i : Fin d) :
    (S.indicator G x) i = S.indicator (fun y => G y i) x := by
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    rfl

/-- The reflected flux belongs to the same Lᵖ space as the original flux. -/
theorem gradMemLpOn_reflectedFlux {p : ℝ≥0∞} [Fact (1 ≤ p)] (ha : 0 < a) (har : a < r)
    {F : Vec d → Vec d} (hF : GradMemLpOn (signedSphereSide b r a true) p F) :
    GradMemLpOn (sphereCollar r a) p (reflectedFlux r a b F) := by
  obtain ⟨J, L, hJ, hL, hmap, hD⟩ := exists_sphereInversion_collar_bounds (d := d) ha har b
  have h₁ := isOpen_signedSphereSide (d := d) b r a true
  have h₂ := isOpen_signedSphereSide (d := d) b r a false
  have hs : ContDiffOn ℝ 1 (sphereInversion (d := d) r) (signedSphereSide b r a false) :=
    ((contDiffOn_sphereInversion r).of_le (by simp)).mono fun _ hx =>
      ne_zero_of_mem_positive_shell ha (false_subset_collar hx)
  have hG := (gradMemLpOn_pullbackGradient h₂ hs (measurable_sphereInversion r)
    hJ hmap hL hD hF).1
  intro i
  have hI₁ := memLp_collar_indicator h₁.measurableSet true_subset_collar (hF i)
  have hI₂ := memLp_collar_indicator h₂.measurableSet false_subset_collar
    (memLp_inversionFactor_pow_mul h₂.measurableSet false_subset_collar ha p (d - 2) (hG i))
  refine MemLp.ae_eq (Eventually.of_forall fun x => ?_) (hI₁.add hI₂)
  simp only [reflectedFlux, Pi.add_apply, indicator_coord, Pi.smul_apply, smul_eq_mul]

/-- Boundedness of the coefficient preserves the energy integrability
of the reflected gradient. -/
theorem gradMemLpOn_reflectedCoeff_mulVec {p : ℝ≥0∞} (ha : 0 < a)
    {G : Vec d → Vec d} (hG : GradMemLpOn (sphereCollar r a) p G) :
    GradMemLpOn (sphereCollar r a) p (fun x => matVecMul (reflectedCoeff d r a b x) (G x)) := by
  intro i
  simp only [matVecMul_reflectedCoeff, Pi.smul_apply, smul_eq_mul]
  refine memLp_weighted p (isOpen_roundAnnulus ..).measurableSet (hG i)
    measurable_reflectedWeight (M := max 1 ((r ^ 2 / a ^ 2) ^ (d - 2))) ?_
  intro x hx
  by_cases h : x ∈ signedSphereSide b r a false
  · rw [reflectedWeight_of_false h, abs_of_nonneg (pow_nonneg (inversionFactor_nonneg x) _)]
    exact (pow_le_pow_left₀ (inversionFactor_nonneg x) (inversionFactor_le ha hx) _).trans
      (le_max_right _ _)
  · rw [reflectedWeight, ite_eq_right h, abs_one]
    exact le_max_left _ _

end

end IsotropicDrift.Foundations.Neumann
