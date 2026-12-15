/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.ReflectionData
public import PDEFoundation.Ambient.MatrixPerturbation

/-!
# Small coefficient perturbation on narrow spherical collars

The conformal coefficient of the even spherical reflection equals the
identity at the wall. Its deviation can be made smaller than the threshold
of EllipticRegularityLean's interior estimate in Section 4 of an earlier version.
-/

public section

open MeasureTheory PDE Set Filter Metric Topology

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

private theorem isMatrixPerturbationLE_reflectedCoeff_of_abs_sub_le
    {r a ε : ℝ} {b : Bool} {x : Vec d} (h : |reflectedWeight d r a b x - 1| ≤ ε) :
    IsMatrixPerturbationLE ε (reflectedCoeff d r a b x) 1 := by
  intro ξ
  have he : matVecMul (reflectedCoeff d r a b x - 1) ξ =
      (reflectedWeight d r a b x - 1) • ξ := by
    change ((reflectedCoeff d r a b x) - 1).mulVec ξ = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_smul, one_smul]
    change matVecMul (reflectedCoeff d r a b x) ξ - ξ = _
    rw [matVecMul_reflectedCoeff]
  rw [he, vecEuclideanNorm_smul]
  exact mul_le_mul_of_nonneg_right h (vecEuclideanNorm_nonneg _)

/-- The reflected coefficient is measurable in each matrix entry. -/
theorem measurable_reflectedCoeff_apply (r a : ℝ) (b : Bool) (i j : Fin d) :
    Measurable (fun x => reflectedCoeff d r a b x i j) := by
  change Measurable (fun x => reflectedWeight d r a b x * (1 : Mat d) i j)
  exact measurable_reflectedWeight.mul measurable_const

/-- A conformal collar can be made sufficiently thin for any positive
Calderón–Zygmund perturbation threshold and any prescribed clearance. -/
theorem exists_sphereCollar_small_perturbation {r l R ε : ℝ}
    (hr : 0 < r) (hl : l < r) (hR : r < R) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ l < a ∧ a < r ∧ r ^ 2 / a < R ∧
      ∀ (b : Bool) (x : Vec d), x ∈ sphereCollar r a →
        IsMatrixPerturbationLE ε (reflectedCoeff d r a b x) 1 := by
  let k : ℝ → ℝ := fun s => (r ^ 2 / s ^ 2) ^ (d - 2)
  have hk : ContinuousAt k r :=
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hr.ne')).pow _
  have hk₁ : k r = 1 := by simp only [k, div_self (pow_ne_zero _ hr.ne'), one_pow]
  have hek : ∀ᶠ s in 𝓝 r, |k s - 1| < ε := by
    have he : |k r - 1| < ε := by rwa [hk₁, sub_self, abs_zero]
    exact ((hk.sub continuousAt_const).abs).eventually (eventually_lt_nhds he)
  obtain ⟨δ, hδ, hδk⟩ := Metric.mem_nhds_iff.mp hek
  have hu : ContinuousAt (fun s : ℝ => r ^ 2 / s) r :=
    continuousAt_const.div continuousAt_id hr.ne'
  have hh : r ^ 2 / r < min R (r + δ) := by
    have hrr : r ^ 2 / r = r := by field_simp
    rw [hrr]
    exact lt_min hR (lt_add_of_pos_right _ hδ)
  have hupper : ∀ᶠ a : ℝ in 𝓝[<] r, r ^ 2 / a < min R (r + δ) :=
    nhdsWithin_le_nhds (hu.eventually (eventually_lt_nhds hh))
  have hlower : ∀ᶠ a : ℝ in 𝓝[<] r, max 0 (max l (r - δ)) < a :=
    nhdsWithin_le_nhds (eventually_gt_nhds
      (max_lt hr (max_lt hl (sub_lt_self _ hδ))))
  have hleft : ∀ᶠ a : ℝ in 𝓝[<] r, a < r := self_mem_nhdsWithin
  obtain ⟨a, ha, hup, hlo⟩ := (hleft.and (hupper.and hlower)).exists
  have ha₀ : 0 < a := (le_max_left _ _).trans_lt hlo
  have hla : l < a := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlo
  refine ⟨a, ha₀, hla, ha, hup.trans_le (min_le_left _ _), fun b x hx => ?_⟩
  apply isMatrixPerturbationLE_reflectedCoeff_of_abs_sub_le
  by_cases hb : x ∈ signedSphereSide b r a false
  · rw [reflectedWeight_of_false hb, inversionFactor, ← vecEuclideanNorm_sq]
    change |k (vecEuclideanNorm x) - 1| ≤ ε
    apply le_of_lt
    apply hδk
    have hlx : a < vecEuclideanNorm (x - 0) := hx.1
    have hux : vecEuclideanNorm (x - 0) < r ^ 2 / a := hx.2
    rw [sub_zero] at hlx hux
    have hδlo : r - δ < vecEuclideanNorm x :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlo).trans hlx
    have hδhi := hux.trans (hup.trans_le (min_le_right _ _))
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith only [hδlo, hδhi]
  · rw [reflectedWeight, ite_eq_right hb, sub_self, abs_zero]
    exact hε.le

end IsotropicDrift.Foundations.Neumann
