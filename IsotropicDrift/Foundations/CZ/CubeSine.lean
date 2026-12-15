/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.ClassicalLaplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Cube Dirichlet sine modes

Section 16 of an earlier version. The side length is the full
side length and the normalization is for ordinary Lebesgue measure.
-/

public section

open scoped ENNReal

namespace IsotropicDrift.Foundations.CZ

open PDE

variable {d : ℕ}

/-- The angular frequency in one coordinate of the cube Dirichlet mode. -/
@[expose] noncomputable def cubeSineFrequency (R : ℝ) (k : ℕ) : ℝ := Real.pi * k / R

private noncomputable def sineArgument (z : Vec d) (R : ℝ) (k : Fin d → ℕ)
    (i : Fin d) (x : Vec d) : ℝ :=
  cubeSineFrequency R (k i) * (x i - (z i - R / 2))

/-- The tensor-product sine mode on the cube of side (R) centered at (z). -/
noncomputable def cubeDirichletSine (z : Vec d) (R : ℝ) (k : Fin d → ℕ) (x : Vec d) : ℝ :=
  Real.sqrt (2 / R) ^ d * ∏ i : Fin d, Real.sin (sineArgument z R k i x)

/-- Evaluate a sine mode using the cube center and full side length. -/
theorem cube_dirichlet_sine_apply (z : Vec d) (R : ℝ) (k : Fin d → ℕ) (x : Vec d) :
    cubeDirichletSine z R k x =
      Real.sqrt (2 / R) ^ d *
        ∏ i : Fin d, Real.sin (cubeSineFrequency R (k i) * (x i - (z i - R / 2))) := by
  rw [cubeDirichletSine]
  rfl

/-- The eigenvalue attached to the cube sine mode. -/
@[expose] noncomputable def cubeDirichletEigenvalue (R : ℝ) (k : Fin d → ℕ) : ℝ :=
  Real.pi ^ 2 * (∑ i : Fin d, (k i : ℝ) ^ 2) / R ^ 2

private theorem hasFDerivAt_sineArgument (z : Vec d) (R : ℝ) (k : Fin d → ℕ)
    (i : Fin d) (x : Vec d) :
    HasFDerivAt (sineArgument z R k i)
      (cubeSineFrequency R (k i) • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) x := by
  exact ((ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).hasFDerivAt.sub_const
    (z i - R / 2)).const_mul _

private theorem coordDeriv_product (f : Fin d → Vec d → ℝ) (i : Fin d) (x : Vec d)
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) (hz : ∀ j, j ≠ i → euclideanCoordDeriv i (f j) x = 0) :
    euclideanCoordDeriv i (fun y => ∏ j : Fin d, f j y) x =
      (∏ j ∈ Finset.univ.erase i, f j x) * euclideanCoordDeriv i (f i) x := by
  unfold euclideanCoordDeriv at hz ⊢
  rw [fderiv_finsetProd (fun j _ => hf j), sum_apply]
  rw [Finset.sum_eq_single i]
  · rw [smul_apply, smul_eq_mul]
  · intro j _ hj
    rw [smul_apply, hz j hj, smul_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

private theorem coordDeriv_sinArgument (z : Vec d) (R : ℝ) (k : Fin d → ℕ)
    (i j : Fin d) (x : Vec d) :
    euclideanCoordDeriv i (fun y => Real.sin (sineArgument z R k j y)) x =
      if i = j then cubeSineFrequency R (k j) * Real.cos (sineArgument z R k j x) else 0 := by
  have h := (Real.hasDerivAt_sin (sineArgument z R k j x)).comp_hasFDerivAt x
    (hasFDerivAt_sineArgument z R k j x)
  unfold euclideanCoordDeriv
  change fderiv ℝ (Real.sin ∘ sineArgument z R k j) x (basisVec i) = _
  rw [h.fderiv]
  by_cases hij : i = j
  · subst j
    simp [basisVec_apply, mul_comm]
  · simp [basisVec_apply, hij, Ne.symm hij]

private theorem coordDeriv_sineMode (z : Vec d) (R : ℝ) (k : Fin d → ℕ)
    (i : Fin d) :
    euclideanCoordDeriv i (cubeDirichletSine z R k) = fun x =>
      (Real.sqrt (2 / R) ^ d * cubeSineFrequency R (k i)) *
        (∏ j ∈ Finset.univ.erase i, Real.sin (sineArgument z R k j x)) *
        Real.cos (sineArgument z R k i x) := by
  funext x
  let f := fun j y => Real.sin (sineArgument z R k j y)
  have hf (j : Fin d) : DifferentiableAt ℝ (f j) x :=
    (Real.hasDerivAt_sin _).differentiableAt.comp x (hasFDerivAt_sineArgument z R k j x).differentiableAt
  have hP : DifferentiableAt ℝ (fun y => ∏ j : Fin d, f j y) x :=
    (HasFDerivAt.finsetProd (u := Finset.univ) fun j _ => (hf j).hasFDerivAt).differentiableAt
  have hz (j : Fin d) (hj : j ≠ i) : euclideanCoordDeriv i (f j) x = 0 := by
    simp only [f, coordDeriv_sinArgument, ite_eq_right hj.symm]
  unfold cubeDirichletSine
  change fderiv ℝ (fun y => Real.sqrt (2 / R) ^ d * ∏ j : Fin d, f j y) x (basisVec i) = _
  rw [(hP.hasFDerivAt.const_mul _).fderiv, smul_apply, smul_eq_mul]
  change _ * euclideanCoordDeriv i (fun y => ∏ j : Fin d, f j y) x = _
  rw [coordDeriv_product f i x hf hz]
  rw [show euclideanCoordDeriv i (f i) x =
      cubeSineFrequency R (k i) * Real.cos (sineArgument z R k i x) by
        simp only [f, coordDeriv_sinArgument, ↓reduceIte]]
  dsimp only [f]
  ring

private theorem coordSecondDeriv_sineMode (z : Vec d) (R : ℝ) (k : Fin d → ℕ)
    (i : Fin d) (x : Vec d) :
    euclideanCoordSecondDeriv i i (cubeDirichletSine z R k) x =
      -(cubeSineFrequency R (k i) ^ 2) * cubeDirichletSine z R k x := by
  let f := fun j y => Real.sin (sineArgument z R k j y)
  have hf (j : Fin d) : DifferentiableAt ℝ (f j) x :=
    (Real.hasDerivAt_sin _).differentiableAt.comp x (hasFDerivAt_sineArgument z R k j x).differentiableAt
  let P := fun y => ∏ j ∈ Finset.univ.erase i, f j y
  have hPd : DifferentiableAt ℝ P x :=
    (HasFDerivAt.finsetProd fun j _ => (hf j).hasFDerivAt).differentiableAt
  have hPzero : fderiv ℝ P x (basisVec i) = 0 := by
    dsimp only [P]
    rw [fderiv_finsetProd (fun j _ => hf j), sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    rw [smul_apply]
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hzero : fderiv ℝ (f j) x (basisVec i) = 0 :=
      (coordDeriv_sinArgument z R k i j x).trans (ite_eq_right hji.symm)
    rw [hzero, smul_zero]
  have hcos := (Real.hasDerivAt_cos (sineArgument z R k i x)).comp_hasFDerivAt x
    (hasFDerivAt_sineArgument z R k i x)
  let a := Real.sqrt (2 / R) ^ d * cubeSineFrequency R (k i)
  unfold euclideanCoordSecondDeriv
  rw [coordDeriv_sineMode]
  change fderiv ℝ ((fun y => a * P y) * (Real.cos ∘ sineArgument z R k i)) x (basisVec i) = _
  rw [((hPd.hasFDerivAt.const_mul a).mul hcos).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    hPzero, mul_zero, add_zero, ContinuousLinearMap.proj_apply, basisVec_apply,
    ↓reduceIte, mul_one]
  have hprod : P x * f i x = ∏ j : Fin d, f j x :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  unfold cubeDirichletSine
  change _ = -(cubeSineFrequency R (k i) ^ 2) * (Real.sqrt (2 / R) ^ d * (∏ j : Fin d, f j x))
  rw [← hprod]
  dsimp only [a, f]
  ring

/-- The cube sine mode is smooth as a function on the whole ambient space. -/
theorem cont_diff_cube_dirichlet_sine (z : Vec d) (R : ℝ) (k : Fin d → ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (cubeDirichletSine z R k) := by
  unfold cubeDirichletSine
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact Real.contDiff_sin.comp (by unfold sineArgument; fun_prop)

/-- A positive multi-index gives a nonzero mode at the point one quarter
wavelength from each lower face. -/
theorem cube_dirichlet_sine_nonzero (z : Vec d) {R : ℝ} (hR : 0 < R) {k : Fin d → ℕ}
    (hk : ∀ i, 0 < k i) :
    cubeDirichletSine z R k (fun i => z i - R / 2 + R / (2 * k i)) ≠ 0 := by
  have harg (i : Fin d) :
      sineArgument z R k i (fun i => z i - R / 2 + R / (2 * k i)) = Real.pi / 2 := by
    have hn : (k i : ℝ) ≠ 0 := by exact_mod_cast (hk i).ne'
    unfold sineArgument cubeSineFrequency
    dsimp only
    rw [add_sub_cancel_left]
    field_simp
  simp only [cubeDirichletSine, harg, Real.sin_pi_div_two, Finset.prod_const_one, mul_one]
  exact pow_ne_zero _ (Real.sqrt_pos.2 (by positivity)).ne'

/-- The tensor-product sine mode solves the classical Laplacian eigenvalue equation. -/
theorem neg_laplacian_cube_dirichlet_sine (z : Vec d) (R : ℝ) (k : Fin d → ℕ) (x : Vec d) :
    -euclideanCoordLaplacian (cubeDirichletSine z R k) x =
      cubeDirichletEigenvalue R k * cubeDirichletSine z R k x := by
  simp only [euclideanCoordLaplacian, coordSecondDeriv_sineMode, neg_mul, Finset.sum_neg_distrib,
    neg_neg, ← Finset.sum_mul]
  congr 1
  simp only [cubeDirichletEigenvalue, cubeSineFrequency, div_eq_mul_inv, mul_pow, inv_pow, Finset.sum_mul, Finset.mul_sum]

/-- The sine mode vanishes on either face perpendicular to any coordinate axis. -/
theorem cube_dirichlet_sine_eq_zero_of_face (z : Vec d) {R : ℝ} (hR : 0 < R)
    (k : Fin d → ℕ) (x : Vec d) (i : Fin d) (hx : x i = z i - R / 2 ∨ x i = z i + R / 2) :
    cubeDirichletSine z R k x = 0 := by
  have hangle : sineArgument z R k i x = 0 ∨ sineArgument z R k i x = (k i : ℝ) * Real.pi := by
    rcases hx with hx | hx
    · left
      simp [sineArgument, hx]
    · right
      rw [sineArgument, hx, show z i + R / 2 - (z i - R / 2) = R by ring, cubeSineFrequency,
        div_mul_cancel₀ _ hR.ne', mul_comm]
  have hzero : Real.sin (sineArgument z R k i x) = 0 := by
    rcases hangle with h | h
    · rw [h, Real.sin_zero]
    · rw [h, Real.sin_nat_mul_pi]
  unfold cubeDirichletSine
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]

/-- Every positive multi-index has eigenvalue at least the first Dirichlet eigenvalue. -/
theorem cube_dirichlet_eigenvalue_lower_bound (R : ℝ) {k : Fin d → ℕ}
    (hk : ∀ i, 0 < k i) :
    (d : ℝ) * Real.pi ^ 2 / R ^ 2 ≤ cubeDirichletEigenvalue R k := by
  have hsum : (d : ℝ) ≤ ∑ i : Fin d, (k i : ℝ) ^ 2 := by
    calc
      _ = ∑ _ : Fin d, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have h : (1 : ℝ) ≤ k i := by exact_mod_cast hk i
        nlinarith only [h, sq_nonneg ((k i : ℝ) - 1)]
  unfold cubeDirichletEigenvalue
  rw [mul_comm (d : ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) (sq_nonneg _)

end IsotropicDrift.Foundations.CZ
