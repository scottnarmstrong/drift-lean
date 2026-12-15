/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.GreenPotential
public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
public import IsotropicDrift.Foundations.NewtonForms.GreenWeights
public import PDEFoundation.PDE.WeakDivergenceForm
import IsotropicDrift.Foundations.NewtonGreen.GreenSolve
import IsotropicDrift.Foundations.NewtonForms.MollifierScaling
import PDEFoundation.Measure.BallVolume

/-! # The smooth-current test pair and cell weights

Section 11, comparison step (*The new residual*) and substep tests, family
*Smooth currents*. For `V = S Φ_S(x - ·) eᵢ` and the ball `U = B_{6S}(z)`, with
`x ∈ B_{2S}(z)`, the field `F = V + ∇Ψ`, where `Ψ ∈ H¹₀(U)` solves
`-Δ Ψ = ∇·V`, satisfies `|F| + S^{1/2} [F]_{C^{0,1/2}(U)} + S |∇V| ≤ C S^{1-d}`
("`(0, V)` is a test pair (Schauder estimate on the ball)"), and the weights
`a_W = 1_{S_z}(W) ⨍_{3W/2} F` satisfy `|a_W| ≤ C S^{1-d}` and
`|∇_x a_W| ≤ C S^{-d}`, the latter as a Lipschitz estimate in `x`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

/-- The divergence of the test field `V = S Φ_S(x - ·) eᵢ`. -/
@[expose] noncomputable def smoothCurrentSource (S : ℝ) (i : Fin d) (x : Vec d)
    (y : Vec d) : ℝ :=
  -(S * euclideanCoordDeriv i (radialMollifier S) (x - y))

/-- The test field `V = S Φ_S(x - ·) eᵢ`. -/
@[expose] noncomputable def smoothCurrentTest (S : ℝ) (i : Fin d) (x : Vec d)
    (y : Vec d) : Vec d :=
  Pi.single i (S * radialMollifier S (x - y))

/-- The field `F = V + ∇Ψ` of the test pair `(0, V)` on `B_{6S}(z)`, with `∇Ψ`
given by the Green derivative potential of `∇·V`. -/
@[expose] noncomputable def smoothCurrentField (S : ℝ) (z : Vec d) (i : Fin d)
    (x : Vec d) (y : Vec d) : Vec d :=
  fun k => smoothCurrentTest S i x y k +
    ballGreenGradientPotential z (6 * S) (2 / 3) (smoothCurrentSource S i x) k y

/-- The derivative of `V_x(y)` in `y` is the source. -/
theorem fderiv_smoothCurrentTest_apply (S : ℝ) (i : Fin d) (x y : Vec d) :
    fderiv ℝ (fun w => S * radialMollifier S (x - w)) y (basisVec i) =
      smoothCurrentSource S i x y := by
  have hd : DifferentiableAt ℝ (radialMollifier (d := d) S) (x - y) :=
    (contDiff_radialMollifier d S).differentiable (by simp) _
  have h : HasFDerivAt (fun w : Vec d => S * radialMollifier S (x - w))
      (S • (fderiv ℝ (radialMollifier S) (x - y)).comp
        (-ContinuousLinearMap.id ℝ (Vec d))) y :=
    (hd.hasFDerivAt.comp y
      ((ContinuousLinearMap.id ℝ (Vec d)).hasFDerivAt.const_sub x)).const_mul S
  rw [h.fderiv]
  unfold smoothCurrentSource euclideanCoordDeriv
  simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, smul_eq_mul, mul_neg]

private theorem continuous_source (S : ℝ) (i : Fin d) (x : Vec d) :
    Continuous (smoothCurrentSource S i x) :=
  (continuous_const.mul ((contDiff_euclideanCoordDeriv
    (contDiff_radialMollifier d S) i).continuous.comp
      (continuous_const.sub continuous_id))).neg

private theorem source_eq_zero {S : ℝ} (hS : 0 < S) (i : Fin d) {x y : Vec d}
    (hy : S < vecEuclideanNorm (x - y)) : smoothCurrentSource S i x y = 0 := by
  have h : x - y ∉ tsupport (radialMollifier (d := d) S) := by
    rw [tsupport_radialMollifier_eq_closedBall d hS,
      mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero]
    exact not_le.mpr hy
  unfold smoothCurrentSource euclideanCoordDeriv
  rw [fderiv_of_notMem_tsupport ℝ h, zero_apply, mul_zero, neg_zero]

/-- The `L^{2d}` norm over a ball of radius at most `4S` of a function bounded by
`M` and supported in a sup-ball of side `2rS`. -/
private theorem eLpNorm_two_dim_le [NeZero d] {g : Vec d → ℝ} (hg : Continuous g)
    {A : Set (Vec d)} {c : Vec d} {r M : ℝ} (hr : 0 < r)
    (hb : ∀ y, |g y| ≤ M) (hs : ∀ y ∈ A, y ∉ Metric.ball c r → g y = 0)
    (hA : MeasurableSet A) :
    eLpNorm g (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict A) ≤
      ENNReal.ofReal (M * (2 * r) ^ (1 / 2 : ℝ)) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hq : (0 : ℝ) < 2 * d := by positivity
  have hae : g =ᵐ[volume.restrict A] (Metric.ball c r).indicator g := by
    filter_upwards [ae_restrict_mem hA] with y hy
    by_cases h : y ∈ Metric.ball c r
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hs y hy h]
  rw [eLpNorm_congr_ae hae, eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.measurableSet]
  refine (eLpNorm_le_of_ae_bound (C := M) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact hb y)).trans ?_
  have hvol : (volume.restrict A).restrict (Metric.ball c r) univ ≤
      ENNReal.ofReal ((2 * r) ^ d) := by
    rw [Measure.restrict_apply_univ]
    refine (Measure.restrict_apply_le _ _).trans ?_
    rw [Real.volume_pi_ball c hr, Fintype.card_fin]
  rw [ENNReal.toReal_ofReal hq.le, mul_comm M, ENNReal.ofReal_mul
    (Real.rpow_nonneg (by positivity) _)]
  refine mul_le_mul_left ?_ _
  refine (ENNReal.rpow_le_rpow hvol (inv_nonneg.mpr hq.le)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.mpr hq.le),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 2
  field_simp

private theorem supBall_of_euclidean {S : ℝ} {c y : Vec d} {r : ℝ} (hr : 0 < r)
    (h : vecEuclideanNorm (y - c) ≤ r * S) (hS : 0 < S) {ρ : ℝ} (hρ : r * S < ρ) :
    y ∈ Metric.ball c ρ := by
  have h0 : 0 < ρ := (mul_pos hr hS).trans hρ
  rw [Metric.mem_ball, dist_pi_lt_iff h0]
  intro k
  rw [Real.dist_eq]
  exact ((abs_apply_le_vecEuclideanNorm (y - c) k).trans h).trans_lt hρ

/-- The test pair `(0, V)`: bounds on `F = V + ∇Ψ` and on `∇V`, uniformly for
`x ∈ B_{2S}(z)`, and their Lipschitz dependence on `x`. -/
theorem exists_smoothCurrentField_bounds (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ (z : Vec d) (i : Fin d),
      ∀ x ∈ euclideanClosedBall z (2 * S),
        (∀ k, ∀ y ∈ euclideanClosedBall z (6 * S),
          |smoothCurrentField S z i x y k| ≤ C * S ^ (1 - (d : ℝ))) ∧
        (∀ k, ∀ y ∈ euclideanClosedBall z (6 * S), ∀ y' ∈ euclideanClosedBall z (6 * S),
          |smoothCurrentField S z i x y' k - smoothCurrentField S z i x y k| ≤
            C * S ^ (1 / 2 - (d : ℝ)) * vecEuclideanNorm (y' - y) ^ (1 / 2 : ℝ)) ∧
        (∀ j y, |fderiv ℝ (fun w => S * radialMollifier S (x - w)) y (basisVec j)| ≤
          C * S ^ (-(d : ℝ))) ∧
        (∀ x' ∈ euclideanClosedBall z (2 * S), ∀ k, ∀ y ∈ euclideanClosedBall z (6 * S),
          |smoothCurrentField S z i x' y k - smoothCurrentField S z i x y k| ≤
            C * S ^ (-(d : ℝ)) * vecEuclideanNorm (x' - x)) := by
  have : NeZero d := ⟨by omega⟩
  have hθ0 : (0 : ℝ) < 2 / 3 := by norm_num
  have hθ1 : (2 / 3 : ℝ) < 1 := by norm_num
  obtain ⟨CG, hCG, hG⟩ := ballGreenGradientPotential_bounds (d := d) (by omega) hθ0 hθ1
  obtain ⟨CK, hCK, hK⟩ := eLpNorm_ballGreenDeriv_le (d := d) (by omega) hθ0 hθ1
  obtain ⟨M, hM, hmol⟩ := exists_coordDeriv_radialMollifier_bounds d
  let A : ℝ := radialMollifierNormalizer d * expNegInvGlue 1
  have hA : 0 ≤ A := mul_nonneg (radialMollifierNormalizer_pos d).le (expNegInvGlue.nonneg _)
  let r6 : ℝ := (6 : ℝ) ^ (1 / 2 : ℝ)
  have hr6 : 0 ≤ r6 := Real.rpow_nonneg (by norm_num) _
  let r4 : ℝ := (4 : ℝ) ^ (1 / 2 : ℝ)
  have hr4 : 0 ≤ r4 := Real.rpow_nonneg (by norm_num) _
  let r10 : ℝ := (10 : ℝ) ^ (1 / 2 : ℝ)
  have hr10 : 0 ≤ r10 := Real.rpow_nonneg (by norm_num) _
  let C₁ : ℝ := A + CG * r6 * (M * r4)
  let C₂ : ℝ := max ((d : ℝ) * M) (2 * A) + CG * (M * r4)
  let C₃ : ℝ := M
  let C₄ : ℝ := (d : ℝ) * M + CG * r6 * (M * r10)
  have hC₁ : 0 ≤ C₁ := add_nonneg hA (mul_nonneg (mul_nonneg hCG hr6) (mul_nonneg hM hr4))
  have hdM : 0 ≤ (d : ℝ) * M := mul_nonneg (Nat.cast_nonneg d) hM
  have hC₂ : 0 ≤ C₂ := add_nonneg (hdM.trans (le_max_left _ _))
    (mul_nonneg hCG (mul_nonneg hM hr4))
  have hC₄ : 0 ≤ C₄ := add_nonneg hdM
    (mul_nonneg (mul_nonneg hCG hr6) (mul_nonneg hM hr10))
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun {S} hS z i x hx => ?_⟩
  have hR : 0 < 6 * S := by positivity
  rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)] at hx
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  -- scale identities
  have hinv : S⁻¹ ^ d = S ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg hS.le, Real.rpow_natCast, inv_pow]
  let e₀ : ℝ := S ^ (-(d : ℝ))
  have he₀ : 0 ≤ e₀ := Real.rpow_nonneg hS.le _
  have e₁ : S ^ (1 - (d : ℝ)) = S * e₀ := by
    rw [show 1 - (d : ℝ) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hS.ne', mul_comm]
  have ehalf : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) = S := by
    rw [← Real.rpow_add hS]
    norm_num
  have e₂ : S ^ (1 / 2 - (d : ℝ)) = S ^ (1 / 2 : ℝ) * e₀ := by
    rw [sub_eq_add_neg, Real.rpow_add hS]
  have hsq : 0 ≤ S ^ (1 / 2 : ℝ) := Real.rpow_nonneg hS.le _
  have hmul (a : ℝ) (ha : 0 ≤ a) : (a * S) ^ (1 / 2 : ℝ) =
      a ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) := Real.mul_rpow ha hS.le
  have hsource (x₀ y : Vec d) : |smoothCurrentSource S i x₀ y| ≤ M * e₀ := by
    unfold smoothCurrentSource
    rw [abs_neg, abs_mul, abs_of_pos hS]
    refine (mul_le_mul_of_nonneg_left (hmol hS i (x₀ - y)).1 hS.le).trans_eq ?_
    change S * (M * (S⁻¹ ^ d * S⁻¹)) = M * S ^ (-(d : ℝ))
    rw [← hinv]
    field_simp
  have hsupp {x₀ : Vec d} (hx₀ : vecEuclideanNorm (x₀ - z) ≤ 2 * S) {y : Vec d}
      (hy : y ∉ Metric.ball z (4 * S - S / 2)) : smoothCurrentSource S i x₀ y = 0 := by
    refine source_eq_zero hS i ?_
    by_contra h
    rw [not_lt] at h
    refine hy (supBall_of_euclidean (S := S) (r := 3) (by norm_num) ?_ hS (by linarith))
    have htri := vecEuclideanNorm_add_le (y - x₀) (x₀ - z)
    rw [show y - x₀ + (x₀ - z) = y - z by abel, vecEuclideanNorm_sub_comm y x₀] at htri
    linarith
  have hnorm {x₀ : Vec d} (hx₀ : vecEuclideanNorm (x₀ - z) ≤ 2 * S) :
      eLpNorm (smoothCurrentSource S i x₀) (ENNReal.ofReal (2 * (d : ℝ)))
          (volume.restrict (euclideanBall z (2 / 3 * (6 * S)))) ≤
        ENNReal.ofReal (M * e₀ * (r4 * S ^ (1 / 2 : ℝ))) := by
    have h := eLpNorm_two_dim_le (continuous_source S i x₀)
      (A := euclideanBall z (2 / 3 * (6 * S))) (c := x₀) (r := 2 * S) (M := M * e₀)
      (by positivity) (hsource x₀) (fun y _ hy => by
        refine source_eq_zero hS i ?_
        by_contra h
        rw [not_lt] at h
        refine hy (supBall_of_euclidean (S := S) (r := 1) one_pos ?_ hS (by linarith))
        rw [vecEuclideanNorm_sub_comm, one_mul]
        exact h) (measurableSet_euclideanBall _ _)
    rw [show 2 * (2 * S) = 4 * S by ring, hmul 4 (by norm_num)] at h
    exact h
  have hmem {x₀ : Vec d} (hx₀ : vecEuclideanNorm (x₀ - z) ≤ 2 * S) :
      MemLp (smoothCurrentSource S i x₀) (ENNReal.ofReal (2 * (d : ℝ)))
        (volume.restrict (euclideanBall z (2 / 3 * (6 * S)))) :=
    (hnorm hx₀).trans_lt ENNReal.ofReal_lt_top
  have htoReal {x₀ : Vec d} (hx₀ : vecEuclideanNorm (x₀ - z) ≤ 2 * S) :
      (eLpNorm (smoothCurrentSource S i x₀) (ENNReal.ofReal (2 * (d : ℝ)))
          (volume.restrict (euclideanBall z (2 / 3 * (6 * S))))).toReal ≤
        M * e₀ * (r4 * S ^ (1 / 2 : ℝ)) :=
    ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg hM he₀) (mul_nonneg hr4 hsq)) (hnorm hx₀)
  have hmolS (w : Vec d) : |radialMollifier S w| ≤ A * e₀ := radialMollifier_le hS w
  -- the test field and its increments
  have hV (k : Fin d) (y : Vec d) : |smoothCurrentTest S i x y k| ≤ A * (S * e₀) := by
    unfold smoothCurrentTest
    by_cases hk : k = i
    · subst k
      rw [Pi.single_eq_same, abs_mul, abs_of_pos hS]
      refine (mul_le_mul_of_nonneg_left (hmolS _) hS.le).trans_eq ?_
      ring
    · rw [Pi.single_eq_of_ne hk, abs_zero]
      exact mul_nonneg hA (mul_nonneg hS.le he₀)
  have hDV (j : Fin d) (x₀ y : Vec d) :
      |fderiv ℝ (fun w => S * radialMollifier S (x₀ - w)) y (basisVec j)| ≤ M * e₀ := by
    have hd' : DifferentiableAt ℝ (radialMollifier (d := d) S) (x₀ - y) :=
      (contDiff_radialMollifier d S).differentiable (by simp) _
    have h : HasFDerivAt (fun w : Vec d => S * radialMollifier S (x₀ - w))
        (S • (fderiv ℝ (radialMollifier S) (x₀ - y)).comp
          (-ContinuousLinearMap.id ℝ (Vec d))) y :=
      (hd'.hasFDerivAt.comp y
        ((ContinuousLinearMap.id ℝ (Vec d)).hasFDerivAt.const_sub x₀)).const_mul S
    have heq : fderiv ℝ (fun w => S * radialMollifier S (x₀ - w)) y (basisVec j) =
        -(S * euclideanCoordDeriv j (radialMollifier S) (x₀ - y)) := by
      rw [h.fderiv]
      unfold euclideanCoordDeriv
      simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply, map_neg, smul_eq_mul, mul_neg]
    rw [heq, abs_neg, abs_mul, abs_of_pos hS]
    refine (mul_le_mul_of_nonneg_left (hmol hS j (x₀ - y)).1 hS.le).trans_eq ?_
    change S * (M * (S⁻¹ ^ d * S⁻¹)) = M * S ^ (-(d : ℝ))
    rw [← hinv]
    field_simp
  -- Lipschitz bound for `w ↦ S Φ_S(w)`
  have hlip (a b : Vec d) : |S * radialMollifier S a - S * radialMollifier S b| ≤
      (d : ℝ) * (M * e₀) * ‖a - b‖ := by
    have hdiff : Differentiable ℝ (fun w : Vec d => S * radialMollifier S w) :=
      ((contDiff_radialMollifier d S).differentiable (by simp)).const_mul S
    have hbound (w : Vec d) : ‖fderiv ℝ (fun w : Vec d => S * radialMollifier S w) w‖ ≤
        (d : ℝ) * (M * e₀) := by
      have hco (j : Fin d) : |fderiv ℝ (fun w : Vec d => S * radialMollifier S w) w
          (basisVec j)| ≤ M * e₀ := by
        have hd' : DifferentiableAt ℝ (radialMollifier (d := d) S) w :=
          (contDiff_radialMollifier d S).differentiable (by simp) _
        rw [fderiv_const_mul hd', smul_apply, smul_eq_mul, abs_mul, abs_of_pos hS]
        refine (mul_le_mul_of_nonneg_left (hmol hS j w).1 hS.le).trans_eq ?_
        change S * (M * (S⁻¹ ^ d * S⁻¹)) = M * S ^ (-(d : ℝ))
        rw [← hinv]
        field_simp
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hM he₀)) fun v => ?_
      have hv : v = ∑ j, v j • basisVec j := by
        funext k
        simp [basisVec_apply, Finset.sum_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm (j : Fin d) : ‖fderiv ℝ (fun w : Vec d => S * radialMollifier S w) w
          (v j • basisVec j)‖ ≤ M * e₀ * ‖v‖ := by
        rw [map_smul, norm_smul, mul_comm]
        exact mul_le_mul (by rw [Real.norm_eq_abs]; exact hco j) (norm_le_pi_norm v j)
          (norm_nonneg _) (mul_nonneg hM he₀)
      refine (Finset.sum_le_sum fun j _ => hterm j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hdiff w) (fun w _ => hbound w) (mem_univ b) (mem_univ a)
    rwa [Real.norm_eq_abs] at h
  have hsupn (u : Vec d) : ‖u‖ ≤ vecEuclideanNorm u :=
    (pi_norm_le_iff_of_nonneg (vecEuclideanNorm_nonneg _)).mpr fun j => by
      rw [Real.norm_eq_abs]
      exact abs_apply_le_vecEuclideanNorm u j
  refine ⟨fun k y hy => ?_, fun k y hy y' hy' => ?_, fun j y => ?_,
    fun x' hx' k y hy => ?_⟩
  · have hg := (hG z hR (hmem hx) k).1 y hy
    have hg' : |ballGreenGradientPotential z (6 * S) (2 / 3) (smoothCurrentSource S i x) k y| ≤
        CG * r6 * (M * r4) * (S * e₀) := by
      refine hg.trans ?_
      rw [hmul 6 (by norm_num)]
      refine (mul_le_mul_of_nonneg_left (htoReal hx)
        (mul_nonneg hCG (mul_nonneg hr6 hsq))).trans_eq ?_
      change CG * (r6 * S ^ (1 / 2 : ℝ)) * (M * e₀ * (r4 * S ^ (1 / 2 : ℝ))) = _
      calc _ = CG * r6 * (M * r4) * ((S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ)) * e₀) := by ring
        _ = _ := by rw [ehalf]
    have h := (abs_add_le _ _).trans (add_le_add (hV k y) hg')
    refine h.trans ?_
    rw [e₁, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      (show C₁ ≤ C₁ + C₂ + C₃ + C₄ by
        have : 0 ≤ C₃ := hM
        linarith) (mul_nonneg hS.le he₀)
  · let h := vecEuclideanNorm (y' - y)
    have hh : 0 ≤ h := vecEuclideanNorm_nonneg _
    have hsh : 0 ≤ h ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh _
    have hVd : |smoothCurrentTest S i x y' k - smoothCurrentTest S i x y k| ≤
        max ((d : ℝ) * M) (2 * A) * (S ^ (1 / 2 : ℝ) * e₀) * h ^ (1 / 2 : ℝ) := by
      have hmax : 0 ≤ max ((d : ℝ) * M) (2 * A) := hdM.trans (le_max_left _ _)
      by_cases hk : k = i
      swap
      · simp only [smoothCurrentTest, Pi.single_eq_of_ne hk, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hmax (mul_nonneg hsq he₀)) hsh
      subst k
      simp only [smoothCurrentTest, Pi.single_eq_same]
      have hsplit : h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) = h := by
        rw [← Real.rpow_add' hh (by norm_num)]
        norm_num
      by_cases hsmall : h ≤ S
      · have hnorm' : ‖x - y' - (x - y)‖ ≤ h := by
          rw [sub_sub_sub_cancel_left, norm_sub_rev]
          exact hsupn _
        refine (hlip _ _).trans ((mul_le_mul_of_nonneg_left hnorm'
          (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hM he₀))).trans ?_)
        have hroot : h ≤ S ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by
          nth_rw 1 [← hsplit]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hh hsmall (by norm_num)) hsh
        calc (d : ℝ) * (M * e₀) * h ≤ (d : ℝ) * (M * e₀) *
              (S ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hroot
                (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hM he₀))
          _ = (d : ℝ) * M * (S ^ (1 / 2 : ℝ) * e₀) * h ^ (1 / 2 : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (mul_nonneg hsq he₀)) hsh
      · have h2 : |S * radialMollifier S (x - y') - S * radialMollifier S (x - y)| ≤
            2 * A * (S * e₀) := by
          have h₁ := hV i y'
          have h₂ := hV i y
          simp only [smoothCurrentTest, Pi.single_eq_same] at h₁ h₂
          refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
          ring
        have hroot : S ≤ S ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by
          nth_rw 1 [← ehalf]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hS.le (le_of_lt (not_le.mp hsmall)) (by norm_num)) hsq
        refine h2.trans ?_
        calc 2 * A * (S * e₀) ≤ 2 * A * ((S ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ)) * e₀) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot he₀)
                (mul_nonneg zero_le_two hA)
          _ = 2 * A * (S ^ (1 / 2 : ℝ) * e₀) * h ^ (1 / 2 : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
                (mul_nonneg hsq he₀)) hsh
    have hg := (hG z hR (hmem hx) k).2 y hy y' hy'
    have hg' : |ballGreenGradientPotential z (6 * S) (2 / 3) (smoothCurrentSource S i x) k y' -
          ballGreenGradientPotential z (6 * S) (2 / 3) (smoothCurrentSource S i x) k y| ≤
        CG * (M * r4) * (S ^ (1 / 2 : ℝ) * e₀) * h ^ (1 / 2 : ℝ) := by
      refine hg.trans ((mul_le_mul_of_nonneg_left (htoReal hx)
        (mul_nonneg hCG hsh)).trans_eq ?_)
      ring
    have htri : |smoothCurrentField S z i x y' k - smoothCurrentField S z i x y k| ≤
        |smoothCurrentTest S i x y' k - smoothCurrentTest S i x y k| +
          |ballGreenGradientPotential z (6 * S) (2 / 3) (smoothCurrentSource S i x) k y' -
            ballGreenGradientPotential z (6 * S) (2 / 3) (smoothCurrentSource S i x) k y| := by
      unfold smoothCurrentField
      rw [add_sub_add_comm]
      exact abs_add_le _ _
    refine htri.trans ((add_le_add hVd hg').trans ?_)
    rw [e₂, ← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hsq he₀)) hsh
    change C₂ ≤ C₁ + C₂ + C₃ + C₄
    have : 0 ≤ C₃ := hM
    linarith
  · refine (hDV j x y).trans (mul_le_mul_of_nonneg_right ?_ he₀)
    change C₃ ≤ C₁ + C₂ + C₃ + C₄
    linarith
  · rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)] at hx'
    let h := vecEuclideanNorm (x' - x)
    have hh : 0 ≤ h := vecEuclideanNorm_nonneg _
    have hVd : |smoothCurrentTest S i x' y k - smoothCurrentTest S i x y k| ≤
        (d : ℝ) * M * e₀ * h := by
      by_cases hk : k = i
      swap
      · simp only [smoothCurrentTest, Pi.single_eq_of_ne hk, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hdM he₀) hh
      subst k
      simp only [smoothCurrentTest, Pi.single_eq_same]
      refine (hlip _ _).trans ?_
      rw [sub_sub_sub_cancel_right, mul_assoc (d : ℝ) M]
      exact mul_le_mul_of_nonneg_left (hsupn _)
        (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hM he₀))
    let g : Vec d → ℝ := fun w => smoothCurrentSource S i x' w - smoothCurrentSource S i x w
    have hgb (w : Vec d) : |g w| ≤ M * e₀ * S⁻¹ * h := by
      have h₁ := (hmol hS i (x - w)).2 (x' - w)
      rw [sub_sub_sub_cancel_right] at h₁
      have heq : g w = -(S * (euclideanCoordDeriv i (radialMollifier S) (x' - w) -
          euclideanCoordDeriv i (radialMollifier S) (x - w))) := by
        dsimp only [g, smoothCurrentSource]
        ring
      rw [heq, abs_neg, abs_mul, abs_of_pos hS]
      refine (mul_le_mul_of_nonneg_left h₁ hS.le).trans_eq ?_
      change S * (M * (S⁻¹ ^ d * S⁻¹ * S⁻¹) * h) = M * S ^ (-(d : ℝ)) * S⁻¹ * h
      rw [← hinv]
      field_simp
    have hgn : eLpNorm g (ENNReal.ofReal (2 * (d : ℝ)))
          (volume.restrict (euclideanBall z (2 / 3 * (6 * S)))) ≤
        ENNReal.ofReal (M * e₀ * S⁻¹ * h * (r10 * S ^ (1 / 2 : ℝ))) := by
      have h₁ := eLpNorm_two_dim_le
        ((continuous_source S i x').sub (continuous_source S i x))
        (A := euclideanBall z (2 / 3 * (6 * S))) (c := z) (r := 5 * S)
        (M := M * e₀ * S⁻¹ * h) (by positivity) hgb (fun w _ hw => by
          have h5 : w ∉ Metric.ball z (4 * S - S / 2) := fun hmem' =>
            hw (Metric.ball_subset_ball (by linarith) hmem')
          change smoothCurrentSource S i x' w - smoothCurrentSource S i x w = 0
          rw [hsupp hx' h5, hsupp hx h5, sub_self]) (measurableSet_euclideanBall _ _)
      rw [show 2 * (5 * S) = 10 * S by ring, hmul 10 (by norm_num)] at h₁
      exact h₁
    have hgm : MemLp g (ENNReal.ofReal (2 * (d : ℝ)))
        (volume.restrict (euclideanBall z (2 / 3 * (6 * S)))) :=
      hgn.trans_lt ENNReal.ofReal_lt_top
    have hgG := (hG z hR hgm k).1 y hy
    have hlin : ballGreenGradientPotential z (6 * S) (2 / 3) g k y =
        ballGreenGradientPotential z (6 * S) (2 / 3) (smoothCurrentSource S i x') k y -
          ballGreenGradientPotential z (6 * S) (2 / 3) (smoothCurrentSource S i x) k y := by
      have : IsFiniteMeasure (volume.restrict (euclideanBall z (2 / 3 * (6 * S)))) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (volume_euclideanBall_ne_top z (by positivity)).lt_top⟩
      have hker : Integrable (ballGreenDeriv z (6 * S) k y)
          (volume.restrict (euclideanBall z (2 / 3 * (6 * S)))) := by
        have hq : (1 : ℝ) ≤ (2 * (d : ℝ)) / (2 * (d : ℝ) - 1) := by
          rw [le_div_iff₀ (by linarith)]
          linarith
        have hm : MemLp (ballGreenDeriv z (6 * S) k y)
            (ENNReal.ofReal ((2 * (d : ℝ)) / (2 * (d : ℝ) - 1)))
            (volume.restrict (euclideanBall z (2 / 3 * (6 * S)))) :=
          (hK z y hR hy k).trans_lt ENNReal.ofReal_lt_top
        exact hm.integrable (ENNReal.one_le_ofReal.mpr hq)
      have hI (x₀ : Vec d) (hx₀ : vecEuclideanNorm (x₀ - z) ≤ 2 * S) :
          Integrable (fun w => ballGreenDeriv z (6 * S) k y w * smoothCurrentSource S i x₀ w)
            (volume.restrict (euclideanBall z (2 / 3 * (6 * S)))) := by
        refine hker.mul_bdd (c := M * e₀) (continuous_source S i x₀).aestronglyMeasurable
          (Filter.Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs]
        exact hsource x₀ w
      unfold ballGreenGradientPotential
      rw [← integral_sub (hI x' hx') (hI x hx)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w => mul_sub _ _ _)
    have hg' : |ballGreenGradientPotential z (6 * S) (2 / 3) g k y| ≤
        CG * r6 * (M * r10) * e₀ * h := by
      refine hgG.trans ?_
      rw [hmul 6 (by norm_num)]
      have htr := ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM he₀) (inv_nonneg.mpr hS.le)) hh)
          (mul_nonneg hr10 hsq)) hgn
      refine (mul_le_mul_of_nonneg_left htr
        (mul_nonneg hCG (mul_nonneg hr6 hsq))).trans_eq ?_
      calc CG * (r6 * S ^ (1 / 2 : ℝ)) * (M * e₀ * S⁻¹ * h * (r10 * S ^ (1 / 2 : ℝ)))
          = CG * r6 * (M * r10) * e₀ * h *
              ((S ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ)) * S⁻¹) := by ring
        _ = _ := by rw [ehalf, mul_inv_cancel₀ hS.ne', mul_one]
    have htri : |smoothCurrentField S z i x' y k - smoothCurrentField S z i x y k| ≤
        |smoothCurrentTest S i x' y k - smoothCurrentTest S i x y k| +
          |ballGreenGradientPotential z (6 * S) (2 / 3) g k y| := by
      unfold smoothCurrentField
      rw [hlin, add_sub_add_comm]
      exact abs_add_le _ _
    refine htri.trans ((add_le_add hVd hg').trans ?_)
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ he₀) hh
    change C₄ ≤ C₁ + C₂ + C₃ + C₄
    have : 0 ≤ C₃ := hM
    linarith

end IsotropicDrift.Foundations.NewtonForms
