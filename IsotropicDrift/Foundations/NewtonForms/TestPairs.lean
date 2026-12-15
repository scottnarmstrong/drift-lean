/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonForms.SmoothCurrent
public import PDEFoundation.Measure.NormalizedLp
import IsotropicDrift.Foundations.NewtonForms.BallRepresentation
import IsotropicDrift.Foundations.NewtonForms.BallSolve
import IsotropicDrift.Foundations.NewtonGreen.GreenSolve
import PDEFoundation.Measure.BallVolume

/-! # The two test pairs of Section 11 and the associated cell weights

* `(0, V)` with `V = S Φ_S(x - ·) eᵢ`: `F = V + ∇Ψ` is the field of a weak
  solution `Ψ ∈ H¹₀(B_{6S}(z))` of `-Δ Ψ = ∇·V`, and the *smooth-current
  weights* `a_W = 1_{S_z}(W) ⨍_{3W/2} F` obey `|a_W| ≤ C S^{1-d}` and
  `|a_W(x') - a_W(x)| ≤ C S^{-d} |x' - x|`.
* `(φ 1_{V₂}/|V₂|, 0)` with `‖φ‖_{L̲^{2d}(V₂)} ≤ 1`, `V₂ = B_{2S}(z₀)` and
  `|z - z₀| ≤ 2.1 S`: the solution of `-σ Δ Ψ = φ 1_{V₂}/|V₂|` has a gradient
  representative `F` with `|F| ≤ C σ⁻¹ S^{1-d}` and Hölder seminorm of order
  `1/2` at most `C σ⁻¹ S^{1/2-d}` on the closed ball, and
  `p_W = ⨍_{3W/2} F = σ⁻¹ ⨍_{V₂} φ(x) ⨍_{3W/2} ∇_y G(y, x) dy dx`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

open Classical in
/-- The smooth-current cell weight `1_{S_z}(W) ⨍_{3W/2} (V + ∇Ψ)`. -/
@[expose] noncomputable def smoothCurrentWeight (S : ℝ) (z : Vec d) (Q : Set (Vec d))
    (s : Prop) (i : Fin d) (x : Vec d) : Vec d :=
  fun k => if s then integralAverage Q (fun y => smoothCurrentField S z i x y k) else 0

/-- The smooth-current weights satisfy `|a_W| ≤ C S^{1-d}` and
`|a_W(x') - a_W(x)| ≤ C S^{-d} |x' - x|` for `x, x' ∈ B_{2S}(z)`. -/
theorem exists_smoothCurrentWeight_bounds (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ (z : Vec d) {Q : Set (Vec d)},
      MeasurableSet Q → ∀ (s : Prop), (s → Q ⊆ euclideanBall z (6 * S)) →
      ∀ i k : Fin d, ∀ x ∈ euclideanClosedBall z (2 * S),
        |smoothCurrentWeight S z Q s i x k| ≤ C * S ^ (1 - (d : ℝ)) ∧
        ∀ x' ∈ euclideanClosedBall z (2 * S),
          |smoothCurrentWeight S z Q s i x' k - smoothCurrentWeight S z Q s i x k| ≤
            C * S ^ (-(d : ℝ)) * vecEuclideanNorm (x' - x) := by
  obtain ⟨C, hC, h⟩ := exists_smoothCurrentField_bounds d hd
  refine ⟨C, hC, fun {S} hS z {Q} hQ s hsub i k x hx => ?_⟩
  have hR : 0 < 6 * S := by positivity
  have he : 0 ≤ C * S ^ (1 - (d : ℝ)) := mul_nonneg hC (Real.rpow_nonneg hS.le _)
  have he' : 0 ≤ C * S ^ (-(d : ℝ)) := mul_nonneg hC (Real.rpow_nonneg hS.le _)
  by_cases hs : s
  swap
  · have h0 (w : Vec d) : smoothCurrentWeight S z Q s i w k = 0 := by
      simp only [smoothCurrentWeight, hs, ite_false]
    refine ⟨?_, fun x' _ => ?_⟩
    · rw [h0, abs_zero]
      exact he
    · rw [h0, h0, sub_zero, abs_zero]
      exact mul_nonneg he' (vecEuclideanNorm_nonneg _)
  have hQB := hsub hs
  have hfin : volume Q ≠ ⊤ :=
    ((measure_mono hQB).trans_lt (volume_euclideanBall_ne_top z hR.le).lt_top).ne
  have hclosed : ∀ y ∈ Q, y ∈ euclideanClosedBall z (6 * S) := by
    intro y hy
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp (hQB hy)).le
  have hrep (w : Vec d) : smoothCurrentWeight S z Q s i w k =
      integralAverage Q (fun y => smoothCurrentField S z i w y k) := by
    simp only [smoothCurrentWeight, hs, ite_true]
  have hint {w : Vec d} (hw : w ∈ euclideanClosedBall z (2 * S)) :
      IntegrableOn (fun y => smoothCurrentField S z i w y k) Q := by
    have hcont : ContinuousOn (fun y => smoothCurrentField S z i w y k)
        (euclideanClosedBall z (6 * S)) := by
      intro y hy
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have hb : ∀ᶠ y' in 𝓝[euclideanClosedBall z (6 * S)] y,
          ‖smoothCurrentField S z i w y' k - smoothCurrentField S z i w y k‖ ≤
            C * S ^ (1 / 2 - (d : ℝ)) * vecEuclideanNorm (y' - y) ^ (1 / 2 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with y' hy'
        rw [Real.norm_eq_abs]
        exact (h hS z i w hw).2.1 k y hy y' hy'
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
      have hc : Continuous fun y' : Vec d =>
          C * S ^ (1 / 2 - (d : ℝ)) * vecEuclideanNorm (y' - y) ^ (1 / 2 : ℝ) := by
        refine continuous_const.mul (Continuous.rpow_const ?_ fun _ => Or.inr (by norm_num))
        have hn : Continuous fun y' : Vec d => Real.sqrt (vecNormSq (y' - y)) :=
          Real.continuous_sqrt.comp
            (contDiff_vecNormSq.continuous.comp (continuous_id.sub continuous_const))
        exact hn.congr fun y' => by
          rw [← vecEuclideanNorm_sq, Real.sqrt_sq (vecEuclideanNorm_nonneg _)]
      have h0 := (hc.tendsto y).mono_left
        (nhdsWithin_le_nhds (s := euclideanClosedBall z (6 * S)))
      have hz : vecEuclideanNorm (y - y) = 0 := by
        rw [sub_self]
        simp [vecEuclideanNorm, vecNormSq, vecDot]
      rwa [hz, Real.zero_rpow (by norm_num), mul_zero] at h0
    exact (hcont.integrableOn_compact (isCompact_euclideanClosedBall z hR.le)).mono_set
      hclosed
  constructor
  · rw [hrep]
    exact abs_integralAverage_le hfin he fun y hy => (h hS z i x hx).1 k y (hclosed y hy)
  intro x' hx'
  rw [hrep, hrep]
  have hsub' : integralAverage Q (fun y => smoothCurrentField S z i x' y k) -
        integralAverage Q (fun y => smoothCurrentField S z i x y k) =
      integralAverage Q (fun y => smoothCurrentField S z i x' y k -
        smoothCurrentField S z i x y k) := by
    unfold integralAverage
    rw [integral_sub (hint hx') (hint hx), mul_sub]
  rw [hsub']
  exact abs_integralAverage_le hfin (mul_nonneg he' (vecEuclideanNorm_nonneg _))
    fun y hy => (h hS z i x hx).2.2.2 x' hx' k y (hclosed y hy)

/-- `F = V + ∇Ψ` for a weak solution `Ψ ∈ H¹₀(B_{6S}(z))` of `-Δ Ψ = ∇·V`. -/
theorem exists_smoothCurrent_solution (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S) (z : Vec d)
    (i : Fin d) {x : Vec d} (hx : x ∈ euclideanClosedBall z (2 * S)) :
    ∃ Ψ : H10Function (euclideanBall z (6 * S)),
      (∀ ψ : H10Function (euclideanBall z (6 * S)),
        (∫ y in euclideanBall z (6 * S), vecDot (Ψ.grad y) (ψ.grad y)) =
          -∫ y in euclideanBall z (6 * S),
            vecDot (smoothCurrentTest S i x y) (ψ.grad y)) ∧
      ∀ᵐ y ∂volumeOn (euclideanBall z (6 * S)),
        smoothCurrentField S z i x y = smoothCurrentTest S i x y + Ψ.grad y := by
  have : NeZero d := ⟨by omega⟩
  have hR : 0 < 6 * S := by positivity
  have hθ0 : (0 : ℝ) < 2 / 3 := by norm_num
  have hθ1 : (2 / 3 : ℝ) < 1 := by norm_num
  let B := euclideanBall z (6 * S)
  let A := euclideanBall z (2 / 3 * (6 * S))
  let f := smoothCurrentSource S i x
  rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)] at hx
  have hfc : Continuous f :=
    (continuous_const.mul ((contDiff_euclideanCoordDeriv
      (contDiff_radialMollifier d S) i).continuous.comp
        (continuous_const.sub continuous_id))).neg
  -- the support of the test field lies in the source ball
  have hsmall : ∀ y : Vec d, x - y ∈ tsupport (radialMollifier (d := d) S) → y ∈ A := by
    intro y hy
    rw [tsupport_radialMollifier_eq_closedBall d hS,
      mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero] at hy
    refine (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr ?_
    have htri := vecEuclideanNorm_add_le (y - x) (x - z)
    rw [show y - x + (x - z) = y - z by abel, vecEuclideanNorm_sub_comm y x] at htri
    linarith
  have hAB : A ⊆ B := by
    intro y hy
    refine (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr ?_
    have := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : (0 : ℝ) <
      2 / 3 * (6 * S))).mp hy
    linarith
  have hf0 : ∀ y ∉ A, f y = 0 := by
    intro y hy
    have h : x - y ∉ tsupport (radialMollifier (d := d) S) := fun h => hy (hsmall y h)
    change -(S * fderiv ℝ (radialMollifier S) (x - y) (basisVec i)) = 0
    rw [fderiv_of_notMem_tsupport ℝ h]
    simp
  have hind : A.indicator f = f := by
    funext y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hf0 y hy]
  have hfmem : MemLp f (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict A) := by
    have hsupp : HasCompactSupport f :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_euclideanClosedBall z (by positivity : (0 : ℝ) ≤ 2 / 3 * (6 * S)))
        fun y hy => by
          have hyA : y ∈ A := by
            by_contra h
            exact hy (hf0 y h)
          rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)]
          exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hyA).le
    exact (hfc.memLp_of_hasCompactSupport hsupp).mono_measure Measure.restrict_le_self
  obtain ⟨Ψ, -, hgrad, hsol⟩ := exists_ballGreen_h10_solution hd hR hθ0 hθ1 hfmem
  refine ⟨Ψ, fun ψ => ?_, Eventually.of_forall fun y => ?_⟩
  swap
  · funext k
    rw [Pi.add_apply, hgrad]
    rfl
  have h := (hsol ψ).2
  have hone (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
  have hzero : (∫ y in B, vecDot ((0 : Vec d → Vec d) y) (ψ.grad y)) = 0 := by
    simp [vecDot]
  simp only [hone] at h
  change (∫ y in B, vecDot (Ψ.grad y) (ψ.grad y)) =
    (∫ y in B, A.indicator f y * ψ.toFun y) -
      ∫ y in B, vecDot ((0 : Vec d → Vec d) y) (ψ.grad y) at h
  rw [hzero, sub_zero, hind] at h
  rw [h]
  -- integration by parts for the single nonzero component of the test field
  let V : Vec d → ℝ := fun y => S * radialMollifier S (x - y)
  have hV : ContDiff ℝ (⊤ : ℕ∞) V :=
    contDiff_const.mul ((contDiff_radialMollifier d S).comp (contDiff_const.sub contDiff_id))
  have hVs : Function.support V ⊆ {y | x - y ∈ tsupport (radialMollifier (d := d) S)} :=
    fun y hy => subset_tsupport _ (right_ne_zero_of_mul hy)
  have hclosedS : IsCompact (euclideanClosedBall x S) :=
    isCompact_euclideanClosedBall x hS.le
  have hVs' : tsupport V ⊆ euclideanClosedBall x S := by
    refine closure_minimal (fun y hy => ?_) (isClosed_euclideanClosedBall _ _)
    have h' := hVs hy
    change x - y ∈ tsupport (radialMollifier (d := d) S) at h'
    rw [tsupport_radialMollifier_eq_closedBall d hS,
      mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero,
      vecEuclideanNorm_sub_comm] at h'
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mpr h'
  have hVc : HasCompactSupport V :=
    HasCompactSupport.of_support_subset_isCompact hclosedS
      ((subset_tsupport V).trans hVs')
  have hVB : tsupport V ⊆ B := by
    intro y hy
    have h' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mp (hVs' hy)
    refine (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr ?_
    have htri := vecEuclideanNorm_add_le (y - x) (x - z)
    rw [show y - x + (x - z) = y - z by abel] at htri
    linarith
  have hw := ψ.hasWeakGradient i V hV hVc hVB
  have hl : (∫ y in B, f y * ψ.toFun y) =
      ∫ y in B, ψ.toFun y * fderiv ℝ V y (basisVec i) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change f y * ψ.toFun y = ψ.toFun y * fderiv ℝ V y (basisVec i)
    rw [fderiv_smoothCurrentTest_apply, mul_comm]
  rw [hl, hw]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change ψ.grad y i * V y = ∑ k, smoothCurrentTest S i x y k * ψ.grad y k
  rw [Finset.sum_eq_single i]
  · simp only [smoothCurrentTest, Pi.single_eq_same, V]
    ring
  · intro k _ hk
    simp only [smoothCurrentTest, Pi.single_eq_of_ne hk, zero_mul]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- Every weak solution `Ψ ∈ H¹₀(B_{6S}(z))` of `-Δ Ψ = ∇·V` satisfies
`F = V + ∇Ψ` almost everywhere. -/
theorem smoothCurrentField_ae_eq_of_solution (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    (z : Vec d) (i : Fin d) {x : Vec d} (hx : x ∈ euclideanClosedBall z (2 * S))
    (Ψ : H10Function (euclideanBall z (6 * S)))
    (hΨ : ∀ ψ : H10Function (euclideanBall z (6 * S)),
      (∫ y in euclideanBall z (6 * S), vecDot (Ψ.grad y) (ψ.grad y)) =
        -∫ y in euclideanBall z (6 * S),
          vecDot (smoothCurrentTest S i x y) (ψ.grad y)) :
    ∀ᵐ y ∂volumeOn (euclideanBall z (6 * S)),
      smoothCurrentField S z i x y = smoothCurrentTest S i x y + Ψ.grad y := by
  obtain ⟨Φ, hΦ, hfield⟩ := exists_smoothCurrent_solution hd hS z i hx
  have heq := h10_grad_ae_eq_of_forall_integral_eq (isOpen_euclideanBall _ _) Ψ Φ
    fun ψ => (hΨ ψ).trans (hΦ ψ).symm
  filter_upwards [heq, hfield] with y h₁ h₂
  rw [h₂, h₁]

/-- The test pair `(φ 1_{V₂}/|V₂|, 0)`: solvability, the Green-bound and Morrey
estimates for `F = ∇Ψ`, and the representation of the cell values `p_W`. -/
theorem exists_massTestPair_bounds (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S σ : ℝ}, 0 < S → 0 < σ → ∀ (z₀ z : Vec d),
      vecEuclideanNorm (z - z₀) ≤ 21 / 10 * S → ∀ {φ : Vec d → ℝ},
      MemLp φ (ENNReal.ofReal (2 * (d : ℝ)))
        (volume.restrict (euclideanBall z₀ (2 * S))) →
      eLpMeanNormOn (euclideanBall z₀ (2 * S)) (ENNReal.ofReal (2 * (d : ℝ))) φ ≤ 1 →
      ∃ F : Vec d → Vec d,
        (∃ Ψ : H10Function (euclideanBall z (6 * S)),
          ∀ ψ : H10Function (euclideanBall z (6 * S)),
            σ * (∫ y in euclideanBall z (6 * S), vecDot (Ψ.grad y) (ψ.grad y)) =
              ∫ y in euclideanBall z (6 * S),
                (euclideanBall z₀ (2 * S)).indicator
                  (fun x => (volume (euclideanBall z₀ (2 * S))).toReal⁻¹ * φ x) y *
                    ψ.toFun y) ∧
        (∀ Ψ : H10Function (euclideanBall z (6 * S)),
          (∀ ψ : H10Function (euclideanBall z (6 * S)),
            σ * (∫ y in euclideanBall z (6 * S), vecDot (Ψ.grad y) (ψ.grad y)) =
              ∫ y in euclideanBall z (6 * S),
                (euclideanBall z₀ (2 * S)).indicator
                  (fun x => (volume (euclideanBall z₀ (2 * S))).toReal⁻¹ * φ x) y *
                    ψ.toFun y) →
          Ψ.grad =ᵐ[volumeOn (euclideanBall z (6 * S))] F) ∧
        (∀ i, ∀ y ∈ euclideanClosedBall z (6 * S),
          |F y i| ≤ C * σ⁻¹ * S ^ (1 - (d : ℝ))) ∧
        (∀ i, ∀ y ∈ euclideanClosedBall z (6 * S), ∀ y' ∈ euclideanClosedBall z (6 * S),
          |F y' i - F y i| ≤
            C * σ⁻¹ * S ^ (1 / 2 - (d : ℝ)) * vecEuclideanNorm (y' - y) ^ (1 / 2 : ℝ)) ∧
        ∀ {Q : Set (Vec d)}, Q ⊆ euclideanBall z (6 * S) → ∀ i,
          integralAverage Q (fun y => F y i) =
            σ⁻¹ * integralAverage (euclideanBall z₀ (2 * S))
              (fun x => φ x * greenCellWeight z (6 * S) Q i x) := by
  have : NeZero d := ⟨by omega⟩
  have hθ0 : (0 : ℝ) < 7 / 10 := by norm_num
  have hθ1 : (7 / 10 : ℝ) < 1 := by norm_num
  obtain ⟨CG, hCG, hG⟩ := ballGreenGradientPotential_bounds (d := d) (by omega) hθ0 hθ1
  let ω : ℝ := (volume (euclideanBall (0 : Vec d) 1)).toReal
  have hω : 0 < ω := volume_euclideanBall_toReal_pos 0 one_pos
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let q : ℝ := 2 * (d : ℝ)
  have hq : 0 < q := by
    dsimp only [q]
    positivity
  -- the dimensional constant of the source norm
  let K : ℝ := (2 : ℝ) ^ (1 / 2 - (d : ℝ)) * ω ^ (q⁻¹ - 1)
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hω.le _)
  let r6 : ℝ := (6 : ℝ) ^ (1 / 2 : ℝ)
  have hr6 : 0 ≤ r6 := Real.rpow_nonneg (by norm_num) _
  refine ⟨CG * K * (r6 + 1), mul_nonneg (mul_nonneg hCG hK) (by linarith),
    fun {S σ} hS hσ z₀ z hz {φ} hφ hφ1 => ?_⟩
  have hR : 0 < 6 * S := by positivity
  have h2S : 0 < 2 * S := by positivity
  let B := euclideanBall z (6 * S)
  let A := euclideanBall z (7 / 10 * (6 * S))
  let V := euclideanBall z₀ (2 * S)
  have hV : MeasurableSet V := measurableSet_euclideanBall _ _
  have hA : MeasurableSet A := measurableSet_euclideanBall _ _
  have hVA : V ⊆ A := by
    intro y hy
    have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt h2S).mp hy
    refine (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr ?_
    have htri := vecEuclideanNorm_add_le (y - z₀) (-(z - z₀))
    rw [vecEuclideanNorm_neg, show y - z₀ + -(z - z₀) = y - z by abel] at htri
    linarith
  have hv0 : volume V ≠ 0 := (volume_euclideanBall_pos z₀ h2S).ne'
  have hvt : volume V ≠ ⊤ := volume_euclideanBall_ne_top z₀ h2S.le
  let m : ℝ := (volume V).toReal
  have hm : 0 < m := volume_euclideanBall_toReal_pos z₀ h2S
  have hmω : m = (2 * S) ^ d * ω :=
    volume_euclideanBall_toReal_eq_unit_mul_of_pos z₀ h2S
  let c : ℝ := σ⁻¹ * m⁻¹
  have hc : 0 ≤ c := mul_nonneg (inv_nonneg.mpr hσ.le) (inv_nonneg.mpr hm.le)
  let g : Vec d → ℝ := V.indicator fun x => c * φ x
  have hgmem : MemLp g (ENNReal.ofReal q) (volume.restrict A) := by
    refine MemLp.restrict A ?_
    exact (memLp_indicator_iff_restrict hV).mpr (hφ.const_mul c)
  have hφn : eLpNorm φ (ENNReal.ofReal q) (volume.restrict V) ≤ ENNReal.ofReal (m ^ q⁻¹) := by
    have h := hφ1
    rw [eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hvt.lt_top] at h
    have he : (1 / ENNReal.ofReal q).toReal = q⁻¹ := by
      rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le]
    change (volume V)⁻¹ ^ (1 / ENNReal.ofReal q).toReal *
      eLpNorm φ (ENNReal.ofReal q) (volume.restrict V) ≤ 1 at h
    rw [he] at h
    have hone : volume V ^ q⁻¹ * (volume V)⁻¹ ^ q⁻¹ = 1 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hq.le),
        ENNReal.mul_inv_cancel hv0 hvt, ENNReal.one_rpow]
    have h' := mul_le_mul_right h (volume V ^ q⁻¹)
    rw [← mul_assoc, hone, one_mul, mul_one] at h'
    refine h'.trans_eq ?_
    rw [← ENNReal.ofReal_rpow_of_pos hm, ENNReal.ofReal_toReal hvt]
  have hgn : (eLpNorm g (ENNReal.ofReal q) (volume.restrict A)).toReal ≤
      σ⁻¹ * (K * S ^ (1 / 2 - (d : ℝ))) := by
    have hb : 0 ≤ σ⁻¹ * (K * S ^ (1 / 2 - (d : ℝ))) :=
      mul_nonneg (inv_nonneg.mpr hσ.le) (mul_nonneg hK (Real.rpow_nonneg hS.le _))
    refine ENNReal.toReal_le_of_le_ofReal hb ?_
    have h1 : eLpNorm g (ENNReal.ofReal q) (volume.restrict A) =
        eLpNorm (fun x => c * φ x) (ENNReal.ofReal q) (volume.restrict V) := by
      dsimp only [g]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hV, Measure.restrict_restrict_of_subset hVA]
    have h2 : eLpNorm (fun x => c * φ x) (ENNReal.ofReal q) (volume.restrict V) ≤
        ENNReal.ofReal c * eLpNorm φ (ENNReal.ofReal q) (volume.restrict V) := by
      rw [show (fun x => c * φ x) = c • φ from rfl, eLpNorm_const_smul,
        Real.enorm_of_nonneg hc]
    rw [h1]
    refine h2.trans ((mul_le_mul_right hφn _).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul hc]
    congr 1
    have hpow : m⁻¹ * m ^ q⁻¹ = m ^ (q⁻¹ - 1) := by
      rw [Real.rpow_sub_one hm.ne', div_eq_inv_mul]
    have hscale : m ^ (q⁻¹ - 1) = K * S ^ (1 / 2 - (d : ℝ)) := by
      have hexp : (d : ℝ) * (q⁻¹ - 1) = 1 / 2 - (d : ℝ) := by
        have : (d : ℝ) ≠ 0 := by positivity
        dsimp only [q]
        field_simp
      rw [hmω, Real.mul_rpow (pow_nonneg h2S.le _) hω.le, ← Real.rpow_natCast,
        ← Real.rpow_mul h2S.le, hexp, Real.mul_rpow zero_le_two hS.le]
      dsimp only [K]
      ring
    dsimp only [c]
    rw [mul_assoc, hpow, hscale]
  obtain ⟨Ψ, -, hgrad, hsol⟩ := exists_ballGreen_h10_solution hd hR hθ0 hθ1 hgmem
  let F : Vec d → Vec d := fun y i => ballGreenGradientPotential z (6 * S) (7 / 10) g i y
  have hindg : A.indicator g = g := by
    funext y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
    · have hyV : y ∉ V := fun h => hy (hVA h)
      rw [indicator_of_notMem hy]
      exact (indicator_of_notMem hyV _).symm
  have hsq : 0 ≤ S ^ (1 / 2 : ℝ) := Real.rpow_nonneg hS.le _
  have hpow : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 - (d : ℝ)) = S ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_add hS]
    congr 1
    ring
  have he₁ : 0 ≤ S ^ (1 - (d : ℝ)) := Real.rpow_nonneg hS.le _
  have he₂ : 0 ≤ S ^ (1 / 2 - (d : ℝ)) := Real.rpow_nonneg hS.le _
  have hσi : 0 ≤ σ⁻¹ := inv_nonneg.mpr hσ.le
  have hweak : ∀ ψ : H10Function B,
      σ * (∫ y in B, vecDot (Ψ.grad y) (ψ.grad y)) =
        ∫ y in B, V.indicator (fun x => m⁻¹ * φ x) y * ψ.toFun y := by
    intro ψ
    have h := (hsol ψ).2
    have hone (v : Vec d) : matVecMul (1 : Mat d) v = v := Matrix.one_mulVec v
    have hzero : (∫ y in B, vecDot ((0 : Vec d → Vec d) y) (ψ.grad y)) = 0 := by
      simp [vecDot]
    simp only [hone] at h
    change (∫ y in B, vecDot (Ψ.grad y) (ψ.grad y)) =
      (∫ y in B, A.indicator g y * ψ.toFun y) -
        ∫ y in B, vecDot ((0 : Vec d → Vec d) y) (ψ.grad y) at h
    rw [hzero, sub_zero, hindg] at h
    rw [h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change σ * (g y * ψ.toFun y) = V.indicator (fun x => m⁻¹ * φ x) y * ψ.toFun y
    by_cases hy : y ∈ V
    · simp only [g, indicator_of_mem hy, c]
      field_simp
    · simp only [g, indicator_of_notMem hy, zero_mul, mul_zero]
  refine ⟨F, ⟨Ψ, hweak⟩, fun Φ hΦ => ?_, fun i y hy => ?_, fun i y hy y' hy' => ?_,
    fun {Q} hQ i => ?_⟩
  · have heq := h10_grad_ae_eq_of_forall_integral_eq (isOpen_euclideanBall _ _) Φ Ψ
      fun ψ => mul_left_cancel₀ hσ.ne' ((hΦ ψ).trans (hweak ψ).symm)
    filter_upwards [heq] with y hy
    rw [hy, hgrad]
  · refine ((hG z hR hgmem i).1 y hy).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hS.le]
    refine (mul_le_mul_of_nonneg_left hgn (mul_nonneg hCG (mul_nonneg hr6 hsq))).trans ?_
    calc CG * (r6 * S ^ (1 / 2 : ℝ)) * (σ⁻¹ * (K * S ^ (1 / 2 - (d : ℝ))))
        = CG * K * r6 * σ⁻¹ * (S ^ (1 / 2 : ℝ) * S ^ (1 / 2 - (d : ℝ))) := by ring
      _ = CG * K * r6 * σ⁻¹ * S ^ (1 - (d : ℝ)) := by rw [hpow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCG hK)) hσi) he₁
  · have hh : 0 ≤ vecEuclideanNorm (y' - y) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _
    refine ((hG z hR hgmem i).2 y hy y' hy').trans ?_
    refine (mul_le_mul_of_nonneg_left hgn (mul_nonneg hCG hh)).trans ?_
    calc CG * vecEuclideanNorm (y' - y) ^ (1 / 2 : ℝ) *
          (σ⁻¹ * (K * S ^ (1 / 2 - (d : ℝ))))
        = CG * K * 1 * σ⁻¹ * S ^ (1 / 2 - (d : ℝ)) *
            vecEuclideanNorm (y' - y) ^ (1 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg hCG hK)) hσi) he₂) hh
  · have : IsFiniteMeasure (volume.restrict A) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (volume_euclideanBall_ne_top z (by positivity)).lt_top⟩
    have hgi : IntegrableOn g A :=
      hgmem.integrable (ENNReal.one_le_ofReal.mpr (by
        dsimp only [q]
        linarith))
    have hI := integrable_ballGreenDeriv_mul hd hR hθ0 hθ1 i hgi
    have hIQ : Integrable (fun w : Vec d × Vec d =>
        ballGreenDeriv z (6 * S) i w.1 w.2 * g w.2)
        ((volume.restrict Q).prod (volume.restrict A)) :=
      hI.mono_measure (Measure.prod_mono (Measure.restrict_mono_set volume hQ) le_rfl)
    have hswap : (∫ y in Q, F y i) =
        ∫ x in A, g x * ∫ y in Q, ballGreenDeriv z (6 * S) i y x := by
      change (∫ y in Q, ∫ x in A, ballGreenDeriv z (6 * S) i y x * g x) = _
      rw [integral_integral_swap hIQ]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (∫ y in Q, ballGreenDeriv z (6 * S) i y x * g x) = _
      rw [integral_mul_const, mul_comm]
    have hres : (∫ x in A, g x * ∫ y in Q, ballGreenDeriv z (6 * S) i y x) =
        c * ∫ x in V, φ x * ∫ y in Q, ballGreenDeriv z (6 * S) i y x := by
      have hfun : (fun x => g x * ∫ y in Q, ballGreenDeriv z (6 * S) i y x) =
          V.indicator fun x => c * (φ x * ∫ y in Q, ballGreenDeriv z (6 * S) i y x) := by
        funext x
        by_cases hx : x ∈ V
        · simp only [g, indicator_of_mem hx, mul_assoc]
        · simp only [g, indicator_of_notMem hx, zero_mul]
      rw [hfun, setIntegral_indicator hV, inter_eq_right.mpr hVA, integral_const_mul]
    change (volume Q).toReal⁻¹ * (∫ y in Q, F y i) =
      σ⁻¹ * (m⁻¹ * ∫ x in V, φ x * ((volume Q).toReal⁻¹ *
        ∫ y in Q, ballGreenDeriv z (6 * S) i y x))
    have hpull : (∫ x in V, φ x * ((volume Q).toReal⁻¹ *
          ∫ y in Q, ballGreenDeriv z (6 * S) i y x)) =
        (volume Q).toReal⁻¹ * ∫ x in V, φ x * ∫ y in Q, ballGreenDeriv z (6 * S) i y x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hswap, hres, hpull]
    dsimp only [c]
    ring

end IsotropicDrift.Foundations.NewtonForms
