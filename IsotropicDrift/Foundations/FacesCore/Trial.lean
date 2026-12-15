/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.FacesCore.Skew
public import IsotropicDrift.Foundations.Flattening.Sobolev
import IsotropicDrift.Foundations.Flattening.Scalar
import IsotropicDrift.Foundations.SobolevAdapt.Truncation
import PDEFoundation.Sobolev.H1.Smooth
import PDEFoundation.Measure.BallVolume

/-!
# The trial potential and current on a cube

The componentwise flattening of the identity and the fields
`wᵃ = p · Ψ`, `Yᵃ = div L_q(Ψ)` in Section 8.
-/

public section

open Filter MeasureTheory Set PDE PDE.Ch4Infra
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.FacesCore

open Construction Flattening

variable {d : ℕ} {U : Set (Vec d)}

private theorem coord_smooth (i : Fin d) : ContDiff ℝ 1 (fun x : Vec d => x i) :=
  (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).contDiff

/-- The coordinate function as a Sobolev representative. -/
noncomputable def faceCoordinate (hU : IsOpenBoundedConvexDomain U) (i : Fin d) : H1Function U :=
  H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU (coord_smooth i)

@[simp] theorem faceCoordinate_apply (hU : IsOpenBoundedConvexDomain U) (i : Fin d) (x : Vec d) :
    faceCoordinate hU i x = x i := by
  simp only [faceCoordinate, H1Function.ofContDiffOnIsOpenBoundedConvexDomain_toFun]

@[simp] theorem faceCoordinate_grad (hU : IsOpenBoundedConvexDomain U) (i : Fin d) (x : Vec d) :
    (faceCoordinate hU i).grad x = basisVec i := by
  ext j
  rw [faceCoordinate, H1Function.ofContDiffOnIsOpenBoundedConvexDomain_grad,
    classicalGradient_apply, (hasFDerivAt_apply i x).fderiv, ContinuousLinearMap.proj_apply]
  by_cases h : i = j
  · subst j; rfl
  · simp only [basisVec, Pi.single_apply, ite_eq_right h, ite_eq_right (Ne.symm h)]

private theorem fieldMaximal_coordinate_le (hU : IsOpenBoundedConvexDomain U) (i : Fin d) (x : Vec d) :
    SamplingFamily.fieldMaximal U (faceCoordinate hU i).grad x ≤ 1 := by
  unfold SamplingFamily.fieldMaximal PDE.Trudinger.centeredBallMaximal
  apply iSup₂_le
  intro ρ hρ
  have hV₀ := (volume_euclideanBall_pos x hρ).ne'
  have hV := volume_euclideanBall_ne_top x hρ.le
  calc
    _ ≤ (volume (euclideanBall x ρ))⁻¹ * ∫⁻ _ in euclideanBall x ρ, (1 : ℝ≥0∞) := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ U
      · simp only [indicator_of_mem hy, faceCoordinate_grad, vecEuclideanNorm_basisVec,
          abs_one, ENNReal.ofReal_one, le_rfl]
      · simp only [indicator_of_notMem hy, abs_zero, ENNReal.ofReal_zero, zero_le]
    _ = 1 := by rw [lintegral_const, Measure.restrict_apply_univ, one_mul, ENNReal.inv_mul_cancel hV₀ hV]

private theorem sum_h1 (s : Finset (Fin d)) (w : Fin d → H1Function U) (x : Vec d) :
    (∑ i ∈ s, w i).toFun x = ∑ i ∈ s, w i x := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, H1Function.add_toFun, ih]

private theorem sum_h1_grad (s : Finset (Fin d)) (w : Fin d → H1Function U) (x : Vec d) :
    (∑ i ∈ s, w i).grad x = ∑ i ∈ s, (w i).grad x := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp only [Finset.sum_insert hi, H1Function.add_grad, ih]

private theorem sum_smul_basis (p : Vec d) : (∑ i, p i • basisVec i) = p := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, mul_one]
  · intro i _ hi
    rw [ite_eq_right (Ne.symm hi), mul_zero]
  · exact fun hj => (hj (Finset.mem_univ _)).elim

private theorem norm_sum_smul_le (p : Vec d) (D : Fin d → Vec d) {M : ℝ} (hM : 0 ≤ M)
    (hD : ∀ i, vecEuclideanNorm (D i) ≤ M) :
    vecEuclideanNorm (∑ i, p i • D i) ≤ (d : ℝ) * M * vecEuclideanNorm p := by
  have hsum (s : Finset (Fin d)) : vecEuclideanNorm (∑ i ∈ s, p i • D i) ≤
      ∑ _i ∈ s, M * vecEuclideanNorm p := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0), le_rfl]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      apply (vecEuclideanNorm_add_le _ _).trans (add_le_add ?_ ih)
      rw [vecEuclideanNorm_smul, mul_comm]
      exact mul_le_mul (hD i) (abs_apply_le_vecEuclideanNorm _ _) (abs_nonneg _) hM
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    using hsum Finset.univ

private theorem norm_le_pair_left (p q : Vec d) :
    vecEuclideanNorm p ≤ Real.sqrt (vecNormSq p + vecNormSq q) :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (vecNormSq_nonneg q))

private theorem norm_le_pair_right (p q : Vec d) :
    vecEuclideanNorm q ≤ Real.sqrt (vecNormSq p + vecNormSq q) :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (vecNormSq_nonneg p))

/-- The trial in Section 8, on the sampling family
constructed there. The correction potential has zero trace, and the current correction
is the divergence of the explicit compactly supported skew field. -/
theorem face_trial_on_sampling (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] {U : Set (Vec d)}
      (hU : IsOpenBoundedConvexDomain U) (A : SamplingFamily d ι U 16) (p q : Vec d),
      let Ψ := fun i => A.flatH1 hU.1 (faceCoordinate hU i)
      let Y := fun x => faceCurrent q fun i => (Ψ i).grad x
      let S := ⋃ i, tsupport (A.cutoff i)
      ∃ (w : H1Function U) (φ : H10Function U),
        (∀ x, w x = vecDot p (fun i => A.flat (fun y => y i) x)) ∧
        (∀ x, w x = vecDot p x + φ.toH1Function x) ∧
        (∀ x, w.grad x = p + φ.toH1Function.grad x) ∧
        IsSolenoidalZero U (fun x => Y x - q) ∧
        SobolevAdapt.HasColumnDivergenceOn U (fun x => faceSkew q fun i => Ψ i x) Y ∧
        SobolevAdapt.HasColumnDivergenceOn U
          (fun x => faceSkew q fun i => Ψ i x - x i) (fun x => Y x - q) ∧
        HasCompactSupport (fun x => faceSkew q fun i => Ψ i x - x i) ∧
        tsupport (fun x => faceSkew q fun i => Ψ i x - x i) ⊆ S ∧
        (∀ᵐ x ∂volumeOn U, x ∉ S → w.grad x = p ∧ Y x = q) ∧
        (∀ᵐ x ∂volumeOn U, x ∈ A.coreUnion → w.grad x = 0 ∧ Y x = 0) ∧
        ∀ᵐ x ∂volumeOn U, vecEuclideanNorm (w.grad x) + vecEuclideanNorm (Y x) ≤
          C * Real.sqrt (vecNormSq p + vecNormSq q) := by
  obtain ⟨M, hM, hFlat⟩ := flattening_i d hd 16
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨((d : ℝ) + 2 * (d : ℝ) ^ 2) * M, by positivity, ?_⟩
  intro ι _ U hU A p q
  dsimp only
  let Ψ (i : Fin d) := A.flatH1 hU.1 (faceCoordinate hU i)
  let W (i : Fin d) := Ψ i - faceCoordinate hU i
  let Y (x : Vec d) := faceCurrent q fun i => (Ψ i).grad x
  let S := ⋃ i, tsupport (A.cutoff i)
  let w : H1Function U := ∑ i, p i • Ψ i
  let w₀ : H1Function U := ∑ i, p i • W i
  have hS : IsCompact S := isCompact_iUnion fun i => A.compact_support i
  have hSU : S ⊆ U := iUnion_subset fun i => (A.support_subset i).trans (A.ball_subset i)
  have hW (i : Fin d) (x : Vec d) (hx : x ∉ S) : W i x = 0 := by
    rw [show W i x = Ψ i x - faceCoordinate hU i x from rfl, SamplingFamily.flatH1_apply]
    exact (hFlat hU.1 A (faceCoordinate hU i)).2.1 x hx
  have hw₀ (x : Vec d) (_ : x ∈ U) (hx : x ∉ S) : w₀ x = 0 := by
    change (∑ i, p i • W i).toFun x = 0
    rw [sum_h1]
    simp only [H1Function.smul_toFun, hW _ _ hx, mul_zero, Finset.sum_const_zero]
  let φ := toH10OfCompact hU.1 w₀ hSU hS hw₀
  have hwgrad (x : Vec d) : w.grad x = ∑ i, p i • (Ψ i).grad x := by
    simp only [w, sum_h1_grad, H1Function.smul_grad]
  have hD (x : Vec d) : (fun i => (W i).grad x) = (fun i => (Ψ i).grad x) - basisVec := by
    funext i
    simp only [W, H1Function.sub_grad, Pi.sub_apply, faceCoordinate_grad]
  have hY (x : Vec d) : faceCurrent q (fun i => (W i).grad x) = Y x - q := by
    rw [hD, faceCurrent_sub, faceCurrent_basis (by omega)]
  have hskew_eq : (fun x => faceSkew q fun i => W i x) = (fun x => faceSkew q fun i => Ψ i x - x i) := by
    funext x
    rfl
  have hskew : tsupport (fun x => faceSkew q fun i => Ψ i x - x i) ⊆ S := by
    rw [← hskew_eq]
    apply closure_minimal _ hS.isClosed
    intro x hx
    by_contra h
    apply hx
    ext i j
    simp only [faceSkew, hW _ _ h, zero_mul, mul_zero, sub_zero, zero_div]
    rfl
  refine ⟨w, φ, ?_, ?_, ?_, ?_, hasColumnDivergenceOn_faceCurrent q Ψ, ?_,
    hS.of_isClosed_subset isClosed_closure hskew, hskew, ?_, ?_, ?_⟩
  · intro x
    change (∑ i, p i • Ψ i).toFun x = _
    rw [sum_h1, vecDot]
    simp only [H1Function.smul_toFun, Ψ, SamplingFamily.flatH1_apply]
    rfl
  · intro x
    change (∑ i, p i • Ψ i).toFun x = vecDot p x + (∑ i, p i • W i).toFun x
    rw [sum_h1, sum_h1, vecDot]
    simp only [H1Function.smul_toFun, W, H1Function.sub_toFun, faceCoordinate_apply,
      mul_sub, Finset.sum_sub_distrib]
    ring
  · intro x
    change w.grad x = p + w₀.grad x
    have hWi (i : Fin d) : (W i).grad x = (Ψ i).grad x - basisVec i := congrFun (hD x) i
    simp only [hwgrad, w₀, sum_h1_grad, H1Function.smul_grad, hWi, smul_sub,
      Finset.sum_sub_distrib, sum_smul_basis]
    abel
  · change IsSolenoidalZero U (fun x => Y x - q)
    rw [← funext hY]
    exact isSolenoidalZero_faceCurrent hU.1 hS hSU q W (fun i x _ hx => hW i x hx)
  · change SobolevAdapt.HasColumnDivergenceOn U (fun x => faceSkew q fun i => Ψ i x - x i)
      (fun x => Y x - q)
    rw [← hskew_eq, ← funext hY]
    exact hasColumnDivergenceOn_faceCurrent q W
  · filter_upwards [ae_all_iff.mpr (fun i => SobolevAdapt.grad_ae_zero_on_level_set hU.1 (W i) 0)] with
      x hx hSx
    have hb (i : Fin d) : (Ψ i).grad x = basisVec i := by
      apply sub_eq_zero.mp
      exact (congrFun (hD x) i).symm.trans (hx i (hW i x hSx))
    change w.grad x = p ∧ Y x = q
    constructor
    · simp only [hwgrad, hb, sum_smul_basis]
    · change faceCurrent q (fun i => (Ψ i).grad x) = q
      rw [show (fun i => (Ψ i).grad x) = basisVec from funext hb]
      exact faceCurrent_basis (by omega) q
  · have hzero (i : Fin d) : ∀ᵐ x ∂volumeOn U, x ∈ A.coreUnion → (Ψ i).grad x = 0 := by
      filter_upwards [A.gradientOperator_eq_flatH1_grad (by omega) hU.1 (faceCoordinate hU i),
        ae_mono Measure.restrict_le_self (A.ae_gradientOperator_eq_zero_on_cores (faceCoordinate hU i).grad)] with
        x hx hy hcore
      exact hx.symm.trans (hy hcore)
    filter_upwards [ae_all_iff.mpr hzero] with x hx hcore
    change w.grad x = 0 ∧ Y x = 0
    constructor
    · simp only [hwgrad, fun i => hx i hcore, smul_zero, Finset.sum_const_zero]
    · ext j
      change (∑ i, ((Ψ i).grad x i * q j - q i * (Ψ j).grad x i) / ((d : ℝ) - 1)) = 0
      simp only [fun i => hx i hcore, Pi.zero_apply, zero_mul, mul_zero, sub_zero, zero_div,
        Finset.sum_const_zero]
  · have hcoord (i : Fin d) : ∀ᵐ x ∂volumeOn U, vecEuclideanNorm ((Ψ i).grad x) ≤ M := by
      filter_upwards [(hFlat hU.1 A (faceCoordinate hU i)).2.2.2] with x hx
      apply (ENNReal.ofReal_le_ofReal_iff hM.le).mp
      exact hx.trans ((mul_le_mul_right (fieldMaximal_coordinate_le hU i x) _).trans_eq (mul_one _))
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    change vecEuclideanNorm (w.grad x) + vecEuclideanNorm (Y x) ≤ _
    rw [hwgrad]
    calc
      _ ≤ (d : ℝ) * M * vecEuclideanNorm p + 2 * (d : ℝ) ^ 2 * M * vecEuclideanNorm q :=
        add_le_add (norm_sum_smul_le p _ hM.le hx) (vecEuclideanNorm_faceCurrent_le (by omega) q _ hM.le hx)
      _ ≤ (d : ℝ) * M * Real.sqrt (vecNormSq p + vecNormSq q) +
          2 * (d : ℝ) ^ 2 * M * Real.sqrt (vecNormSq p + vecNormSq q) :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_le_pair_left p q) (by positivity))
          (mul_le_mul_of_nonneg_left (norm_le_pair_right p q) (by positivity))
      _ = _ := by ring

end IsotropicDrift.Foundations.FacesCore
