/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.GreenGradient
public import IsotropicDrift.Foundations.NewtonGreen.GreenPotential
public import PDEFoundation.PDE.WeakDivergenceForm
import IsotropicDrift.Foundations.NewtonGreen.GreenSolve
import IsotropicDrift.Foundations.NewtonForms.BallRepresentation
import IsotropicDrift.Foundations.NewtonForms.GreenImageSecond
import IsotropicDrift.Foundations.NewtonForms.NewtonHessian

/-! # `W^{2,p}` and `C^{1,1/2}` for the Dirichlet problem on a ball

Section 11, the duality step: `(φ 1_{V₂}/|V₂|, 0)` is a test pair "by the Green
bounds, the `W^{2,2d}` estimate and Morrey's inequality". Here the source is
supported in a strictly interior ball `B_{θR}(c)` of the solve ball `B_R(c)`,
which is the situation of that step. For `w ∈ H¹₀(B_R)` with `-Δ w = f`:

* `p ≥ 2`: `w` has second weak derivatives on all of `B_R` with
  `‖∇∂ᵢw‖_{L^p(B_R)} ≤ C(d,θ) p ‖f‖_p`;
* `p = 2d`: `∇w` has a representative on the closed ball with
  `|∇w| ≤ C R^{1/2} ‖f‖_{2d}` and Hölder seminorm of order `1/2` at most
  `C ‖f‖_{2d}`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

/-- The `W^{2,p}` estimate on a ball for an interior source: for `p ≥ 2` and
`w ∈ H¹₀(B_R)` with `-Δ w = f`, `f` supported in `B_{θR}`, every component of
`∇w` has a weak gradient on `B_R` with norm at most `C(d,θ) p ‖f‖_p`. -/
theorem exists_ball_dirichlet_secondDeriv_bound (d : ℕ) (hd : 3 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R p : ℝ}, 0 < R → 2 ≤ p → ∀ {f : Vec d → ℝ},
      MemLp f (ENNReal.ofReal p) (volume.restrict (euclideanBall c (θ * R))) →
      ∀ w : H10Function (euclideanBall c R),
      IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
        w.toH1Function ((euclideanBall c (θ * R)).indicator f) 0 →
      ∃ H : Vec d → Mat d,
        (∀ i j, HasWeakPartialDerivOn (euclideanBall c R) j
          (fun x => w.toH1Function.grad x i) (fun x => H x i j)) ∧
        (∀ i j, MemLp (fun x => H x i j) (ENNReal.ofReal p)
          (volumeOn (euclideanBall c R))) ∧
        ∀ i, eLpNorm (fun x => vecEuclideanNorm (H x i)) (ENNReal.ofReal p)
            (volumeOn (euclideanBall c R)) ≤
          ENNReal.ofReal (C * p) *
            eLpNorm f (ENNReal.ofReal p) (volume.restrict (euclideanBall c (θ * R))) := by
  obtain ⟨CN, hCN, hN⟩ := exists_newtonPotentialDeriv_weakGradient_bound d hd
  obtain ⟨C1, hC1, h1⟩ := abs_ballGreenImageDeriv_le d hθ.le hθ'
  obtain ⟨C2, hC2, h2⟩ := abs_imageSecond_le d hθ.le hθ'
  let K : ℝ := (d : ℝ) * C2 * 2 ^ d
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hC2) (by positivity)
  refine ⟨CN + K, add_nonneg (zero_le_one.trans hCN) hK,
    fun c {R p} hR hp {f} hf w hw => ?_⟩
  have : NeZero d := ⟨by omega⟩
  let B := euclideanBall c R
  let A := euclideanBall c (θ * R)
  let q := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr (by linarith)
  have hq2 : 2 ≤ q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm]
    exact ENNReal.ofReal_le_ofReal hp
  have hA : MeasurableSet A := measurableSet_euclideanBall _ _
  have hB : IsOpen B := isOpen_euclideanBall _ _
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have hAB : A ⊆ B := fun x hx => euclideanClosedBall_source_subset hR hθ hθ' (by
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg hθ.le hR.le)]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hθ hR)).mp hx).le)
  have hfinA : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (volume_euclideanBall_ne_top c (mul_nonneg hθ.le hR.le)).lt_top⟩
  have hfinB : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (volume_euclideanBall_ne_top c hR.le).lt_top⟩
  have hf2 : MemLp f 2 (volume.restrict A) := hf.mono_exponent hq2
  have hfi : Integrable f (volume.restrict A) := hf.integrable hq1
  have hmemA : ∀ y ∈ A, y ∈ euclideanClosedBall c (θ * R) ∧ y ∈ B := by
    intro y hy
    refine ⟨?_, hAB hy⟩
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (mul_nonneg hθ.le hR.le)]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hθ hR)).mp hy).le
  have hmemB : ∀ x ∈ B, x ∈ euclideanClosedBall c R := by
    intro x hx
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le]
    exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx).le
  let F : Vec d → ℝ := A.indicator f
  have hF : MemLp F q volume := (memLp_indicator_iff_restrict hA).mpr hf
  have hFc : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_euclideanClosedBall c (mul_nonneg hθ.le hR.le)) fun y hy => ?_
    exact (hmemA y (mem_of_indicator_ne_zero hy)).1
  let M : Fin d → Vec d → ℝ := fun i x => ∫ y in A, ballGreenImageDeriv c R i x y * f y
  let D : Fin d → Fin d → Vec d → ℝ := fun i j x =>
    ∫ y in A, imageSecond c R i j (x, y) * f y
  let e₁ : ℝ := C1 * R ^ (1 - (d : ℝ))
  let e₂ : ℝ := C2 * R ^ (-(d : ℝ))
  have he₂ : 0 ≤ e₂ := mul_nonneg hC2 (Real.rpow_nonneg hR.le _)
  have hMm (i : Fin d) : Measurable (fun z : Vec d × Vec d =>
      ballGreenImageDeriv c R i z.1 z.2) :=
    measurable_fderiv_apply_const ℝ
      (fun z : Vec d × Vec d => ballGreenImage c R z.1 z.2) (basisVec i, 0)
  have hDm (i j : Fin d) : Measurable (imageSecond c R i j) :=
    measurable_fderiv_apply_const ℝ
      (fun w : Vec d × Vec d => ballGreenImageDeriv c R i w.1 w.2) (basisVec j, 0)
  have hae : ∀ᵐ z ∂(volume.restrict B).prod (volume.restrict A), z.1 ∈ B ∧ z.2 ∈ A := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hBm.prod hA)] with z hz
    exact hz
  -- joint integrability of a bounded kernel against the source and a test function
  have hprod {k : Vec d × Vec d → ℝ} (hk : Measurable k) {e : ℝ}
      (hke : ∀ x ∈ B, ∀ y ∈ A, |k (x, y)| ≤ e) {χ : Vec d → ℝ} (hχ : Continuous χ)
      (hχc : HasCompactSupport χ) :
      Integrable (fun z : Vec d × Vec d => k z * f z.2 * χ z.1)
        ((volume.restrict B).prod (volume.restrict A)) := by
    have hχi : Integrable χ (volume.restrict B) :=
      (hχ.integrable_of_hasCompactSupport hχc).restrict
    have h := hχi.mul_prod hfi
    have h' := h.bdd_mul (c := e) hk.aestronglyMeasurable (hae.mono fun z hz => by
      rw [Real.norm_eq_abs]
      exact hke z.1 hz.1 z.2 hz.2)
    refine h'.congr (Eventually.of_forall fun z => ?_)
    ring
  have hk1 (i : Fin d) : ∀ x ∈ B, ∀ y ∈ A, |ballGreenImageDeriv c R i x y| ≤ e₁ :=
    fun x hx y hy => h1 c x y hR (hmemB x hx) (hmemA y hy).1 i
  have hk2 (i j : Fin d) : ∀ x ∈ B, ∀ y ∈ A, |imageSecond c R i j (x, y)| ≤ e₂ :=
    fun x hx y hy => h2 c x y hR (hmemB x hx) (hmemA y hy).2 (hmemA y hy).1 i j
  have hMint (i : Fin d) (x : Vec d) (hx : x ∈ B) :
      Integrable (fun y => ballGreenImageDeriv c R i x y * f y) (volume.restrict A) := by
    refine hfi.bdd_mul (c := e₁) (measurable_ballGreenImageDeriv c x R i).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem hA] with y hy
    rw [Real.norm_eq_abs]
    exact hk1 i x hx y hy
  have hDbound (i j : Fin d) (x : Vec d) (hx : x ∈ B) :
      |D i j x| ≤ e₂ * ∫ y in A, |f y| := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hfi.abs.const_mul e₂) ?_
    filter_upwards [ae_restrict_mem hA] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hk2 i j x hx y hy) (abs_nonneg _)
  have hDmeas (i j : Fin d) : AEStronglyMeasurable (D i j) (volume.restrict B) := by
    have h : AEStronglyMeasurable (fun z : Vec d × Vec d => imageSecond c R i j z * f z.2)
        ((volume.restrict B).prod (volume.restrict A)) :=
      (hDm i j).aestronglyMeasurable.mul hfi.aestronglyMeasurable.comp_snd
    exact h.integral_prod_right'
  -- the representation of the gradient
  have hrep := ball_dirichlet_grad_ae_eq_greenGradient hd hR hθ hθ' hf2 w hw
  have hsplit (i : Fin d) : (fun x => w.toH1Function.grad x i) =ᵐ[volume.restrict B]
      fun x => newtonPotentialDeriv i F x - M i x := by
    filter_upwards [hrep,
      (integrable_ballGreenDeriv_mul hd hR hθ hθ' i hfi).prod_right_ae,
      ae_restrict_mem hBm] with x h₁ h₂ hx
    rw [h₁]
    change (∫ y in A, ballGreenDeriv c R i x y * f y) = -(∫ y, newtonKernel (x - y) i * F y) -
      M i x
    have hind : (∫ y, newtonKernel (x - y) i * F y) =
        ∫ y in A, newtonKernel (x - y) i * f y := by
      rw [← integral_indicator hA]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact (indicator_mul_right A (fun y => newtonKernel (x - y) i) f).symm
    have hNi : Integrable (fun y => newtonKernel (x - y) i * f y) (volume.restrict A) := by
      have h : Integrable (fun y => -(ballGreenDeriv c R i x y * f y) -
          ballGreenImageDeriv c R i x y * f y) (volume.restrict A) :=
        h₂.neg.sub (hMint i x hx)
      refine h.congr (Eventually.of_forall fun y => ?_)
      change -((-newtonKernel (x - y) i - ballGreenImageDeriv c R i x y) * f y) -
        ballGreenImageDeriv c R i x y * f y = newtonKernel (x - y) i * f y
      ring
    rw [hind, ← integral_neg]
    have hNn : Integrable (fun y => -(newtonKernel (x - y) i * f y)) (volume.restrict A) :=
      hNi.neg
    change _ = _ - ∫ y in A, ballGreenImageDeriv c R i x y * f y
    rw [← integral_sub hNn (hMint i x hx)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (-newtonKernel (x - y) i - ballGreenImageDeriv c R i x y) * f y = _
    ring
  have hNw (i : Fin d) := hN hp i hF hFc
  choose hNloc G hGw hGm hGn using hNw
  refine ⟨fun x i j => G i x j - D i j x, ?_⟩
  have hGB (i j : Fin d) : MemLp (fun x => G i x j) q (volume.restrict B) := by
    have h : MemLp (fun x => G i x j) q volume := by
      simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using hGm i j
    exact h.restrict B
  have hDLp (i j : Fin d) : MemLp (D i j) q (volume.restrict B) := by
    refine MemLp.of_bound (hDmeas i j) (e₂ * ∫ y in A, |f y|) ?_
    filter_upwards [ae_restrict_mem hBm] with x hx
    rw [Real.norm_eq_abs]
    exact hDbound i j x hx
  refine ⟨fun i j => ?_, fun i j => (hGB i j).sub (hDLp i j), fun i => ?_⟩
  · intro ψ hψ hψc hψs
    have hDψ : Continuous (fun x => fderiv ℝ ψ x (basisVec j)) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDψc : HasCompactSupport (fun x => fderiv ℝ ψ x (basisVec j)) :=
      hψc.fderiv_apply ℝ _
    have hI1 := hprod (hMm i) (hk1 i) hDψ hDψc
    have hI2 := hprod (hDm i j) (hk2 i j) hψ.continuous hψc
    have hM1 : Integrable (fun x => M i x * fderiv ℝ ψ x (basisVec j))
        (volume.restrict B) := by
      refine hI1.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
      exact integral_mul_const (fderiv ℝ ψ x (basisVec j))
        fun y => ballGreenImageDeriv c R i x y * f y
    have hD1 : Integrable (fun x => D i j x * ψ x) (volume.restrict B) := by
      refine hI2.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
      exact integral_mul_const (ψ x) fun y => imageSecond c R i j (x, y) * f y
    have himage : (∫ x in B, M i x * fderiv ℝ ψ x (basisVec j)) =
        -∫ x in B, D i j x * ψ x := by
      have hl : (∫ x in B, M i x * fderiv ℝ ψ x (basisVec j)) =
          ∫ y in A, ∫ x in B, ballGreenImageDeriv c R i x y * f y *
            fderiv ℝ ψ x (basisVec j) := by
        rw [← integral_integral_swap hI1]
        exact integral_congr_ae (Eventually.of_forall fun x =>
          (integral_mul_const (fderiv ℝ ψ x (basisVec j))
            fun y => ballGreenImageDeriv c R i x y * f y).symm)
      have hr : (∫ x in B, D i j x * ψ x) =
          ∫ y in A, ∫ x in B, imageSecond c R i j (x, y) * f y * ψ x := by
        rw [← integral_integral_swap hI2]
        exact integral_congr_ae (Eventually.of_forall fun x =>
          (integral_mul_const (ψ x) fun y => imageSecond c R i j (x, y) * f y).symm)
      rw [hl, hr, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hA] with y hy
      have h := integral_imageDeriv_mul_coordDeriv hR (hAB hy) i j hψ hψc hψs
      have hs1 : (∫ x in B, ballGreenImageDeriv c R i x y * fderiv ℝ ψ x (basisVec j)) =
          ∫ x, ballGreenImageDeriv c R i x y * fderiv ℝ ψ x (basisVec j) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        rw [fderiv_of_notMem_tsupport ℝ fun h => hx (hψs h)]
        simp
      have hs2 : (∫ x in B, imageSecond c R i j (x, y) * ψ x) =
          ∫ x, imageSecond c R i j (x, y) * ψ x := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψs h), mul_zero]
      have hfy (u v : Vec d → ℝ) : (∫ x in B, u x * f y * v x) =
          f y * ∫ x in B, u x * v x := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      change (∫ x in B, ballGreenImageDeriv c R i x y * f y * fderiv ℝ ψ x (basisVec j)) =
        -∫ x in B, imageSecond c R i j (x, y) * f y * ψ x
      rw [hfy (fun x => ballGreenImageDeriv c R i x y) (fun x => fderiv ℝ ψ x (basisVec j)),
        hfy (fun x => imageSecond c R i j (x, y)) ψ, hs1, hs2, h, mul_neg]
    have hNψ : Integrable (fun x => newtonPotentialDeriv i F x * fderiv ℝ ψ x (basisVec j))
        (volume.restrict B) :=
      ((hNloc i).integrable_smul_right_of_hasCompactSupport hDψ hDψc).restrict
    have hGψ : Integrable (fun x => G i x j * ψ x) (volume.restrict B) := by
      have h : MemLp (fun x => G i x j) q volume := by
        simpa only [MemLpOn, volumeOn, Measure.restrict_univ] using hGm i j
      exact ((h.locallyIntegrable hq1).integrable_smul_right_of_hasCompactSupport
        hψ.continuous hψc).restrict
    have hnewton : (∫ x in B, newtonPotentialDeriv i F x * fderiv ℝ ψ x (basisVec j)) =
        -∫ x in B, G i x j * ψ x :=
      (hGw i).restrict hB (subset_univ B) j ψ hψ hψc hψs
    have hl : (∫ x in B, w.toH1Function.grad x i * fderiv ℝ ψ x (basisVec j)) =
        (∫ x in B, newtonPotentialDeriv i F x * fderiv ℝ ψ x (basisVec j)) -
          ∫ x in B, M i x * fderiv ℝ ψ x (basisVec j) := by
      rw [← integral_sub hNψ hM1]
      refine integral_congr_ae ?_
      filter_upwards [hsplit i] with x hx
      rw [hx, sub_mul]
    have hr : (∫ x in B, (G i x j - D i j x) * ψ x) =
        (∫ x in B, G i x j * ψ x) - ∫ x in B, D i j x * ψ x := by
      rw [← integral_sub hGψ hD1]
      exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
    rw [hl, hr, hnewton, himage]
    ring
  · let m : ℝ := e₂ * ∫ y in A, |f y|
    have hm : 0 ≤ m := mul_nonneg he₂ (integral_nonneg fun y => abs_nonneg _)
    have hGvec : AEStronglyMeasurable (fun x => vecEuclideanNorm (G i x))
        (volume.restrict B) :=
      (measurable_vecEuclideanNorm.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j =>
        (hGB i j).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hHvec : AEStronglyMeasurable (fun x => vecEuclideanNorm (fun j => G i x j - D i j x))
        (volume.restrict B) :=
      (measurable_vecEuclideanNorm.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j =>
        ((hGB i j).sub (hDLp i j)).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hle : eLpNorm (fun x => vecEuclideanNorm (fun j => G i x j - D i j x)) q
          (volume.restrict B) ≤
        eLpNorm ((fun x => vecEuclideanNorm (G i x)) + fun _ => (d : ℝ) * m) q
          (volume.restrict B) := by
      refine eLpNorm_mono_ae_real hHvec ?_
      filter_upwards [ae_restrict_mem hBm] with x hx
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Pi.add_apply,
        show (fun j => G i x j - D i j x) = G i x + -(fun j => D i j x) from
          funext fun j => sub_eq_add_neg _ _]
      refine (vecEuclideanNorm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [vecEuclideanNorm_neg]
      refine (vecEuclideanNorm_le_sum_abs _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hDbound i j x hx).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hG1 : eLpNorm (fun x => vecEuclideanNorm (G i x)) q (volume.restrict B) ≤
        ENNReal.ofReal (CN * p) * eLpNorm f q (volume.restrict A) := by
      refine (eLpNorm_restrict_le _ _ _ _).trans ((hGn i).trans_eq ?_)
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hA]
    have hconst : eLpNorm (fun _ : Vec d => (d : ℝ) * m) q (volume.restrict B) ≤
        ENNReal.ofReal K * eLpNorm f q (volume.restrict A) := by
      have h := eLpNorm_le_of_ae_bound (μ := volume.restrict B) (p := q)
        (f := fun _ : Vec d => (d : ℝ) * m) (C := (d : ℝ) * m) aestronglyMeasurable_const
        (Eventually.of_forall fun _ =>
          (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg d) hm)).le)
      rw [Measure.restrict_apply_univ] at h
      have hqt : q.toReal = p := ENNReal.toReal_ofReal hp0.le
      rw [hqt] at h
      let N := eLpNorm f q (volume.restrict A)
      have hL1 : ENNReal.ofReal (∫ y in A, |f y|) ≤ volume B ^ (1 - p⁻¹) * N := by
        have h1' := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict A) hq1
          hfi.aestronglyMeasurable
        rw [eLpNorm_one_eq_lintegral_enorm hfi.aestronglyMeasurable] at h1'
        simp_rw [Real.enorm_eq_ofReal_abs] at h1'
        rw [← ofReal_integral_eq_lintegral_ofReal hfi.abs
          (Eventually.of_forall fun _ => abs_nonneg _), Measure.restrict_apply_univ, hqt,
          ENNReal.toReal_one, div_one, one_div] at h1'
        refine h1'.trans ?_
        rw [mul_comm]
        refine mul_le_mul_left (ENNReal.rpow_le_rpow (measure_mono hAB) ?_) _
        rw [sub_nonneg]
        exact inv_le_one_of_one_le₀ (by linarith)
      have hvolB : volume B ≤ ENNReal.ofReal (2 ^ d * R ^ d) := by
        refine (measure_mono (euclideanBall_subset_supBall hR)).trans ?_
        rw [Real.volume_pi_ball c hR, Fintype.card_fin, mul_pow]
      have hcoef : ENNReal.ofReal ((d : ℝ) * e₂) * volume B ≤ ENNReal.ofReal K := by
        refine (mul_le_mul_right hvolB _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg d) he₂)]
        congr 1
        have hcancel : R ^ (-(d : ℝ)) * R ^ d = 1 := by
          rw [Real.rpow_neg hR.le, Real.rpow_natCast,
            inv_mul_cancel₀ (pow_ne_zero d hR.ne')]
        calc (d : ℝ) * e₂ * (2 ^ d * R ^ d)
            = (d : ℝ) * C2 * 2 ^ d * (R ^ (-(d : ℝ)) * R ^ d) := by
              dsimp only [e₂]
              ring
          _ = K := by rw [hcancel, mul_one]
      have hv0 : volume B ≠ 0 := (volume_euclideanBall_pos c hR).ne'
      have hvt : volume B ≠ ⊤ := volume_euclideanBall_ne_top c hR.le
      refine h.trans ?_
      calc volume B ^ p⁻¹ * ENNReal.ofReal ((d : ℝ) * m)
          = volume B ^ p⁻¹ * (ENNReal.ofReal ((d : ℝ) * e₂) *
              ENNReal.ofReal (∫ y in A, |f y|)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg d) he₂)]
            congr 2
            dsimp only [m]
            ring
        _ ≤ volume B ^ p⁻¹ * (ENNReal.ofReal ((d : ℝ) * e₂) *
              (volume B ^ (1 - p⁻¹) * N)) :=
            mul_le_mul_right (mul_le_mul_right hL1 _) _
        _ = ENNReal.ofReal ((d : ℝ) * e₂) *
              (volume B ^ p⁻¹ * volume B ^ (1 - p⁻¹)) * N := by ring
        _ = ENNReal.ofReal ((d : ℝ) * e₂) * volume B * N := by
            rw [← ENNReal.rpow_add _ _ hv0 hvt, add_sub_cancel, ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal K * N := mul_le_mul_left hcoef _
    refine hle.trans ((eLpNorm_add_le hq1).trans ((add_le_add hG1 hconst).trans ?_))
    rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg (zero_le_one.trans hCN) hp0.le) hK]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hKp : K ≤ K * p := le_mul_of_one_le_right hK (by linarith)
    rw [add_mul]
    exact add_le_add le_rfl hKp

/-- The `C^{1,1/2}` estimate for an interior `L^{2d}` source: the gradient of the
solution of `-Δ w = f` has a representative `V` on the closed ball with
`|V| ≤ C R^{1/2} ‖f‖_{2d}` and `|V(x') - V(x)| ≤ C |x' - x|^{1/2} ‖f‖_{2d}`. -/
theorem exists_ball_dirichlet_gradient_holder (d : ℕ) (hd : 3 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ {f : Vec d → ℝ},
      MemLp f (ENNReal.ofReal (2 * (d : ℝ)))
        (volume.restrict (euclideanBall c (θ * R))) →
      ∀ w : H10Function (euclideanBall c R),
      IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
        w.toH1Function ((euclideanBall c (θ * R)).indicator f) 0 →
      ∃ V : Vec d → Vec d,
        w.toH1Function.grad =ᵐ[volumeOn (euclideanBall c R)] V ∧
        (∀ i, ∀ x ∈ euclideanClosedBall c R, |V x i| ≤ C * R ^ (1 / 2 : ℝ) *
          (eLpNorm f (ENNReal.ofReal (2 * (d : ℝ)))
            (volume.restrict (euclideanBall c (θ * R)))).toReal) ∧
        (∀ i, ∀ x ∈ euclideanClosedBall c R, ∀ x' ∈ euclideanClosedBall c R,
          |V x' i - V x i| ≤ C * vecEuclideanNorm (x' - x) ^ (1 / 2 : ℝ) *
            (eLpNorm f (ENNReal.ofReal (2 * (d : ℝ)))
              (volume.restrict (euclideanBall c (θ * R)))).toReal) := by
  obtain ⟨C, hC, h⟩ := ballGreenGradientPotential_bounds (d := d) (by omega) hθ hθ'
  refine ⟨C, hC, fun c {R} hR {f} hf w hw => ?_⟩
  refine ⟨fun x i => ballGreenGradientPotential c R θ f i x,
    (ae_eq_ballGreen_h10_solution hd hR hθ hθ' hf w hw).2,
    fun i x hx => (h c hR hf i).1 x hx, fun i x hx x' hx' => (h c hR hf i).2 x hx x' hx'⟩

end IsotropicDrift.Foundations.NewtonForms
