/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.BallKernelEnergy
public import IsotropicDrift.Foundations.NewtonGreen.GreenExhaustion
public import PDEFoundation.PDE.HarmonicEnergy

/-! # Homogeneous negative Sobolev duality

Section 16 of an earlier version. Exhaustion by the ball Dirichlet
problems identifies the whole-space quadratic dual norm with the
Newtonian energy, including signed loads.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE MeasureTheory Set Filter Topology

noncomputable section

variable {d : ℕ}

/-- The quadratic dual objective on a smooth whole-space scalar test. -/
def homogeneousDualObjective (A : Set (Vec d)) (f φ : Vec d → ℝ) : ℝ :=
  2 * (∫ x in A, f x * φ x) - ∫ x, vecNormSq (classicalGradient φ x)

/-- Quadratic variational definition of the squared homogeneous negative Sobolev
norm, with the load extended by zero from its source region. -/
def homogeneousHMinusOneScalarSq (A : Set (Vec d)) (f : Vec d → ℝ) : ℝ :=
  sSup {e : ℝ | ∃ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
    homogeneousDualObjective A f φ = e}

/-- Squared homogeneous negative Sobolev norm of a vector, in the Hilbert
direct sum of the coordinate spaces. -/
def homogeneousHMinusOneVectorSq (A : Set (Vec d)) (L : Vec d → Vec d) : ℝ :=
  ∑ i : Fin d, homogeneousHMinusOneScalarSq A (fun x => L x i)

private theorem setIntegral_grad_energy_eq {B : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : tsupport φ ⊆ B) :
    (∫ x in B, vecNormSq (classicalGradient φ x)) =
      ∫ x, vecNormSq (classicalGradient φ x) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hg : classicalGradient φ x = 0 := by
    ext i
    change euclideanCoordDeriv i φ x = 0
    exact image_eq_zero_of_notMem_tsupport (fun hi => hx (hφ
      (tsupport_euclideanCoordDeriv_subset_tsupport i φ hi)))
  simp only [hg, vecNormSq, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

private theorem tendsto_h10_dual_objective {B A : Set (Vec d)} (hA : MeasurableSet A)
    (hAB : A ⊆ B) {f : Vec d → ℝ} (hf : MemL2On A f) (u : H10Function B) :
    Tendsto (fun n => homogeneousDualObjective A f (u.approx n)) atTop
      (𝓝 (2 * (∫ x in A, f x * u x) - ∫ x in B, vecNormSq (u.toH1Function.grad x))) := by
  let ψ (n : ℕ) := u.toWeakTestFunction n
  have hfB : MemL2On B (A.indicator f) :=
    ((memLp_indicator_iff_restrict hA).2 hf).mono_measure Measure.restrict_le_self
  have hp := tendsto_setIntegral_mul_of_tendsto_eLpNorm hfB
    (fun n => (ψ n).memL2On) u.toH1Function.memL2 u.tendsto_approx
  have hpair : Tendsto (fun n => ∫ x in A, f x * u.approx n x) atTop
      (𝓝 (∫ x in A, f x * u x)) := by
    simpa only [setIntegral_indicator_mul hA hAB, ψ, H10Function.toWeakTestFunction_toFun] using hp
  have hgrad := tendsto_setIntegral_vecNormSq_of_tendsto_eLpNorm
    (fun n => (ψ n).grad_memVectorL2On) u.toH1Function.gradMemL2 u.tendsto_approx_grad
  have hg : Tendsto (fun n => ∫ x, vecNormSq (classicalGradient (u.approx n) x)) atTop
      (𝓝 (∫ x in B, vecNormSq (u.toH1Function.grad x))) := by
    refine hgrad.congr fun n => ?_
    exact setIntegral_grad_energy_eq (u.approx_support_subset n)
  exact (hpair.const_mul 2).sub hg

private theorem homogeneousDualObjective_le_ballGreenForm (hd : 3 ≤ d) {R : ℝ}
    (hR : 0 < R) {A : Set (Vec d)} (hA : MeasurableSet A)
    (hAS : A ⊆ euclideanBall (0 : Vec d) ((1 / 2 : ℝ) * R))
    {f : Vec d → ℝ} (hf : MemL2On A f) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ euclideanBall (0 : Vec d) R) :
    homogeneousDualObjective A f φ ≤
      kernelForm A (fun z => ballGreen 0 R z.1 z.2) f := by
  obtain ⟨u, hu, henergy⟩ := exists_dirichlet_energy_eq_ballGreenForm hd hR
    (by norm_num) (by norm_num) hA hAS hf
  let B := euclideanBall (0 : Vec d) R
  let v := H10Function.ofContDiff (U := B) (isOpen_euclideanBall _ _) hφ hφc hφs
  have hAB : A ⊆ B := hAS.trans ((euclideanBall_subset_euclideanClosedBall _ _).trans
    (euclideanClosedBall_source_subset hR (by norm_num) (by norm_num)))
  have h := dirichlet_objective_le_energy hu v
  rw [setIntegral_indicator_mul hA hAB, henergy] at h
  have hv : v.toH1Function.toFun = φ := H10Function.ofContDiff_toFun _ _ _ _
  have hvg : v.toH1Function.grad = classicalGradient φ := H10Function.ofContDiff_grad _ _ _ _
  change 2 * (∫ x in A, f x * v.toH1Function.toFun x) -
    (∫ x in B, vecNormSq (v.toH1Function.grad x)) ≤ _ at h
  rw [hv, hvg, setIntegral_grad_energy_eq hφs] at h
  exact h

private theorem exists_exhausting_balls (a : ℝ) :
    ∃ R : ℕ → ℝ, (∀ n, max 1 (2 * a) ≤ R n) ∧ Tendsto R atTop atTop := by
  let R : ℕ → ℝ := fun n => max 1 (2 * a) + n
  have hr (n : ℕ) : max 1 (2 * a) ≤ R n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨R, hr, tendsto_atTop.2 fun b => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with n hn
  exact hn.trans (le_add_of_nonneg_left (le_trans zero_le_one (le_max_left _ _)))

private theorem homogeneousDualObjective_le_newtonEnergy (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hsub : A ⊆ euclideanBall 0 a)
    {f : Vec d → ℝ} (hf : MemL2On A f) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    homogeneousDualObjective A f φ ≤ newtonEnergy A f := by
  obtain ⟨r, hr, hrs⟩ := NewtonRepresentation.exists_subset_euclideanBall_of_isCompact hφc
  obtain ⟨R, hR, hRt⟩ := exists_exhausting_balls a
  apply ge_of_tendsto (tendsto_ballGreenForm_atTop hd ha hA hsub hf hR hRt)
  filter_upwards [hRt.eventually (eventually_ge_atTop r)] with n hn
  have hnpos : 0 < R n := hr.trans_le hn
  apply homogeneousDualObjective_le_ballGreenForm hd hnpos hA _ hf hφ hφc
    (hrs.trans (euclideanBall_mono hr.le hn))
  exact hsub.trans (euclideanBall_mono ha.le (by linarith [(le_max_right 1 (2 * a)).trans (hR n)]))

/-- The scalar whole-space homogeneous dual energy is the signed Newtonian
kernel form on the bounded region carrying the load. -/
theorem homogeneousHMinusOneScalarSq_eq_newtonEnergy (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hsub : A ⊆ euclideanBall 0 a)
    {f : Vec d → ℝ} (hf : MemL2On A f) :
    homogeneousHMinusOneScalarSq A f = newtonEnergy A f := by
  let D := {e : ℝ | ∃ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
    homogeneousDualObjective A f φ = e}
  have hD : D.Nonempty :=
    ⟨homogeneousDualObjective A f 0, 0, contDiff_const, HasCompactSupport.zero, rfl⟩
  have hub : ∀ e ∈ D, e ≤ newtonEnergy A f := by
    rintro _ ⟨φ, hφ, hφc, rfl⟩
    exact homogeneousDualObjective_le_newtonEnergy hd ha hA hsub hf hφ hφc
  have hb : BddAbove D := ⟨newtonEnergy A f, fun _ he => hub _ he⟩
  change sSup D = newtonEnergy A f
  refine le_antisymm (csSup_le hD hub) ?_
  obtain ⟨R, hR, hRt⟩ := exists_exhausting_balls a
  apply le_of_tendsto' (tendsto_ballGreenForm_atTop hd ha hA hsub hf hR hRt)
  intro n
  have hnpos : 0 < R n := one_pos.trans_le ((le_max_left _ _).trans (hR n))
  have hAS : A ⊆ euclideanBall (0 : Vec d) ((1 / 2 : ℝ) * R n) :=
    hsub.trans (euclideanBall_mono ha.le (by linarith [(le_max_right 1 (2 * a)).trans (hR n)]))
  obtain ⟨u, hu, hE⟩ := exists_dirichlet_energy_eq_ballGreenForm hd hnpos
    (by norm_num) (by norm_num) hA hAS hf
  have hAB : A ⊆ euclideanBall (0 : Vec d) (R n) :=
    hsub.trans (euclideanBall_mono ha.le (by linarith [(le_max_right 1 (2 * a)).trans (hR n)]))
  have hself := integral_grad_pair_eq_load hu u
  rw [setIntegral_indicator_mul hA hAB] at hself
  have hlim := tendsto_h10_dual_objective hA hAB hf u
  have heq : 2 * (∫ x in A, f x * u x) - (∫ x in euclideanBall (0 : Vec d) (R n),
      vecNormSq (u.toH1Function.grad x)) = kernelForm A (fun z => ballGreen 0 (R n) z.1 z.2) f := by
    change (∫ x in euclideanBall (0 : Vec d) (R n), vecNormSq (u.toH1Function.grad x)) = _ at hself
    linarith
  rw [heq] at hlim
  exact le_of_tendsto' hlim fun k =>
    le_csSup hb ⟨u.approx k, u.approx_smooth k, u.approx_hasCompactSupport k, rfl⟩

/-- The Section 16 of an earlier version kernel identity for the squared homogeneous H⁻¹ norm of a
signed vector load carried by a bounded measurable region. -/
theorem homogeneousHMinusOneVectorSq_eq_integral_fundamental (hd : 3 ≤ d) {a : ℝ}
    (ha : 0 < a) {A : Set (Vec d)} (hA : MeasurableSet A)
    (hsub : A ⊆ euclideanBall 0 a) {L : Vec d → Vec d}
    (hL : MemVectorL2On A L) :
    homogeneousHMinusOneVectorSq A L =
      ∫ x in A, ∫ y in A, fundamental (x - y) * vecDot (L x) (L y) := by
  let μ := volume.restrict A
  let K (i : Fin d) (z : Vec d × Vec d) := fundamental (z.1 - z.2) * L z.1 i * L z.2 i
  have hV : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_euclideanBall_ne_top (0 : Vec d) ha.le) (measure_mono hsub)
  have hi (i : Fin d) : Integrable (K i) (μ.prod μ) := integrable_newtonEnergy hd hA hV (hL i)
  have hsum : (fun z : Vec d × Vec d => fundamental (z.1 - z.2) * vecDot (L z.1) (L z.2)) =
      fun z => ∑ i : Fin d, K i z := by
    funext z
    rw [vecDot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have hprod : Integrable
      (fun z : Vec d × Vec d => fundamental (z.1 - z.2) * vecDot (L z.1) (L z.2)) (μ.prod μ) := by
    rw [hsum]
    exact integrable_finsetSum _ fun i _ => hi i
  calc
    _ = ∑ i : Fin d, newtonEnergy A (fun x => L x i) :=
      Finset.sum_congr rfl fun i _ => homogeneousHMinusOneScalarSq_eq_newtonEnergy hd ha hA hsub (hL i)
    _ = ∑ i : Fin d, ∫ z, K i z ∂μ.prod μ := by
      exact Finset.sum_congr rfl fun i _ => (integral_prod _ (hi i)).symm
    _ = ∫ z, ∑ i : Fin d, K i z ∂μ.prod μ := (integral_finsetSum _ (fun i _ => hi i)).symm
    _ = _ := by rw [← hsum, integral_prod _ hprod]

/-- The signed Newtonian energy is nonnegative on bounded-support scalar loads. -/
theorem newtonEnergy_nonneg (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hsub : A ⊆ euclideanBall 0 a)
    {f : Vec d → ℝ} (hf : MemL2On A f) :
    0 ≤ newtonEnergy A f := by
  have hz := homogeneousDualObjective_le_newtonEnergy hd ha hA hsub hf
    (φ := 0) contDiff_const HasCompactSupport.zero
  simpa [homogeneousDualObjective, classicalGradient, euclideanCoordDeriv, vecNormSq, vecDot] using hz

/-- The homogeneous dual pairing bound for a smooth test, with the signed Newtonian
energy on the right. -/
theorem integral_load_mul_sq_le_newtonEnergy_mul_grad (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a)
    {A : Set (Vec d)} (hA : MeasurableSet A) (hsub : A ⊆ euclideanBall 0 a)
    {f : Vec d → ℝ} (hf : MemL2On A f) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ x in A, f x * φ x) ^ 2 ≤ newtonEnergy A f * ∫ x, vecNormSq (classicalGradient φ x) := by
  let P := ∫ x in A, f x * φ x
  let Q := newtonEnergy A f
  let E := ∫ x, vecNormSq (classicalGradient φ x)
  have hscale (t : ℝ) : 2 * (t * P) - t ^ 2 * E ≤ Q := by
    have hp (x : Vec d) : classicalGradient (fun y => t * φ y) x = t • classicalGradient φ x := by
      ext i
      simp only [classicalGradient_apply, Pi.smul_apply, smul_eq_mul]
      rw [fderiv_const_mul (hφ.differentiable (by simp) x)]
      rfl
    have h := homogeneousDualObjective_le_newtonEnergy hd ha hA hsub hf
      (φ := fun x => t * φ x) (contDiff_const.mul hφ) hφc.mul_left
    unfold homogeneousDualObjective at h
    simp_rw [hp, vecNormSq_smul, integral_const_mul] at h
    have hprod : (∫ x in A, f x * (t * φ x)) = t * P := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rwa [hprod] at h
  have hE : 0 ≤ E := integral_nonneg fun _ => vecNormSq_nonneg _
  change P ^ 2 ≤ Q * E
  rcases hE.eq_or_lt with h | h
  · rw [← h, mul_zero]
    suffices hP : P = 0 by rw [hP, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    by_contra hP
    have hb := hscale ((Q + 1) / (2 * P))
    rw [← h, mul_zero, sub_zero] at hb
    have he : 2 * ((Q + 1) / (2 * P) * P) = Q + 1 := by field_simp
    linarith only [hb, he]
  · have hb := mul_le_mul_of_nonneg_right (hscale (P / E)) h.le
    convert hb using 1
    field_simp
    ring

end

end IsotropicDrift.Foundations.NewtonGreen
