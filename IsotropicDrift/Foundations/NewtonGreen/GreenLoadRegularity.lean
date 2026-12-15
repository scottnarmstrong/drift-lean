/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.GreenLoad
public import IsotropicDrift.Foundations.Potentials.Kernel

/-! # Sobolev data of the ball Green potential

the Green function estimates and Section 9 of an earlier version. The Green pairing is bounded in the
ball and extends continuously to the sphere with value zero there.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

variable {d : ℕ}

local notation "P" => (2 * (d : ℝ))
local notation "Q" => ((2 * (d : ℝ)) / (2 * (d : ℝ) - 1))

/-- The conjugate exponents for the manuscript's interior load. -/
theorem green_holder_exponents (hd : 3 ≤ d) : Real.HolderConjugate P Q := by
  have hd' : (1 : ℝ) < 2 * (d : ℝ) := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact Real.HolderConjugate.conjExponent hd'

/-- The Green value kernel has a uniform subcritical norm in the source variable. -/
theorem eLpNorm_ballGreen_uniform (hd : 3 ≤ d) (c : Vec d) {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ euclideanClosedBall c R,
      eLpNorm (ballGreen c R x) (ENNReal.ofReal Q) (volume.restrict (euclideanBall c (θ * R))) ≤
        ENNReal.ofReal M := by
  let S := euclideanBall c (θ * R)
  let μ := volume.restrict S
  let : IsFiniteMeasure μ := ⟨by simpa [μ, S] using
    (volume_euclideanBall_ne_top c (mul_nonneg hθ.le hR.le)).lt_top⟩
  have hq : 0 < Q := (green_holder_exponents hd).symm.pos
  have hq₁ : 1 ≤ ENNReal.ofReal Q := by simpa using (green_holder_exponents hd).symm.lt.le
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hsub : -(d : ℝ) < (2 - (d : ℝ)) * Q := by
    rw [← mul_div_assoc, lt_div_iff₀ (show 0 < 2 * (d : ℝ) - 1 by linarith)]
    nlinarith
  let C := newtonConst d / ((d : ℝ) - 2)
  have hC : 0 ≤ C := div_nonneg newtonConst_nonneg (by linarith)
  obtain ⟨K, hK, hk⟩ := Potentials.exists_eLpNorm_ball_radial_le d
    (s := 2 - (d : ℝ)) (by linarith) hq (by linarith)
  let L := K * (2 * R) ^ (((2 - (d : ℝ)) * Q + d) / Q)
  have hL : 0 ≤ L := mul_nonneg hK.le (Real.rpow_nonneg (by positivity) _)
  obtain ⟨A, hA, ha⟩ := exists_abs_ballGreenImage_le c hR hθ hθ'
  let U := (μ univ) ^ (ENNReal.ofReal Q).toReal⁻¹
  have hUf : U ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _)
  refine ⟨C * L + A * U.toReal, by positivity, fun x hx => ?_⟩
  have hs (p : Vec d) (hp : p ∈ S) : p ∈ euclideanClosedBall c (θ * R) :=
    euclideanBall_subset_euclideanClosedBall _ _ hp
  have hSB : S ⊆ euclideanBall x (2 * R) := by
    intro p hp
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * R)).mpr
      (source_dist_lt_two_radius hR hθ hθ' hx (hs p hp))
  have hΓ : eLpNorm (fun p => fundamental (x - p)) (ENNReal.ofReal Q) μ ≤ ENNReal.ofReal (C * L) := by
    have heq : (fun p => fundamental (x - p)) =
        C • (fun p => vecEuclideanNorm (x - p) ^ (2 - (d : ℝ))) := by
      funext p
      rw [fundamental_eq_radial]
      rfl
    rw [heq]
    refine eLpNorm_const_smul_le.trans ?_
    have hb := (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hSB)).trans
      (hk x (2 * R) (by positivity))
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hC, ENNReal.ofReal_mul hC]
    gcongr
  have himage : eLpNorm (ballGreenImage c R x) (ENNReal.ofReal Q) μ ≤ ENNReal.ofReal (A * U.toReal) := by
    have hm : AEStronglyMeasurable (ballGreenImage c R x) μ :=
      ((measurable_ballGreenImage c R).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hb := eLpNorm_le_of_ae_bound hm (C := A) (p := ENNReal.ofReal Q) (by
      filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c (θ * R))] with p hp
      exact ha x hx p (hs p hp))
    rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_toReal hUf]
    simpa only [U, mul_comm] using hb
  change eLpNorm ((fun p => fundamental (x - p)) - ballGreenImage c R x)
    (ENNReal.ofReal Q) μ ≤ _
  refine (eLpNorm_sub_le hq₁).trans ((add_le_add hΓ himage).trans_eq ?_)
  rw [ENNReal.ofReal_add (mul_nonneg hC hL) (by positivity)]

/-- Jointly measurable kernels give measurable load pairings on the evaluation region. -/
theorem aestronglyMeasurable_pairing {B S : Set (Vec d)} {K : Vec d × Vec d → ℝ}
    (hK : Measurable K) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict S)) :
    AEStronglyMeasurable (fun x => ∫ p in S, K (x, p) * f p) (volume.restrict B) :=
  (hK.aestronglyMeasurable.mul hf.comp_snd).integral_prod_right'

/-- The Green integral and its derivative pairing give an H¹ representative. -/
def ballGreenToH1 (hd : 3 ≤ d) {c : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) {f : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal P) (volume.restrict (euclideanBall c (θ * R)))) :
    H1Function (euclideanBall c R) := by
  let B := euclideanBall c R
  let S := euclideanBall c (θ * R)
  letI : IsFiniteMeasure (volume.restrict B) := ⟨by simpa [B] using
    (volume_euclideanBall_ne_top c hR.le).lt_top⟩
  letI : IsFiniteMeasure (volume.restrict S) := ⟨by simpa [S] using
    (volume_euclideanBall_ne_top c (mul_nonneg hθ.le hR.le)).lt_top⟩
  have hP : 1 ≤ ENNReal.ofReal P := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (green_holder_exponents hd).lt.le
  refine ⟨ballGreenPotential c R θ f, (fun x i => ballGreenGradientPotential c R θ f i x),
    ?_, ?_, hasWeakGradientOn_ballGreenPotential hd hR hθ hθ' (hf.integrable hP)⟩
  · obtain ⟨M, hM, h⟩ := eLpNorm_ballGreen_uniform hd c hR hθ hθ'
    apply MemLp.of_bound (aestronglyMeasurable_pairing (measurable_ballGreen c R)
      hf.aestronglyMeasurable) (M * (eLpNorm f (ENNReal.ofReal P) (volume.restrict S)).toReal)
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c R)] with x hx
    exact abs_integral_mul_le_of_eLpNorm (green_holder_exponents hd) hf
      (h x (euclideanBall_subset_euclideanClosedBall _ _ hx)) hM
  · intro i
    obtain ⟨M, _, h⟩ := ballGreenGradientPotential_bounds (by omega : 2 ≤ d) hθ hθ'
    apply MemLp.of_bound (aestronglyMeasurable_pairing (measurable_ballGreenDeriv c R i)
      hf.aestronglyMeasurable)
      (M * R ^ (1 / 2 : ℝ) * (eLpNorm f (ENNReal.ofReal P) (volume.restrict S)).toReal)
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c R)] with x hx
    exact (h c hR hf i).1 x (euclideanBall_subset_euclideanClosedBall _ _ hx)

/-- The Green integral vanishes at every point of the solve sphere. -/
theorem ballGreenPotential_eq_zero_on_sphere {c x : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hx : x ∈ euclideanSphere c R) (f : Vec d → ℝ) :
    ballGreenPotential c R θ f x = 0 := by
  simp only [ballGreenPotential, ballGreen_eq_zero_on_sphere c _ x hR hx, zero_mul, integral_zero]

/-- The Green integral is continuous at the solve sphere from the interior.
The source ball keeps the diagonal away from this boundary limit. -/
theorem continuousWithinAt_ballGreenPotential_sphere (hd : 3 ≤ d) {c x : Vec d} {R θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1) (hx : x ∈ euclideanSphere c R)
    {f : Vec d → ℝ} (hf : IntegrableOn f (euclideanBall c (θ * R))) :
    ContinuousWithinAt (ballGreenPotential c R θ f) (euclideanClosedBall c R) x := by
  let B := euclideanClosedBall c R
  let S := euclideanBall c (θ * R)
  let μ := volume.restrict S
  let δ := (1 - θ) * R / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hs : vecNormSq (x - c) = R ^ 2 := hx
  have hnorm : vecEuclideanNorm (x - c) = R := by
    rw [← vecEuclideanNorm_sq] at hs
    nlinarith [vecEuclideanNorm_nonneg (x - c)]
  have hxB : x ∈ B := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).2 hnorm.le
  obtain ⟨A, _, ha⟩ := exists_abs_ballGreenImage_le c hR hθ hθ'
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let C := newtonConst d / ((d : ℝ) - 2)
  have hC : 0 ≤ C := div_nonneg newtonConst_nonneg (by linarith)
  let M := C * δ ^ (2 - (d : ℝ)) + A
  have hsep : ∀ᶠ y in 𝓝[B] x, θ * R + δ < vecEuclideanNorm (y - c) := by
    have hcont : ContinuousAt (fun y : Vec d => vecEuclideanNorm (y - c)) x :=
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)).continuousAt
    have hlt : θ * R + δ < vecEuclideanNorm (x - c) := by
      rw [hnorm]
      dsimp [δ]
      nlinarith
    exact (hcont.tendsto.eventually_const_lt hlt).filter_mono nhdsWithin_le_nhds
  change Tendsto (fun y => ∫ p, ballGreen c R y p * f p ∂μ) (𝓝[B] x)
    (𝓝 (∫ p, ballGreen c R x p * f p ∂μ))
  refine tendsto_integral_filter_of_dominated_convergence (fun p => M * |f p|) ?_ ?_
    (hf.abs.const_mul M) ?_
  · exact Eventually.of_forall fun y => (((measurable_ballGreen c R).comp
      ((measurable_const (a := y)).prodMk measurable_id)).aestronglyMeasurable).mul
        hf.aestronglyMeasurable
  · filter_upwards [hsep, self_mem_nhdsWithin] with y hy hyB
    filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c (θ * R))] with p hp
    have hpB := euclideanBall_subset_euclideanClosedBall _ _ hp
    have hp' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos hθ hR)).1 hp
    have ht := vecEuclideanNorm_add_le (y - p) (p - c)
    rw [sub_add_sub_cancel] at ht
    have hdist : δ ≤ vecEuclideanNorm (y - p) := by linarith
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine (abs_sub _ _).trans (add_le_add ?_ (ha y hyB p hpB))
    rw [abs_of_nonneg (fundamental_nonneg hd _), fundamental_eq_radial]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hdist (by linarith)) hC
  · filter_upwards [ae_restrict_mem (measurableSet_euclideanBall c (θ * R))] with p hp
    have hpB := euclideanClosedBall_source_subset hR hθ hθ'
      (euclideanBall_subset_euclideanClosedBall _ _ hp)
    have hxp : x ≠ p := by
      intro he
      have hh := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hpB
      rw [← he, hnorm] at hh
      exact (lt_irrefl _ hh)
    have hshift : ContinuousAt (fun y : Vec d => y - p) x :=
      (continuous_id.sub continuous_const).continuousAt
    have hpair : ContinuousAt (fun y : Vec d => (y, p)) x :=
      (continuous_id.prodMk continuous_const).continuousAt
    have h₁ : ContinuousAt (fun y => fundamental (y - p)) x :=
      (hasFDerivAt_fundamental hd (sub_ne_zero.mpr hxp)).continuousAt.comp'
        (f := fun y => y - p) hshift
    have h₂ : ContinuousAt (fun y => ballGreenImage c R y p) x :=
      (contDiffAt_ballGreenImage_of_mem hR hxB hpB).continuousAt.comp'
        (f := fun y => (y, p)) hpair
    exact ((h₁.sub h₂).mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds

end

end IsotropicDrift.Foundations.NewtonGreen
