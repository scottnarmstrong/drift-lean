/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardOperator
public import IsotropicDrift.Foundations.NeumannForms.InwardIBP

/-!
# Duality for the scalar inward operator

For `f ∈ L^q(B_1)`, `q > d`, and a test function `G ∈ C_c^∞(B_1)`,
`∫ G · S_i f = - ∫_{B_1} f · C^a_i(G)`, where `C^a_i(G)` is the weighted affine current with the time weight
`(1-s)^{d-2}` (`weightedAffineCurrent`). The proof is Fubini with the kernel majorant, and the kernel
identity of `InwardDualKernel`.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

variable {d : ℕ}

theorem integral_mul_inwardScalar (hd : 2 ≤ d) {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) {q : ℝ}
    (hq : (d : ℝ) < q) (i : Fin d) {G : Vec d → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGc : HasCompactSupport G) (hGs : tsupport G ⊆ euclideanBall (0 : Vec d) 1) {f : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) (volumeOn (euclideanBall (0 : Vec d) 1))) :
    (∫ x, G x * inwardScalar 0 1 θ i f x) =
      -∫ z in euclideanBall (0 : Vec d) 1, f z * weightedAffineCurrent (inwardTime d) G θ z i := by
  set B := euclideanBall (0 : Vec d) 1 with hB
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hM' : ∀ y, |θ y| ≤ M := fun y => by simpa only [Real.norm_eq_abs] using hM y
  obtain ⟨A, hA, heval⟩ := inwardScalar_eval_bound hd hθ.continuous hθs hM' hq i
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have hBfin : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr
    (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).volume_lt_top.ne
  have hGint : Integrable G := hG.continuous.integrable_of_hasCompactSupport hGc
  have hGzero : ∀ x, x ∉ B → G x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hGs h))
  set N := eLpNorm f (ENNReal.ofReal q) (volumeOn B) with hN
  set F : Vec d × Vec d → ℝ := fun q => G q.1 * (inwardKernel θ q.1 q.2 i * f q.2) with hF
  have hFmeas : AEStronglyMeasurable F (volume.prod (volumeOn B)) :=
    (hG.continuous.comp continuous_fst).aestronglyMeasurable.mul
      (((measurable_inwardKernel_apply hθ.continuous i).aestronglyMeasurable).mul
        (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd)))
  have hFint : Integrable F (volume.prod (volumeOn B)) := by
    rw [integrable_prod_iff hFmeas]
    refine ⟨ae_of_all _ fun x => ?_, ?_⟩
    · by_cases hx : x ∈ B
      · exact ((heval x hx hf).1).const_mul (G x)
      · simp [hF, hGzero x hx]
    · have hmeas : AEStronglyMeasurable (fun x => ∫ z, ‖F (x, z)‖ ∂(volumeOn B)) volume :=
        hFmeas.norm.integral_prod_right'
      refine Integrable.mono' ((hGint.norm).mul_const (A * N).toReal) hmeas
        (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ B
      · have h1 : ∫ z, ‖F (x, z)‖ ∂(volumeOn B) =
            ‖G x‖ * ∫ z, ‖inwardKernel θ x z i * f z‖ ∂(volumeOn B) := by
          rw [← integral_const_mul]
          congr 1
          funext z
          simp only [hF, norm_mul]
        have hmk : AEStronglyMeasurable (fun z => inwardKernel θ x z i * f z) (volumeOn B) :=
          ((measurable_inwardKernel_apply hθ.continuous i).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable
        have h2 : ∫ z, ‖inwardKernel θ x z i * f z‖ ∂(volumeOn B) ≤ (A * N).toReal := by
          rw [integral_norm_eq_lintegral_enorm hmk]
          exact ENNReal.toReal_mono (ENNReal.mul_ne_top hA hf.eLpNorm_ne_top) (heval x hx hf).2
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), h1]
        exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      · simp [hF, hGzero x hx]
  have hθi : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hθyi : ∀ j : Fin d, Integrable (fun y => θ y * y j) := fun j =>
    (hθ.continuous.mul (continuous_apply j)).integrable_of_hasCompactSupport hθc.mul_right
  have hGzi : ∀ j : Fin d, Integrable (fun y => G y * y j) := fun j =>
    (hG.continuous.mul (continuous_apply j)).integrable_of_hasCompactSupport hGc.mul_right
  have hker := weightedAffineCurrent_inwardTime_ae_eq hd hG.continuous.measurable hGint
    hθ.continuous.measurable hθi hGzi hθyi
  have e1 : (∫ x, G x * inwardScalar 0 1 θ i f x) = ∫ x, ∫ z, F (x, z) ∂(volumeOn B) := by
    congr 1
    funext x
    simp only [hF, inwardScalar]
    rw [← integral_const_mul]
  rw [e1, integral_integral_swap hFint]
  rw [← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hker] with z hz
  have hz' : weightedAffineCurrent (inwardTime d) G θ z i = -∫ x, G x * inwardKernel θ x z i := by
    simpa using congrFun hz i
  simp only [hF]
  have : ∀ x, G x * (inwardKernel θ x z i * f z) = f z * (G x * inwardKernel θ x z i) := by
    intro x; ring
  simp_rw [this]
  rw [integral_const_mul, hz']
  ring

end IsotropicDrift.Foundations.NeumannForms
