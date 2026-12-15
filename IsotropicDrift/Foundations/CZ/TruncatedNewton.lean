/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
public import IsotropicDrift.Foundations.Potentials.Young

/-! # Convolution by the truncated Newton gradient

The first-derivative terms in Sections 10 and 12 use
the linear-in-scale mass of the gradient kernel.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal Convolution

namespace IsotropicDrift.Foundations.CZ

open PDE NewtonGreen

/-- A coordinate of the gradient of the truncated Newton kernel acts by convolution
on every finite (L^p), with operator norm bounded by a dimensional constant
times the truncation radius. The range type can carry any real normed-space norm. -/
theorem exists_eLpNorm_truncated_newton_gradient_convolution_le
    (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S p : ℝ}, 0 < S → 1 ≤ p →
      ∀ i : Fin d, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
      ∀ {F : Vec d → E}, MemLp F (ENNReal.ofReal p) volume →
      let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
      MemLp (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) (ENNReal.ofReal p) volume ∧
      eLpNorm (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * S) * eLpNorm F (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hkernel⟩ :=
    eLpNorm_truncatedFundamental_radialMollifier_deriv_le hd (q := 1) one_pos (by simp)
  refine ⟨C, hC, fun {S p} hS hp i E _ _ F hF => ?_⟩
  let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
  change MemLp (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) (ENNReal.ofReal p) volume ∧ _
  have hK : eLpNorm K 1 volume ≤ ENNReal.ofReal (C * S) := by
    simpa only [K, ENNReal.ofReal_one, div_one, sub_add_cancel, Real.rpow_one] using hkernel hS i
  have hKi : Integrable K volume :=
    memLp_one_iff_integrable.mp (hK.trans_lt ENNReal.ofReal_lt_top)
  have hbound := (Potentials.eLpNorm_convolution_le_one hp hKi hF.aestronglyMeasurable).trans
    (mul_le_mul_left hK _)
  exact ⟨hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.eLpNorm_lt_top), hbound⟩

/-- The coordinate kernel vanishes outside the closed truncation ball. -/
theorem truncated_newton_gradient_eq_zero_off_ball {d : ℕ} (hd : 3 ≤ d)
    {S : ℝ} (hS : 0 < S) (i : Fin d) {y : Vec d} (hy : y ∉ euclideanClosedBall 0 S) :
    euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) y = 0 := by
  have hs := tsupport_truncatedFundamental_subset hd
    (contDiff_radialMollifierProfile d S).continuous hS
    (fun _ ht => radialMollifierProfile_eq_zero d hS ht) (integral_radialMollifier d hS)
  have hev : truncatedFundamental (radialMollifier S) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isClosed_euclideanClosedBall (0 : Vec d) S).isOpen_compl.mem_nhds hy] with x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  unfold euclideanCoordDeriv
  rw [hev.fderiv_eq]
  simp


/-- Every coordinate kernel of the truncated Newton gradient is integrable. -/
theorem integrable_truncated_newton_gradient {d : ℕ} (hd : 3 ≤ d)
    {S : ℝ} (hS : 0 < S) (i : Fin d) :
    Integrable (euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))) volume := by
  obtain ⟨_, _, hb⟩ :=
    eLpNorm_truncatedFundamental_radialMollifier_deriv_le hd (q := 1) one_pos (by simp)
  have hn : eLpNorm (euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))) 1 volume < ⊤ := by
    simpa only [ENNReal.ofReal_one] using ((hb hS i).trans_lt ENNReal.ofReal_lt_top)
  exact memLp_one_iff_integrable.mp hn

/-- The coordinate convolution on a ball uses only values in the ball
padded by the truncation radius. -/
theorem truncated_newton_convolution_eq_indicator_on_ball {d : ℕ} (hd : 3 ≤ d)
    {S R : ℝ} (hS : 0 < S) (hR : 0 < R) (z : Vec d) (i : Fin d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Vec d → E) :
    let U := euclideanBall z (R + S)
    let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
    let L := ContinuousLinearMap.lsmul ℝ ℝ (E := E)
    Set.EqOn (K ⋆[L, volume] F) (K ⋆[L, volume] U.indicator F) (euclideanBall z R) := by
  let U := euclideanBall z (R + S)
  let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
  let F₀ := U.indicator F
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := E)
  change EqOn (K ⋆[L, volume] F) (K ⋆[L, volume] F₀) (euclideanBall z R)
  intro x hx
  rw [convolution_lsmul, convolution_lsmul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ euclideanClosedBall (0 : Vec d) S
  · have hy' := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mp hy
    have hx' := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
    rw [sub_zero] at hy'
    have hsub : x - y ∈ U := by
      apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (add_pos hR hS)).mpr
      have htriangle := vecEuclideanNorm_add_le (x - z) (-y)
      rw [vecEuclideanNorm_neg, ← sub_eq_add_neg] at htriangle
      rw [show x - y - z = x - z - y by abel]
      linarith
    rw [show F₀ (x - y) = F (x - y) from indicator_of_mem hsub _]
  · rw [show K y = 0 from truncated_newton_gradient_eq_zero_off_ball hd hS i hy, zero_smul, zero_smul]

/-- The localized convolution bound uses data only in the ball padded by one
kernel radius. This applies without any integrability premise away from the padding. -/
theorem exists_eLpNorm_truncated_newton_gradient_convolution_on_ball_le
    (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S R p : ℝ}, 0 < S → 0 < R → 1 ≤ p →
      ∀ (z : Vec d) (i : Fin d), ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
      ∀ {F : Vec d → E}, MemLp F (ENNReal.ofReal p) (volumeOn (euclideanBall z (R + S))) →
      let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
      let H := K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
      MemLp H (ENNReal.ofReal p) (volumeOn (euclideanBall z R)) ∧
      eLpNorm H (ENNReal.ofReal p) (volumeOn (euclideanBall z R)) ≤
        ENNReal.ofReal (C * S) * eLpNorm F (ENNReal.ofReal p) (volumeOn (euclideanBall z (R + S))) := by
  obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_truncated_newton_gradient_convolution_le d hd
  refine ⟨C, hC, fun {S R p} hS hR hp z i E _ _ F hF => ?_⟩
  let U := euclideanBall z (R + S)
  let V := euclideanBall z R
  let K := euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
  let F₀ := U.indicator F
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := E)
  have hU : MeasurableSet U := measurableSet_euclideanBall _ _
  have hF₀ : MemLp F₀ (ENNReal.ofReal p) volume := (memLp_indicator_iff_restrict hU).mpr hF
  have heq : (K ⋆[L, volume] F) =ᵐ[volumeOn V] (K ⋆[L, volume] F₀) :=
    ae_restrict_of_forall_mem (measurableSet_euclideanBall _ _)
      (truncated_newton_convolution_eq_indicator_on_ball hd hS hR z i F)
  obtain ⟨hm, hn⟩ := hbound hS hp i hF₀
  change MemLp (K ⋆[L, volume] F) (ENNReal.ofReal p) (volumeOn V) ∧ _
  refine ⟨(hm.restrict V).ae_eq heq.symm, ?_⟩
  change eLpNorm (K ⋆[L, volume] F) (ENNReal.ofReal p) (volumeOn V) ≤ _
  rw [eLpNorm_congr_ae heq]
  apply (eLpNorm_restrict_le _ _ _ _).trans
  simpa only [F₀, eLpNorm_indicator_eq_eLpNorm_restrict hU] using hn

end IsotropicDrift.Foundations.CZ
