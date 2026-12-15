/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Analysis.RieszWeakTypeRadial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Square integrability of the far Riesz kernel

The annular Sobolev–Poincaré proof for the annular Poincaré estimates uses the (L^2) norm of the
order-one Riesz kernel outside a round ball. The radial integration is
transported through the same Hilbert identification as EllipticRegularityLean's
`PDE.lintegral_euclideanBall_rieszKernel`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

/-- The squared order-one Riesz kernel has an explicit integral outside a round ball. -/
theorem lintegral_riesz_sq_outside_ball {d : ℕ} (hd : 3 ≤ d) (x : Vec d)
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ y in (euclideanBall x ε)ᶜ,
      ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (2 - 2 * (d : ℝ))) =
      ENNReal.ofReal ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal *
        (ε ^ (2 - (d : ℝ)) / (d - 2))) := by
  let : NeZero d := ⟨by omega⟩
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hshift : euclideanBall x ε = translateSet x (euclideanBall (0 : Vec d) ε) := by
    ext y
    rw [mem_translateSet_iff_sub_mem, mem_euclideanBall_iff_vecEuclideanNorm_lt hε,
      mem_euclideanBall_iff_vecEuclideanNorm_lt hε, sub_zero]
  have hpre : (fun y : Vec d => y - x) ⁻¹' (euclideanBall (0 : Vec d) ε)ᶜ =
      (euclideanBall x ε)ᶜ := by rw [preimage_compl, preimage_subRight_eq_translateSet, ← hshift]
  have hcomp := (measurePreserving_sub_right (volume : Measure (Vec d)) x).setLIntegral_comp_preimage_emb (Homeomorph.subRight x).measurableEmbedding
      (fun y => ENNReal.ofReal (vecEuclideanNorm y ^ (2 - 2 * (d : ℝ))))
      (euclideanBall (0 : Vec d) ε)ᶜ
  simp only [hpre] at hcomp
  simp_rw [vecEuclideanNorm_sub_comm x]
  rw [hcomp]
  have hpres := (PiLp.volume_preserving_ofLp (Fin d)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_ofLp_hilbert (d := d))
    (fun y : Vec d => ENNReal.ofReal (vecEuclideanNorm y ^ (2 - 2 * (d : ℝ))))
    (euclideanBall (0 : Vec d) ε)ᶜ
  rw [← hpres, preimage_compl, preimage_ofLp_ball_eq_euclideanBall hε]
  have hnorm (y : HilbertVec d) : vecEuclideanNorm (WithLp.ofLp y) = ‖y‖ := by
    rw [HilbertVec.norm_eq_vecEuclideanNorm]
    rfl
  simp only [hnorm]
  let F : ℝ → ℝ := (Ici ε).indicator (fun t => t ^ (2 - 2 * (d : ℝ)))
  have hF : (fun y : HilbertVec d => F ‖y‖) =
      (Metric.ball (0 : HilbertVec d) ε)ᶜ.indicator (fun y => ‖y‖ ^ (2 - 2 * (d : ℝ))) := by
    ext y
    by_cases hy : ε ≤ ‖y‖
    · have hy' : y ∈ (Metric.ball (0 : HilbertVec d) ε)ᶜ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hy
      simp only [F, indicator_of_mem (show ‖y‖ ∈ Ici ε from hy), indicator_of_mem hy']
    · have hy' : y ∉ (Metric.ball (0 : HilbertVec d) ε)ᶜ := by
        simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hy
      simp only [F, indicator_of_notMem (show ‖y‖ ∉ Ici ε from hy), indicator_of_notMem hy']
  have hfin : Module.finrank ℝ (HilbertVec d) = d := by
    rw [(WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).finrank_eq]
    simp
  have hidentity : ∀ t ∈ Ioi (0 : ℝ), t ^ (d - 1) • F t =
      (Ici ε).indicator (fun t => t ^ (1 - (d : ℝ))) t := by
    intro t ht
    dsimp only [F]
    by_cases h : t ∈ Ici ε
    · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul,
        ← Real.rpow_natCast, ← Real.rpow_add ht, Nat.cast_sub (show 1 ≤ d by omega)]
      push_cast
      congr 1
      ring
    · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]
  have hradialInt : IntegrableOn (fun t : ℝ => t ^ (d - 1) • F t) (Ioi 0) := by
    refine (IntegrableOn.congr_fun ?_ (fun t ht => (hidentity t ht).symm) measurableSet_Ioi)
    apply Integrable.integrableOn
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) hε
  have hkernelInt : IntegrableOn (fun y : HilbertVec d => ‖y‖ ^ (2 - 2 * (d : ℝ)))
      (Metric.ball (0 : HilbertVec d) ε)ᶜ := by
    rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl, ← hF,
      integrable_fun_norm_addHaar, hfin]
    exact hradialInt
  rw [← ofReal_integral_eq_lintegral_ofReal hkernelInt
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    ← integral_indicator Metric.isOpen_ball.measurableSet.compl, ← hF,
    integral_fun_norm_addHaar, hfin, Measure.real, volume_ball_hilbert_eq_euclideanBall]
  have hval : (∫ t in Ioi (0 : ℝ), t ^ (d - 1) • F t) =
      ε ^ (2 - (d : ℝ)) / (d - 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hidentity, setIntegral_indicator measurableSet_Ici,
      inter_eq_right.mpr (show Ici ε ⊆ Ioi (0 : ℝ) from fun _ ht => hε.trans_le ht),
      integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt (by linarith : 1 - (d : ℝ) < -1) hε]
    have h₁ : 1 - (d : ℝ) + 1 = 2 - d := by ring
    rw [h₁]
    rw [show (2 : ℝ) - d = -(d - 2) by ring, div_neg, neg_div, neg_neg]
  rw [hval]
  simp only [nsmul_eq_mul, smul_eq_mul, mul_assoc]

end IsotropicDrift.Foundations.Poincare
