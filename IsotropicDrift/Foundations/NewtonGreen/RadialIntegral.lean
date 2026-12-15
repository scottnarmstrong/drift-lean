/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Analysis.RieszWeakTypeRadial
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Radial integration on native vectors

Power integrals for the Newtonian estimates in the Green function estimates, especially
Section 9 of an earlier version.
-/

@[expose] public section

open MeasureTheory Set Metric

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE

noncomputable section

variable {d : ℕ}

private theorem finrank_hilbertVec : Module.finrank ℝ (HilbertVec d) = d :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).finrank_eq.trans (by simp)

private theorem norm_ofLp (x : HilbertVec d) : vecEuclideanNorm (WithLp.ofLp x) = ‖x‖ :=
  (HilbertVec.norm_eq_vecEuclideanNorm x).symm

private theorem integral_radial [NeZero d] (f : ℝ → ℝ) :
    (∫ x : Vec d, f (vecEuclideanNorm x)) =
      ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal) *
        ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * f r := by
  rw [← (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
    measurableEmbedding_ofLp_hilbert (fun x : Vec d => f (vecEuclideanNorm x))]
  simp only [norm_ofLp, integral_fun_norm_addHaar, finrank_hilbertVec,
    volume_ball_hilbert_eq_euclideanBall, Measure.real, nsmul_eq_mul, smul_eq_mul, mul_assoc]

private theorem integrable_radial_iff [NeZero d] (f : ℝ → ℝ) :
    Integrable (fun x : Vec d => f (vecEuclideanNorm x)) ↔
      IntegrableOn (fun r : ℝ => r ^ (d - 1) * f r) (Ioi 0) := by
  rw [← (PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb
    measurableEmbedding_ofLp_hilbert (g := fun x : Vec d => f (vecEuclideanNorm x))]
  change Integrable (fun x : HilbertVec d => f (vecEuclideanNorm (WithLp.ofLp x))) ↔ _
  simp only [norm_ofLp, integrable_fun_norm_addHaar, finrank_hilbertVec,
    smul_eq_mul]

private theorem radial_cutoff (s : ℝ) (A : Set ℝ) :
    (fun x : Vec d => A.indicator (fun r : ℝ => r ^ s) (vecEuclideanNorm x)) =
      (vecEuclideanNorm ⁻¹' A).indicator (fun x : Vec d => vecEuclideanNorm x ^ s) := by
  funext x
  rfl

private theorem weighted_power [NeZero d] (s : ℝ) {r : ℝ} (hr : r ∈ Ioi (0 : ℝ)) :
    r ^ (d - 1) * r ^ s = r ^ (s + (d : ℝ) - 1) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))]
  congr 1
  ring

private theorem radial_power [NeZero d] (s : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    let f := fun x : Vec d => vecEuclideanNorm x ^ s
    let g := fun r : ℝ => r ^ (s + (d : ℝ) - 1)
    (IntegrableOn f (vecEuclideanNorm ⁻¹' A) ↔ IntegrableOn g (Ioi 0 ∩ A)) ∧
    (∫ x in vecEuclideanNorm ⁻¹' A, f x) =
      ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal) *
        ∫ r in Ioi 0 ∩ A, g r := by
  dsimp
  have hmeas := measurable_vecEuclideanNorm (d := d) hA
  have heq (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ (d - 1) * A.indicator (fun u : ℝ => u ^ s) r =
        A.indicator (fun u : ℝ => u ^ (s + (d : ℝ) - 1)) r := by
    by_cases h : r ∈ A <;> simp [h, weighted_power (d := d) s hr]
  constructor
  · rw [← integrable_indicator_iff hmeas, ← radial_cutoff, integrable_radial_iff,
      ← inter_comm A (Ioi (0 : ℝ)), ← integrableOn_indicator_iff hA]
    exact integrable_congr (ae_restrict_of_forall_mem measurableSet_Ioi heq)
  · rw [← integral_indicator hmeas, ← radial_cutoff, integral_radial,
      ← setIntegral_indicator hA]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi heq

private theorem ball_preimage {R : ℝ} (hR : 0 < R) :
    (vecEuclideanNorm ⁻¹' Iio R : Set (Vec d)) = euclideanBall 0 R := by
  ext x
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hR, sub_zero]
  rfl

private theorem ioi_inter_iio (R : ℝ) : Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R := rfl

private theorem ioi_inter_ici {R : ℝ} (hR : 0 < R) : Ioi (0 : ℝ) ∩ Ici R = Ici R :=
  inter_eq_right.mpr fun _ hx => hR.trans_le hx

/-- A radial power above the local integrability threshold is integrable on a ball. -/
theorem integrableOn_radialPower_ball [NeZero d] {s R : ℝ} (hs : -(d : ℝ) < s) (hR : 0 < R) :
    IntegrableOn (fun x : Vec d => vecEuclideanNorm x ^ s) (euclideanBall 0 R) := by
  rw [← ball_preimage hR, (radial_power s measurableSet_Iio).1, ioi_inter_iio,
    intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  linarith

/-- Exact radial power integral in a round ball, with the Lebesgue unit-ball constant. -/
theorem integral_radialPower_ball [NeZero d] {s R : ℝ} (hs : -(d : ℝ) < s) (hR : 0 < R) :
    ∫ x in euclideanBall (0 : Vec d) R, vecEuclideanNorm x ^ s =
      ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal) *
        (R ^ (s + d) / (s + d)) := by
  rw [← ball_preimage hR, (radial_power s measurableSet_Iio).2, ioi_inter_iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith))]
  have hexp : s + (d : ℝ) - 1 + 1 = s + d := by ring
  rw [hexp, Real.zero_rpow (by linarith : s + (d : ℝ) ≠ 0), sub_zero]

/-- A radial power below the tail threshold is integrable outside a positive-radius ball. -/
theorem integrableOn_radialPower_exterior [NeZero d] {s R : ℝ} (hs : s < -(d : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun x : Vec d => vecEuclideanNorm x ^ s) (euclideanBall 0 R)ᶜ := by
  rw [← ball_preimage hR, ← preimage_compl, compl_Iio,
    (radial_power s measurableSet_Ici).1, ioi_inter_ici hR, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_rpow_of_lt (by linarith) hR

/-- Exact radial power tail integral outside a positive-radius ball. -/
theorem integral_radialPower_exterior [NeZero d] {s R : ℝ} (hs : s < -(d : ℝ)) (hR : 0 < R) :
    ∫ x in (euclideanBall (0 : Vec d) R)ᶜ, vecEuclideanNorm x ^ s =
      ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal) *
        (R ^ (s + d) / (-(s + d))) := by
  rw [← ball_preimage hR, ← preimage_compl, compl_Iio,
    (radial_power s measurableSet_Ici).2, ioi_inter_ici hR, integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by linarith) hR]
  rw [show s + (d : ℝ) - 1 + 1 = s + d by ring, div_neg, neg_div]

end

end IsotropicDrift.Foundations.NewtonGreen
