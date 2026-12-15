/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.CrescentWeakForm

/-!
# Quantitative transport of crescent field norms

Section 4 of an earlier version, proof step `e.annular.8`.
The forward differential and the Jacobian enter the divergence datum.
The pullback of the straightened gradient retains its Euclidean norm
bound up to the distortion of the same charts.
-/

public section

open Set MeasureTheory PDE Filter
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Clearing

open Poincare

variable {d : ℕ} {A B : Set (Vec d)}

/-- The coordinate operator norm controls Euclidean lengths. -/
theorem norm_linear_apply_euclidean (L : Vec d →L[ℝ] Vec d) (v : Vec d) :
    vecEuclideanNorm (L v) ≤ Real.sqrt (d : ℝ) * ‖L‖ * vecEuclideanNorm v := by
  refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((L.le_opNorm v).trans
    (mul_le_mul_of_nonneg_left (norm_le_vecEuclideanNorm _) (norm_nonneg _))) (Real.sqrt_nonneg _)

private theorem norm_transpose_apply_euclidean (L : Vec d →L[ℝ] Vec d) (v : Vec d) :
    vecEuclideanNorm (euclideanTranspose L v) ≤
      (d : ℝ) * (Real.sqrt (d : ℝ) * ‖L‖) * vecEuclideanNorm v := by
  calc
    _ ≤ ∑ i : Fin d, |euclideanTranspose L v i| := vecEuclideanNorm_le_sum_abs _
    _ ≤ ∑ _i : Fin d, (Real.sqrt (d : ℝ) * ‖L‖) * vecEuclideanNorm v := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [euclideanTranspose_apply]
      refine (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans ?_
      have hb := norm_linear_apply_euclidean L (basisVec i)
      rw [vecEuclideanNorm_basisVec, mul_one] at hb
      exact (mul_le_mul_of_nonneg_left hb (vecEuclideanNorm_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; ring

/-- A bounded coefficient followed by composition with a chart transports
native vector integrability and the Euclidean magnitude estimate. -/
theorem gradMemLpOn_and_norm_of_field_transport
    {f g : Vec d → Vec d} {L : ℝ≥0} {p : ℝ≥0∞} (hA : MeasurableSet A)
    (hf : Measurable f) (hmap : MapsTo f A B) (hinv : LeftInvOn g f A)
    (hLip : LipschitzOnWith L g B) {K : Vec d → (Vec d →L[ℝ] Vec d)}
    (hK : AEStronglyMeasurable K (volumeOn A)) {M : ℝ}
    (hbound : ∀ x ∈ A, ∀ v, vecEuclideanNorm (K x v) ≤ M * vecEuclideanNorm v)
    {F : Vec d → Vec d} (hF : GradMemLpOn B p F) :
    GradMemLpOn A p (fun x => K x (F (f x))) ∧
      eLpNorm (fun x => vecEuclideanNorm (K x (F (f x)))) p (volumeOn A) ≤
        (ENNReal.ofReal M * (((L : ℝ≥0∞) ^ d) ^ (1 / p.toReal))) *
          eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn B) := by
  let G := fun x => K x (F (f x))
  let m := fun x => vecEuclideanNorm (F (f x))
  have hdom : MemLp m p (volumeOn A) :=
    comp_memLpOn hf hmap hinv hLip hF.memLp_vecEuclideanNorm
  have hF' (i : Fin d) : MemLp (fun x => F (f x) i) p (volumeOn A) :=
    comp_memLpOn hf hmap hinv hLip (hF i)
  have hmeas : AEStronglyMeasurable (fun x => F (f x)) (volumeOn A) :=
    (aemeasurable_pi_iff.2 fun i => (hF' i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hg : AEStronglyMeasurable G (volumeOn A) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hK.prodMk hmeas)
  have hG : GradMemLpOn A p G := by
    intro i
    apply hdom.of_le_mul ((continuous_apply i).comp_aestronglyMeasurable hg)
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact (abs_apply_le_vecEuclideanNorm (G x) i).trans (hbound x hx _)
  refine ⟨hG, ?_⟩
  have hnm : AEStronglyMeasurable (fun x => vecEuclideanNorm (G x)) (volumeOn A) :=
    hG.memLp_vecEuclideanNorm.aestronglyMeasurable
  calc
    _ ≤ ENNReal.ofReal M * eLpNorm m p (volumeOn A) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hnm _ p
      filter_upwards [ae_restrict_mem hA] with x hx
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact hbound x hx _
    _ ≤ ((ENNReal.ofReal M * (((L : ℝ≥0∞) ^ d) ^ (1 / p.toReal))) *
        eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn B)) := by
      have h := eLpNorm_comp_le_of_inverse (p := p) hf hmap hinv hLip
        hF.memLp_vecEuclideanNorm.aestronglyMeasurable
      rw [mul_assoc]
      exact mul_le_mul_right h _

/-- Quantitative transport for the forward-chart weak gradient. -/
theorem pullbackGradient_memLp_and_norm
    {f g : Vec d → Vec d} {L : ℝ≥0} {p : ℝ≥0∞} (hA : IsOpen A)
    (hf : ContDiffOn ℝ 1 f A) (hfm : Measurable f) (hmap : MapsTo f A B)
    (hinv : LeftInvOn g f A) (hLip : LipschitzOnWith L g B)
    {M : ℝ} (hder : ∀ x ∈ A, ‖fderiv ℝ f x‖ ≤ M)
    {F : Vec d → Vec d} (hF : GradMemLpOn B p F) :
    GradMemLpOn A p (pullbackGradient f F) ∧
      eLpNorm (fun x => vecEuclideanNorm (pullbackGradient f F x)) p (volumeOn A) ≤
        (ENNReal.ofReal ((d : ℝ) * (Real.sqrt (d : ℝ) * M)) *
          (((L : ℝ≥0∞) ^ d) ^ (1 / p.toReal))) *
          eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn B) := by
  have hK : AEStronglyMeasurable (fun x => euclideanTranspose (fderiv ℝ f x)) (volumeOn A) :=
    (continuous_euclideanTranspose.comp_continuousOn (hf.continuousOn_fderiv_of_isOpen hA le_rfl))
      |>.aestronglyMeasurable hA.measurableSet
  have hb (x : Vec d) (hx : x ∈ A) (v : Vec d) :
      vecEuclideanNorm (euclideanTranspose (fderiv ℝ f x) v) ≤
        (d : ℝ) * (Real.sqrt (d : ℝ) * M) * vecEuclideanNorm v := by
    refine (norm_transpose_apply_euclidean _ _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hder x hx) (Real.sqrt_nonneg _))
        (Nat.cast_nonneg _)) (vecEuclideanNorm_nonneg _)
  have he : pullbackGradient f F = fun x => euclideanTranspose (fderiv ℝ f x) (F (f x)) := by
    funext x i
    exact (euclideanTranspose_apply _ _ _).symm
  rw [he]
  exact gradMemLpOn_and_norm_of_field_transport hA.measurableSet hfm hmap hinv hLip
    hK hb hF

end IsotropicDrift.Foundations.Clearing
