/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.NeumannGradientEstimate
public import IsotropicDrift.Foundations.Bogovskii.GradientProjectionL2
import PDEFoundation.PDE.DGNM.Scaling
import PDEFoundation.Sobolev.H1.CoefficientGradientAction

/-!
# Scale-invariant higher-exponent Neumann gradient projection

For the Bogovskiĭ operators and Section 9 of an earlier version. The Hilbert projection is the unique
unrestricted weak gradient. The collar estimate bounds that same
projection in the higher exponent.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem eLpNorm_native_of_hilbertLp {d : ℕ} {U : Set (Vec d)} {p q : ℝ≥0∞}
    (F : HilbertVectorLp U p) :
    eLpNorm (fun x => vecEuclideanNorm (F x).toVec) q (volumeOn U) = eLpNorm F q (volumeOn U) := by
  simp_rw [← HilbertVec.norm_eq_vecEuclideanNorm]
  exact eLpNorm_norm F (Lp.aestronglyMeasurable F)

private theorem grad_norm_low_le {d : ℕ} {U : Set (Vec d)}
    (u : H1Function U) (P : HilbertVectorLp U 2)
    (hP : h1GradientCLM u.toW1pFunction.toW1pGraph = P) :
    (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn U)).toReal = ‖P‖ := by
  have he := u.toW1pFunction.coeFn_toW1pGraph_snd
  rw [← h1GradientCLM_apply, hP] at he
  have h := he.mono fun x hx => congrArg (fun z : HilbertVec d => vecEuclideanNorm z.toVec) hx
  change (fun x => vecEuclideanNorm (P x).toVec) =ᵐ[volumeOn U] (fun x =>
    vecEuclideanNorm ((u.grad x).toHilbertVec.toVec)) at h
  simp only [HilbertVec.toVec_toHilbertVec] at h
  rw [← eLpNorm_congr_ae h, eLpNorm_native_of_hilbertLp, Lp.norm_def]

/-- The (L^2) Neumann gradient of (L^q) data on the unit ball
has an (L^q) bound, uniform over all inputs. -/
theorem exists_ballGradientProjection_unitLp_bound {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 2 ≤ q) :
    let U := euclideanBall (0 : Vec d) 1
    let p := ENNReal.ofReal q
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {F : Vec d → Vec d},
      MemLp (fun x => vecEuclideanNorm (F x)) p (volumeOn U) →
      (∀ i : Fin d, AEStronglyMeasurable (fun x => F x i) (volumeOn U)) →
      ∃ u : H1Function U, MeanZeroOn U u ∧
        (∀ ψ : H1Function U, (∫ x in U, vecDot (u.grad x) (ψ.grad x)) =
          ∫ x in U, vecDot (F x) (ψ.grad x)) ∧
        MemLp (fun x => vecEuclideanNorm (u.grad x)) p (volumeOn U) ∧
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) p (volumeOn U) ≤
          C * eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn U) := by
  let U := euclideanBall (0 : Vec d) 1
  let p := ENNReal.ofReal q
  let : IsFiniteMeasure (volumeOn U) :=
    (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).isFiniteMeasure_volumeOn
  have h₂ : (2 : ℝ≥0∞) ≤ p := by
    simpa only [ENNReal.ofReal_ofNat] using (ENNReal.ofReal_le_ofReal hq)
  let B := volumeOn U univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hbexp : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]
    rw [ENNReal.toReal_ofNat]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hq)
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hbexp (measure_ne_top _ _)
  obtain ⟨K, hK, hsolve⟩ := exists_neumannGradient_unitBall_bound hd hq
  let C := K * (B.toReal + 1)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  intro F hF hFm
  have hF₂norm : MemLp (fun x => vecEuclideanNorm (F x)) 2 (volumeOn U) := hF.mono_exponent h₂
  have hF₂ : MemVectorL2On U F := fun i => hF₂norm.mono (hFm i) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact abs_apply_le_vecEuclideanNorm _ _)
  let F₂ := hF₂.toHilbertVectorLp
  let P := ballGradientProjectionL2 (0 : Vec d) one_pos F₂
  obtain ⟨u, hu, huP⟩ := exists_h1_gradient_ballGradientProjectionL2 (0 : Vec d) one_pos F₂
  have hP : (fun x => (P x).toVec) =ᵐ[volumeOn U] u.grad := by
    have h := u.toW1pFunction.coeFn_toW1pGraph_snd
    rw [← h1GradientCLM_apply, huP] at h
    exact h.mono fun x hx => by
      change (P x).toVec = _
      change P x = _ at hx
      rw [hx]
      simp only [toHilbertVecField, HilbertVec.toVec_toHilbertVec, H1Function.toW1pFunction_grad]
  have hN (ψ : H1Function U) :
      (∫ x in U, vecDot (u.grad x) (ψ.grad x)) = ∫ x in U, vecDot (F x) (ψ.grad x) := by
    rw [← setIntegral_vecDot_ballGradientProjectionL2 (0 : Vec d) one_pos hF₂ ψ]
    apply integral_congr_ae
    filter_upwards [hP] with x hx
    rw [hx]
  obtain ⟨hg, hgb⟩ := hsolve u hF₂ hF hN
  have hF₂N : ‖F₂‖ = (eLpNorm (fun x => vecEuclideanNorm (F x)) 2 (volumeOn U)).toReal := by
    rw [Lp.norm_def, ← eLpNorm_native_of_hilbertLp F₂]
    have h := hF₂.coeFn_toHilbertVectorLp
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    filter_upwards [h] with x hx
    rw [hx]
    simp only [toHilbertVecField, HilbertVec.toVec_toHilbertVec]
  have hL₂ := (grad_norm_low_le u P huP).le.trans
    ((norm_ballGradientProjectionL2_le (0 : Vec d) one_pos F₂).trans hF₂N.le)
  have hCompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h₂ hF.aestronglyMeasurable
  have hf := ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hB) hCompare
  rw [ENNReal.toReal_mul] at hf
  refine ⟨u, hu, hN, hg, ?_⟩
  apply (ENNReal.toReal_le_toReal hg.eLpNorm_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.eLpNorm_ne_top)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  let Z := (eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn U)).toReal
  calc
    _ ≤ K * ((Z * B.toReal) + Z) := hgb.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (hL₂.trans hf) _) hK)
    _ = _ := by dsimp only [C, Z]; ring

end IsotropicDrift.Foundations.Bogovskii
