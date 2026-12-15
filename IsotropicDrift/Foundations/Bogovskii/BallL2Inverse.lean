/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.ConvexL2Inverse
public import IsotropicDrift.Foundations.Bogovskii.ZeroBoundaryScale
import PDEFoundation.Sobolev.H1.ZeroBoundaryRepresentative
import IsotropicDrift.Foundations.Bogovskii.H10GraphBound

/-!
# Scale-invariant (L^2) divergence inverse on a round ball

The unit ball operator is transported by a positive dilation and a
translation. The factor in the gradient seminorm and in the source
seminorm is the same, so the estimate is uniform in centre and radius.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal Pointwise

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem unitBall_solve {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {F : Vec d → ℝ}, MemLp F 2 (volumeOn (euclideanBall (0 : Vec d) 1)) →
        (∫ x in euclideanBall (0 : Vec d) 1, F x) = 0 →
        ∃ w : Fin d → H10Function (euclideanBall (0 : Vec d) 1),
          (∀ᵐ x ∂volumeOn (euclideanBall (0 : Vec d) 1), ∑ i, (w i).grad x i = F x) ∧
          ∀ i j, (eLpNorm (fun x => (w i).grad x j) 2
              (volumeOn (euclideanBall (0 : Vec d) 1))).toReal ≤
            C * (eLpNorm F 2 (volumeOn (euclideanBall (0 : Vec d) 1))).toReal := by
  let U := euclideanBall (0 : Vec d) 1
  let hU := isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos
  have hUn : U.Nonempty := ⟨0, by
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1)).2
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    norm_num⟩
  obtain ⟨θ, _, C, T, hC, hT⟩ := exists_bogovskiiCLM_convex_L2 hd hU hUn
    (hasEuclideanDiameterLE_euclideanBall (0 : Vec d) one_pos) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro F hF hFzero
  let f := hF.toLp F
  have hfzero : (∫ x in U, f x) = 0 :=
    (integral_congr_ae hF.coeFn_toLp).trans hFzero
  have hdiv : w10pDivergenceCLM 2 hU.isOpen (T f) = f := by rw [(hT f).1, hfzero, zero_smul, sub_zero]
  choose w hw using fun i => (T f i).exists_toH10Function hU.isOpen
  have hw' : (fun i => (w i).toH10Graph hU.isOpen) = T f := funext hw
  refine ⟨w, ?_, ?_⟩
  · have ht := coeFn_w10pDivergenceCLM_h10 hU.isOpen w
    rw [hw', hdiv] at ht
    exact ht.symm.trans hF.coeFn_toLp
  · intro i j
    have hnorm : ‖f‖ = (eLpNorm F 2 (volumeOn U)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae hF.coeFn_toLp]
    refine (grad_coord_eLpNorm_toReal_le_h10Graph hU.isOpen (w i) j).trans ?_
    rw [hw i, ← hnorm]
    exact (norm_le_pi_norm (T f) i).trans ((hT f).2)

/-- Every mean-zero scalar (L^2) function on a round ball admits a
positive weak divergence inverse with zero trace. Each derivative
coordinate has an (L^2) bound by a constant depending only on
dimension. The equivalent Euclidean matrix estimate follows by summing
over the two finite coordinate indices. -/
theorem exists_ball_bogovskii_L2 {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      ∀ {F : Vec d → ℝ}, MemLp F 2 (volumeOn (euclideanBall c R)) →
        (∫ x in euclideanBall c R, F x) = 0 →
        ∃ w : Fin d → H10Function (euclideanBall c R),
          (∀ᵐ x ∂volumeOn (euclideanBall c R), ∑ i, (w i).grad x i = F x) ∧
          (∀ i j, (eLpNorm (fun x => (w i).grad x j) 2 (volumeOn (euclideanBall c R))).toReal ≤
            C * (eLpNorm F 2 (volumeOn (euclideanBall c R))).toReal) ∧
          ∀ {φ : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            (∫ x, vecDot ((euclideanBall c R).indicator (fun y i => w i y) x)
              (classicalGradient φ x)) = -(∫ x in euclideanBall c R, F x * φ x) := by
  obtain ⟨C, hC, hsolve⟩ := unitBall_solve hd
  refine ⟨C, hC, ?_⟩
  intro c R hR F hF hmean
  let U := euclideanBall (0 : Vec d) 1
  let V := translateSet c (R • U)
  have hV : V = euclideanBall c R := by
    dsimp only [V, U]
    rw [DGNM.translateSet_smul_euclideanBall c hR, mul_one]
  have hF' : MemLp F 2 (volumeOn V) := by rwa [hV]
  let E := DGNM.affineScale c hR.ne'
  let F₀ : Vec d → ℝ := fun y => F (R • y + c)
  have hmap : MemLp F 2 (Measure.map (fun y => R • y + c) (volumeOn U)) := by
    rw [DGNM.map_affineScale_volumeOn c hR U]
    exact hF'.smul_measure ENNReal.ofReal_ne_top
  have hF₀ : MemLp F₀ 2 (volumeOn U) := hmap.comp_of_map E.measurable.aemeasurable
  have hm₀ : (∫ y in U, F₀ y) = 0 := by
    dsimp only [F₀]
    rw [DGNM.setIntegral_comp_affineScale c hR]
    change (R ^ d)⁻¹ * (∫ x in V, F x) = 0
    rw [hV, hmean, mul_zero]
  obtain ⟨w, hw, hbound⟩ := hsolve hF₀ hm₀
  let v (i : Fin d) := affineH10 (w i) c hR
  let A := ENNReal.ofReal ((R ^ d)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hA : 0 < A.toReal := by
    apply ENNReal.toReal_pos
    · exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR d)))
        ENNReal.ofReal_ne_top).ne'
    · exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hcancel (y : Vec d) : R⁻¹ • (R • y + c - c) = y := by
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hdiv : ∀ᵐ x ∂volumeOn V, ∑ i, (v i).grad x i = F x := by
    apply (DGNM.ae_comp_affineScale_iff c hR (V := U)).mp
    filter_upwards [hw] with y hy
    simpa only [v, affineH10_grad, hcancel, F₀] using hy
  have hgrad (i j : Fin d) : (eLpNorm (fun x => (v i).grad x j) 2 (volumeOn V)).toReal ≤
      C * (eLpNorm F 2 (volumeOn V)).toReal := by
    have hEq : eLpNorm (fun x => (w i).grad x j) 2 (volumeOn U) =
        A * eLpNorm (fun x => (v i).grad x j) 2 (volumeOn V) := by
      have ht := DGNM.eLpNorm_comp_affineScale c hR U (fun x => (v i).grad x j) 2
      have he : (fun y => (v i).grad (R • y + c) j) = fun y => (w i).grad y j := by
        funext y
        simp only [v, affineH10_grad, hcancel]
      rw [he] at ht
      exact ht
    have hc := hbound i j
    have hFscale : eLpNorm F₀ 2 (volumeOn U) = A * eLpNorm F 2 (volumeOn V) :=
      DGNM.eLpNorm_comp_affineScale c hR U F 2
    rw [hEq, hFscale, ENNReal.toReal_mul, ENNReal.toReal_mul] at hc
    apply (mul_le_mul_iff_right₀ hA).mp
    simpa only [A, mul_left_comm] using hc
  have hvopen : IsOpen V := hV ▸ (isOpenBoundedConvexDomain_euclideanBall c hR).isOpen
  have hweak {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
      (∫ x, vecDot (V.indicator (fun y i => v i y) x) (classicalGradient φ x)) =
        -(∫ x in V, F x * φ x) := by
    rw [integral_vecDot_indicator_classicalGradient_eq_neg_integral_divergence hvopen v hφ hφc]
    congr 1
    apply integral_congr_ae
    filter_upwards [(coeFn_w10pDivergenceCLM_h10 hvopen v).trans hdiv] with x hx
    rw [hx]
  have hresult : ∃ v : Fin d → H10Function V,
      (∀ᵐ x ∂volumeOn V, ∑ i, (v i).grad x i = F x) ∧
      (∀ i j, (eLpNorm (fun x => (v i).grad x j) 2 (volumeOn V)).toReal ≤
        C * (eLpNorm F 2 (volumeOn V)).toReal) ∧
      ∀ {φ : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, vecDot (V.indicator (fun y i => v i y) x) (classicalGradient φ x)) =
          -(∫ x in V, F x * φ x) := ⟨v, hdiv, hgrad, @hweak⟩
  rwa [hV] at hresult

end IsotropicDrift.Foundations.Bogovskii
