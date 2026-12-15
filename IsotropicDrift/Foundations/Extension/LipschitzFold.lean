/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.Density
import PDEFoundation.Sobolev.Ch4.LipschitzWeak
import PDEFoundation.Sobolev.W1p.Closure
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Sobolev transport by a Lipschitz fold

Section 4 of an earlier version. This is the analytic reflection step: a Lipschitz map with
bounded measure multiplicity transports the value and weak gradient via the
classical chain rule on compact smooth approximants and closure in Lp.
-/

public section

namespace IsotropicDrift.Foundations.Extension

open PDE PDE.Ch4Infra PDE.TraceLane MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {d : ℕ} {V W : Set (Vec d)} {F : Vec d → Vec d}
  {C : ℝ≥0} {q : ℝ≥0∞}

private theorem memLp_comp_fold (hF : Measurable F)
    (hm : Measure.map F (volumeOn W) ≤ (C : ℝ≥0∞) • volumeOn V)
    {g : Vec d → ℝ} (hg : MemLp g q (volumeOn V)) :
    MemLp (g ∘ F) q (volumeOn W) :=
  (hg.of_measure_le_smul ENNReal.coe_ne_top hm).comp_of_map hF.aemeasurable

private theorem eLpNorm_comp_fold_le (hF : Measurable F)
    (hm : Measure.map F (volumeOn W) ≤ (C : ℝ≥0∞) • volumeOn V)
    {g : Vec d → ℝ} (hg : AEStronglyMeasurable g (volumeOn V)) :
    eLpNorm (g ∘ F) q (volumeOn W) ≤
      (C : ℝ≥0∞) ^ (1 / q).toReal * eLpNorm g q (volumeOn V) := by
  have hgc := hg.mono_ac (Measure.absolutelyContinuous_of_le_smul hm)
  rw [← eLpNorm_map_measure hgc hF.aemeasurable]
  exact eLpNorm_le_of_measure_le_smul hm

private noncomputable def foldGradient (F G : Vec d → Vec d) : Vec d → Vec d :=
  fun x i => vecDot (G (F x)) (fderiv ℝ F x (basisVec i))

private theorem norm_fderiv_fold_basis_le {K : ℝ≥0} (hF : LipschitzWith K F)
    (x : Vec d) (i : Fin d) :
    vecEuclideanNorm (fderiv ℝ F x (basisVec i)) ≤ Real.sqrt d * K := by
  have hi : ‖basisVec i‖ = 1 := by simp [basisVec, Pi.norm_single]
  refine (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans ?_
  gcongr
  exact ((fderiv ℝ F x).le_opNorm _).trans (by rw [hi, mul_one]; exact norm_fderiv_le_of_lipschitz ℝ hF)

private theorem foldGradient_measurable (hF : Measurable F)
    (hm : Measure.map F (volumeOn W) ≤ (C : ℝ≥0∞) • volumeOn V)
    {G : Vec d → Vec d} (hG : AEStronglyMeasurable G (volumeOn V)) (i : Fin d) :
    AEStronglyMeasurable (fun x => foldGradient F G x i) (volumeOn W) := by
  have hqmp : Measure.QuasiMeasurePreserving F (volumeOn W) (volumeOn V) :=
    ⟨hF, Measure.absolutelyContinuous_of_le_smul hm⟩
  have hGF := hG.comp_quasiMeasurePreserving hqmp
  have hder : Measurable (fun x => fderiv ℝ F x (basisVec i)) :=
    measurable_fderiv_apply_const ℝ F (basisVec i)
  simp only [foldGradient, vecDot]
  have hs := Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin d)) fun j _ =>
    ((continuous_apply j).comp_aestronglyMeasurable hGF).mul
      (((measurable_pi_apply j).comp hder).aestronglyMeasurable)
  convert hs using 1
  funext x
  simp only [Finset.sum_apply, Pi.mul_apply, Function.comp_apply]

private theorem eLpNorm_foldGradient_le {K : ℝ≥0} (hF : LipschitzWith K F)
    (hm : Measure.map F (volumeOn W) ≤ (C : ℝ≥0∞) • volumeOn V)
    {G : Vec d → Vec d} (hG : AEStronglyMeasurable G (volumeOn V)) (i : Fin d) :
    eLpNorm (fun x => foldGradient F G x i) q (volumeOn W) ≤
      (ENNReal.ofReal (Real.sqrt d * K) * (C : ℝ≥0∞) ^ (1 / q).toReal) *
        eLpNorm (fun x => vecEuclideanNorm (G x)) q (volumeOn V) := by
  have hnorm := continuous_vecEuclideanNorm.comp_aestronglyMeasurable hG
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt d * K) *
        eLpNorm ((fun x => vecEuclideanNorm (G x)) ∘ F) q (volumeOn W) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (foldGradient_measurable hF.continuous.measurable hm hG i) ?_ q
      exact Eventually.of_forall fun x => by
        simp only [Real.norm_eq_abs, foldGradient, Function.comp_apply,
          abs_of_nonneg (vecEuclideanNorm_nonneg (G (F x)))]
        rw [mul_comm (Real.sqrt ↑d * ↑K)]
        exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left (norm_fderiv_fold_basis_le hF x i) (vecEuclideanNorm_nonneg _))
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_right (eLpNorm_comp_fold_le (q := q) hF.continuous.measurable hm hnorm) _

private theorem memLp_foldGradient {K : ℝ≥0} (hF : LipschitzWith K F)
    (hm : Measure.map F (volumeOn W) ≤ (C : ℝ≥0∞) • volumeOn V)
    {G : Vec d → Vec d} (hG : ∀ j, MemLp (fun x => G x j) q (volumeOn V))
    (i : Fin d) :
    MemLp (fun x => foldGradient F G x i) q (volumeOn W) := by
  have hmeas := aestronglyMeasurable_of_coords fun j => (hG j).aestronglyMeasurable
  refine memLp_iff.2 ?_
  apply (eLpNorm_foldGradient_le hF hm hmeas i).trans_lt
  apply ENNReal.mul_lt_top
  · apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top
  · exact (GradMemLpOn.memLp_vecEuclideanNorm hG).eLpNorm_lt_top

private theorem foldGradient_sub (G H : Vec d → Vec d) (x : Vec d) (i : Fin d) :
    foldGradient F (G - H) x i = foldGradient F G x i - foldGradient F H x i := by
  simp only [foldGradient, vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem hasWeakGradientOn_smooth_fold {K : ℝ≥0} (hF : LipschitzWith K F)
    (hW : IsOpen W) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    HasWeakGradientOn W (φ ∘ F) (foldGradient F (classicalGradient φ)) := by
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  have hLip := hL.comp hF
  have hE : EucLip ((L * K : ℝ≥0) : ℝ) (φ ∘ F) :=
    EucLip.of_norm NNReal.zero_le_coe fun x y => by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hLip.dist_le_mul x y
  intro i ψ hψ hψc hψW
  have hw := (hE.hasWeakPartialDerivOn_univ NNReal.zero_le_coe i).restrict hW
    (subset_univ _)
  have heq : (fun x => fderiv ℝ (φ ∘ F) x (basisVec i)) =ᵐ[volumeOn W]
      fun x => foldGradient F (classicalGradient φ) x i := by
    have hd : ∀ᵐ x ∂(volume : Measure (Vec d)), DifferentiableAt ℝ F x :=
      hF.ae_differentiableAt
    filter_upwards [ae_restrict_of_ae hd] with x hx
    rw [fderiv_comp x (hφ.differentiable (by simp) (F x)) hx]
    exact fderiv_apply_eq_vecDot_classicalGradient φ (F x) _
  rw [← integral_congr_ae (heq.mono fun x hx => congrArg (· * ψ x) hx)]
  exact hw ψ hψ hψc hψW

/-- A Lipschitz fold fixing the source domain and of bounded measure multiplicity
gives an extension to its open target. The estimate controls each coordinate
derivative in terms of the Euclidean gradient on the source. -/
theorem exists_w1p_extension_of_lipschitz_fold {n : ℕ} {V W : Set (Vec (n + 1))}
    (hV : IsOpen V) (hb : Bornology.IsBounded V) (hin : HasLocalInwardDirections V)
    (hW : IsOpen W) {F : Vec (n + 1) → Vec (n + 1)} {K C : ℝ≥0}
    (hF : LipschitzWith K F) (hfix : EqOn F id (V ∩ W))
    (hm : Measure.map F (volumeOn W) ≤ (C : ℝ≥0∞) • volumeOn V)
    {p : ℝ} (hp : 1 ≤ p) (u : W1pFunction V (ENNReal.ofReal p)) :
    ∃ v : W1pFunction W (ENNReal.ofReal p),
      v.toFun = u.toFun ∘ F ∧
      (∀ x i, v.grad x i = vecDot (u.grad (F x)) (fderiv ℝ F x (basisVec i))) ∧
      EqOn v.toFun u.toFun (V ∩ W) ∧ EqOn v.grad u.grad (V ∩ W) ∧
      eLpNorm v.toFun (ENNReal.ofReal p) (volumeOn W) ≤
        (C : ℝ≥0∞) ^ (1 / ENNReal.ofReal p).toReal *
          eLpNorm u.toFun (ENNReal.ofReal p) (volumeOn V) ∧
      ∀ i, eLpNorm (fun x => v.grad x i) (ENNReal.ofReal p) (volumeOn W) ≤
        (ENNReal.ofReal (Real.sqrt ((n + 1 : ℕ) : ℝ) * K) *
          (C : ℝ≥0∞) ^ (1 / ENNReal.ofReal p).toReal) *
            eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p) (volumeOn V) := by
  let q := ENNReal.ofReal p
  have hq : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  have hFmeas := hF.continuous.measurable
  let D := (C : ℝ≥0∞) ^ (1 / q).toReal
  let B := ENNReal.ofReal (Real.sqrt ((n + 1 : ℕ) : ℝ) * K) * D
  have hD : D < ⊤ := ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top
  have hB : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD
  have hε (k : ℕ) : 0 < ((k : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
  choose φ hφ hc herr using fun k : ℕ =>
    exists_compact_smooth_approx_of_local_inward_directions hV hb hin hp u (hε k)
  have hφmem (k : ℕ) : MemLp (φ k) q (volumeOn V) :=
    ((hφ k).continuous.memLp_of_hasCompactSupport (hc k)).restrict _
  have hGmem (k : ℕ) : GradMemLpOn V q (classicalGradient (φ k)) := by
    intro i
    exact ((continuous_classicalGradient_apply (hφ k) i).memLp_of_hasCompactSupport
      ((hc k).fderiv_apply (𝕜 := ℝ) (basisVec i))).restrict _
  have huv := memLp_comp_fold hFmeas hm u.memLp
  have hug := memLp_foldGradient hF hm u.gradMemLp
  have hweak : HasWeakGradientOn W (u.toFun ∘ F) (foldGradient F u.grad) := by
    apply HasWeakGradientOn.of_tendsto_eLpNorm huv hug
      (fun k => memLp_comp_fold hFmeas hm (hφmem k))
      (fun k => memLp_foldGradient hF hm (hGmem k))
      (fun k => hasWeakGradientOn_smooth_fold hF hW (hφ k) (hc k))
    · have ht := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hD.ne)
      rw [mul_zero] at ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
        (fun k => ?_)
      change eLpNorm ((φ k - u.toFun) ∘ F) q (volumeOn W) ≤ D * _
      have h := eLpNorm_comp_fold_le (q := q) hFmeas hm ((hφmem k).sub u.memLp).aestronglyMeasurable
      refine h.trans (mul_le_mul_right ?_ D)
      exact (le_self_add).trans (herr k).le
    · intro i
      have ht := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hB.ne)
      rw [mul_zero] at ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
        (fun k => ?_)
      simp_rw [← foldGradient_sub]
      have hmeas := aestronglyMeasurable_of_coords fun j =>
        ((hGmem k j).sub (u.gradMemLp j)).aestronglyMeasurable
      refine (eLpNorm_foldGradient_le (q := q) hF hm hmeas i).trans (mul_le_mul_right ?_ B)
      exact (le_add_self).trans (herr k).le
  refine ⟨⟨u.toFun ∘ F, foldGradient F u.grad, huv, hug, hweak⟩, rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact congrArg u.toFun (hfix hx)
  · intro x hx
    have hev : F =ᶠ[𝓝 x] id :=
      eventually_of_mem ((hV.inter hW).mem_nhds hx) fun y hy => hfix hy
    have hd := hev.fderiv_eq (𝕜 := ℝ)
    funext i
    change vecDot (u.grad (F x)) (fderiv ℝ F x (basisVec i)) = u.grad x i
    rw [show F x = x from hfix hx, hd, fderiv_id, ContinuousLinearMap.id_apply,
      vecDot_basisVec_right]
  · exact eLpNorm_comp_fold_le hFmeas hm u.memLp.aestronglyMeasurable
  · exact eLpNorm_foldGradient_le (q := q) hF hm
      (aestronglyMeasurable_of_coords fun j => (u.gradMemLp j).aestronglyMeasurable)

end IsotropicDrift.Foundations.Extension
