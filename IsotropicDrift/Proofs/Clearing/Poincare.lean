/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
import IsotropicDrift.Proofs.Clearing.BufferedPairing
import IsotropicDrift.Proofs.Clearing.CurrentNorm
import IsotropicDrift.Proofs.Clearing.MeanZeroDuality
import IsotropicDrift.Proofs.Clearing.ObservationCurrent
import IsotropicDrift.Foundations.HarnackCore.BallTools
import Mathlib.Tactic.Positivity

/-! # The Poincaré inequality off a fixed obstacle -/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Construction

open PDE IsotropicDrift.Foundations

variable {d : ℕ}

private theorem holder_three : (3 : ℝ).HolderConjugate (3 / 2) := by
  rw [Real.holderConjugate_iff_eq_conjExponent (by norm_num)]
  norm_num [Real.conjExponent]

private theorem mean_zero_observation_pairing {d : ℕ} (hd : 0 < d)
    {U E B S : Set (Vec d)} (hU : IsOpen U) (hE : IsOpen E) (hb : Bornology.IsBounded U)
    (hin : Extension.HasLocalInwardDirections E)
    (hB : MeasurableSet B) (hBW : B ⊆ U ∩ E) (hBS : B ⊆ S)
    (hS : IsCompact S) (hSU : S ⊆ U)
    (u : W1pFunction (U ∩ E) (ENNReal.ofReal (3 / 2)))
    {g : Vec d → ℝ} (hg : MemLpOn B 3 g) {G : Vec d → Vec d}
    (hG : GradMemLpOn univ 3 G)
    (hGs : Function.support G ⊆ S ∩ E)
    (hDiv : DeRham.has_divergence G (-(B.indicator g))) :
    |∫ x in B, g x * u x| ≤
      (eLpNorm (fun x => vecEuclideanNorm (G x)) 3 volume).toReal *
        (eLpNorm (fun x => vecEuclideanNorm (u.grad x)) (ENNReal.ofReal (3 / 2))
          (volume.restrict (U ∩ E))).toReal := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  let f := B.indicator g
  let V := U ∩ E
  have hf : MemLp f 3 volume := (memLp_indicator_iff_restrict hB).mpr hg
  have hfV : MemLpOn V 3 f := hf.restrict _
  have hGV : GradMemLpOn V 3 G := fun i => memLpOn_mono (subset_univ _) (hG i)
  have hfSupport : Function.support f ⊆ B := support_indicator_subset
  have hfS : tsupport f ⊆ S := closure_minimal (hfSupport.trans hBS) hS.isClosed
  have hGS : tsupport G ⊆ S := closure_minimal (hGs.trans inter_subset_left) hS.isClosed
  have hzeroG : ∀ᵐ x ∂volume, x ∉ V → G x = 0 := ae_of_all _ fun x hx =>
    Function.notMem_support.mp fun hx' => hx ⟨hSU (hGs hx').1, (hGs hx').2⟩
  have hzerof : ∀ᵐ x ∂volume, x ∉ V → f x = 0 := ae_of_all _ fun x hx =>
    Function.notMem_support.mp fun hx' => hx (hBW (hfSupport hx'))
  have h3 : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
  have hPair := integral_vecDot_grad_eq_of_ambient_negDiv_local_charts hU hE hb hin holder_three
    (hGS.trans hSU) (hfS.trans hSU) (h3.symm ▸ hGV) (h3.symm ▸ hfV) hzeroG hzerof hDiv u
  have hnorm := abs_setIntegral_vecDot_le_conjugate_norms holder_three (h3.symm ▸ hGV) u.gradMemLp
  have hEq : (∫ x in V, f x * u x) = ∫ x in B, g x * u x := by
    have he : (fun x => f x * u x) = B.indicator (fun x => g x * u x) := by
      ext x
      by_cases hx : x ∈ B
      · simp only [f, indicator_of_mem hx]
      · simp only [f, indicator_of_notMem hx, zero_mul]
    rw [he, integral_indicator hB, Measure.restrict_restrict hB, inter_eq_left.mpr hBW]
  rw [hPair, hEq, h3] at hnorm
  refine hnorm.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  have hG' : MemLp (fun x => vecEuclideanNorm (G x)) 3 volume := by
    simpa only [volumeOn, Measure.restrict_univ] using hG.memLp_vecEuclideanNorm
  exact ENNReal.toReal_mono hG'.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- **Proposition `p.clearing`(ii)** (Section 8): the Poincaré inequality off a fixed obstacle, for
every ball (no restriction on `R`), with the dilation `C_0 B` (unnormalized `L^{3/2}` norms). -/
theorem p_clearing_poincare (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (n : ℕ) (Bs : Set (Label d)),
      IsFixedObstacleBalls p n Bs → ∀ (x₀ : PDE.Vec d) (R : ℝ), 0 < R →
      ∀ u : PDE.W1pFunction (eBall x₀ (cZero d * R) \ obstacleSet Bs) (3 / 2),
        ⨅ c : ℝ, eLpNorm (fun x => u x - c) (3 / 2) (volume.restrict (eBall x₀ R \ obstacleSet Bs)) ≤
          ENNReal.ofReal (κ.C * R) *
            vecLpNorm (3 / 2) (eBall x₀ (cZero d * R) \ obstacleSet Bs) u.grad := by
  obtain ⟨κ, C, hC, hCκ, hCurrent⟩ := exists_clearing_observation_current hd
  refine ⟨κ, ?_⟩
  intro p hStand n Bs hBs x₀ R hR
  have hConj : ENNReal.ofReal (3 / 2 : ℝ) = (3 / 2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← hConj]
  intro u
  let E := (obstacleSet Bs)ᶜ
  let U := eBall x₀ (cZero d * R)
  let V := U ∩ E
  let B := euclideanBall x₀ R ∩ E
  have hBall := HarnackCore.eBall_eq_euclideanBall x₀ hR
  have hB : B = eBall x₀ R \ obstacleSet Bs := by rw [hBall]; rfl
  have h3 : ENNReal.ofReal (3 : ℝ) = 3 := by norm_num
  have hE : IsOpen E := isClosed_closure.isOpen_compl
  have hMeas : MeasurableSet B := (isOpen_euclideanBall _ _).measurableSet.inter hE.measurableSet
  have hBfin : volume B < ∞ :=
    (measure_mono inter_subset_left).trans_lt (volume_euclideanBall_ne_top _ hR.le).lt_top
  rw [← hB]
  by_cases hz : volume B = 0
  · exact (iInf_le _ 0).trans (by rw [Measure.restrict_eq_zero.mpr hz, eLpNorm_measure_zero]; exact bot_le)
  have hnB : B.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, measure_empty] at hz
    exact hz rfl
  have hR₁ : 1 ≤ cZero d := by
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hs : 1 ≤ Real.sqrt (d : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd₁
    have hrad : 1 ≤ cRad d := by unfold cRad; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
    unfold cZero
    calc
      (1 : ℝ) ≤ 20 * (1 : ℝ) * 10 ^ 10 * 1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
        (by positivity)) hrad (by norm_num) (by positivity)
  have hRpos : 0 < cZero d * R := mul_pos (zero_lt_one.trans_le hR₁) hR
  have hU : IsOpen U := HarnackCore.isOpen_eBall x₀ hRpos
  have hUb : Bornology.IsBounded U := by
    change Bornology.IsBounded (eBall x₀ (cZero d * R))
    rw [HarnackCore.eBall_eq_euclideanBall _ hRpos]
    exact Metric.isBounded_ball.subset (euclideanBall_subset_supBall hRpos)
  have hBV : B ⊆ V := by
    rintro y ⟨hy, hyE⟩
    exact ⟨((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy).trans_le
      (le_mul_of_one_le_left hR.le hR₁), hyE⟩
  let v : W1pFunction V (ENNReal.ofReal (3 / 2)) := u
  have huB : MemLpOn B (ENNReal.ofReal (3 / 2)) v.toFun := memLpOn_mono hBV v.memLp
  let : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr hBfin.ne
  let v' := huB.aemeasurable.mk v.toFun
  have hvmeas : Measurable v' := huB.aemeasurable.measurable_mk
  have hveq : v.toFun =ᵐ[volumeOn B] v' := huB.aemeasurable.ae_eq_mk
  have hvi : IntegrableOn v' B := (huB.ae_eq hveq).integrable (ENNReal.one_le_ofReal.mpr (by norm_num))
  let D := eLpNorm (fun y => vecEuclideanNorm (v.grad y)) (ENNReal.ofReal (3 / 2)) (volume.restrict V)
  let A := (C * ENNReal.ofReal R).toReal * D.toReal
  obtain ⟨hin, hFlux⟩ := hCurrent p hStand n Bs hBs
  have hPair (g : Vec d → ℝ) (hgm : Measurable g)
      (hgd : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |g x| ≤ L) (hg₀ : MeanZeroOn B g) :
      |∫ x in B, g x * v' x| ≤ A * (eLpNormOn B (ENNReal.ofReal ((3 / 2 : ℝ) /
        ((3 / 2 : ℝ) - 1))) g).toReal := by
    obtain ⟨L, _, hL⟩ := hgd
    have hg : MemLpOn B 3 g := memLp_of_bounded
      (ae_of_all _ fun x => abs_le.mp (hL x)) hgm.aestronglyMeasurable 3
    let f := B.indicator g
    have hf : MemLp f 3 volume := (memLp_indicator_iff_restrict hMeas).mpr hg
    have hf₀ : ∫ y, f y = 0 := (integral_indicator hMeas).trans hg₀
    obtain ⟨S, G, hS, hSU, hBS, hGs, hDiv, hGp, hNorm⟩ :=
      hFlux x₀ R hR hnB f hf hf₀ support_indicator_subset
    have hGs' : Function.support G ⊆ S ∩ E := hGs
    have h := mean_zero_observation_pairing (by omega) hU hE hUb hin hMeas hBV hBS hS hSU v hg hGp hGs' hDiv
    have he : (∫ x in B, g x * v' x) = ∫ x in B, g x * v x :=
      integral_congr_ae (hveq.symm.mono fun _ hx => congrArg (g _ * ·) hx)
    rw [he]
    have hn : (eLpNorm (fun y => vecEuclideanNorm (G y)) 3 volume).toReal ≤
        (C * ENNReal.ofReal R).toReal * (eLpNorm f 3 volume).toReal := by
      rw [← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top)
        hf.eLpNorm_ne_top) hNorm
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hMeas] at hn
    have hs : (3 / 2 : ℝ) / (3 / 2 - 1) = 3 := by norm_num
    rw [hs, h3]
    exact h.trans ((mul_le_mul_of_nonneg_right hn ENNReal.toReal_nonneg).trans_eq (by
      change ((C * ENNReal.ofReal R).toReal * (eLpNorm g 3 (volume.restrict B)).toReal) * D.toReal =
        ((C * ENNReal.ofReal R).toReal * D.toReal) * (eLpNorm g 3 (volume.restrict B)).toReal
      exact mul_right_comm _ _ _))
  have hDual := eLpNorm_sub_average_le_of_meanZero_tests (pos_iff_ne_zero.mpr hz) hBfin
    (s := (3 / 2 : ℝ)) (by norm_num) (show 0 ≤ A from mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    hvmeas hvi hPair
  let a := integralAverage B v'
  refine (iInf_le _ a).trans ?_
  have hLeft : eLpNorm (fun x => u x - a) (ENNReal.ofReal (3 / 2)) (volume.restrict B) =
      eLpNormOn B (ENNReal.ofReal (3 / 2)) (fun x => v' x - a) := by
    exact eLpNorm_congr_ae (hveq.mono fun x hx => congrArg (· - a) hx)
  rw [hLeft]
  refine hDual.trans ?_
  have hDfin : D ≠ ∞ := v.gradMemLp.memLp_vecEuclideanNorm.eLpNorm_ne_top
  have hAr : ENNReal.ofReal (2 * A) = (2 * C) * ENNReal.ofReal R * D := by
    unfold A
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top),
      ENNReal.ofReal_toReal hDfin]
    ac_rfl
  change ENNReal.ofReal (2 * A) ≤ ENNReal.ofReal (κ.C * R) * D
  rw [hAr, ENNReal.ofReal_mul (zero_le_one.trans κ.one_le_C)]
  exact mul_le_mul_left (mul_le_mul_left hCκ _) _

end IsotropicDrift.Construction
