/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.HarnackCore.BallTools
public import IsotropicDrift.Foundations.HarnackCore.CutoffPowerEnergy
public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import IsotropicDrift.Foundations.HarnackCore.CappedStep
import IsotropicDrift.Foundations.HarnackCore.CutoffMoments
import IsotropicDrift.Foundations.HarnackCore.Cutoffs
import IsotropicDrift.Foundations.HarnackCore.DriftBudgets
import IsotropicDrift.Foundations.HarnackCore.LogControl
import IsotropicDrift.Foundations.HarnackCore.LogEnergy
import IsotropicDrift.Foundations.HarnackCore.RegularizedComparison
import IsotropicDrift.Foundations.HarnackCore.SublevelMeasures
import IsotropicDrift.Foundations.HarnackCore.Uncap
import IsotropicDrift.Foundations.Truncation.CoefficientBounds

/-!
# Comparison for a strictly positive regularization

Steps 2–6 of Section 9, on the compactly contained
equation ball of radius 1.9, with the Step 1 estimates as inputs.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.HarnackCore

open HarnackTools RoughDrift Truncation

/-- The strictly positive regularization obeys the comparison at
Section 9. Both exterior constants are fixed before the data. -/
theorem exists_shifted_comparison {d : ℕ} (hd : 3 ≤ d) {CS CP : ℝ} (hCS : 0 ≤ CS) (hCP : 0 ≤ CP) :
    ∃ C : ℝ, 0 ≤ C ∧
    let U := eBall (0 : Vec d) 1.9
    let G := euclideanBall (0 : Vec d) 1.25
    let B := euclideanBall (0 : Vec d) 1
    let S := eBall (0 : Vec d) (1 / 2)
    ∀ {E F : Set (Vec d)}, MeasurableSet E → E ⊆ U → F ⊆ U →
      volume.real S / 2 ≤ volume.real (S ∩ E) →
      (∀ f : H10Function U, HasCompactSupport f.toFun → tsupport f.toFun ⊆ U →
        eLpNorm f.toFun (PDE.sobolevTwoStar d) (volume.restrict (U ∩ E)) ≤
          ENNReal.ofReal CS * euclideanFieldELpNormOn F 2 f.grad) →
      (∀ v : H1Function G, ∃ m : ℝ,
        (∫ x in B ∩ E, |v.toFun x - m|) ≤ CP *
          (euclideanFieldELpNormOn (G ∩ F) 2 v.grad).toReal) →
    ∀ (ψ : Vec d → ℝ), EucLip 1 ψ →
      (∀ (g : ℝ → ℝ) (K : NNReal), LipschitzWith K g →
        ∀ᵐ x ∂volume.restrict U, x ∉ E → classicalGradient (g ∘ ψ) x = 0) →
      (∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 / 3 → eBall (0 : Vec d) σ ⊆ {x | ψ x < σ}) →
      {x | ψ x ≤ 2 / 3} ⊆ eBall (0 : Vec d) 0.9 →
      {x | ψ x ≤ 1.42} ⊆ eBall (0 : Vec d) 1.87 →
    ∀ (u : H1Function U) (A : Vec d → Mat d) (b : Vec d → Vec d),
      AEMeasurable A (volume.restrict U) → MemDriftLpOn U b →
    ∀ {a lam M : ℝ}, 0 < a → 0 < lam → lam ≤ 1 → 0 ≤ M →
      (∀ᵐ x ∂volume.restrict U, a < u.toFun x) →
      (∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
        lam * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v)) →
      (∀ᵐ x ∂volume.restrict F, ∀ v : Vec d,
        1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v)) →
      (∀ᵐ x ∂volume.restrict U, x ∈ E →
        (∀ v : Vec d, 1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v)) ∧
        (∀ v : Vec d, vecEuclideanNorm (matVecMul (A x) v) ≤ 2 * vecEuclideanNorm v)) →
      (∀ᵐ x ∂volume.restrict U, ∀ v : Vec d,
        vecEuclideanNorm (matVecMul (A x) v) ≤ M * vecEuclideanNorm v) →
      MemVectorL2On U (fun x => matVecMul (A x).transpose (u.grad x) + u.toFun x • b x) →
      (∀ φ : WeakTestFunction U,
        ∫ x in U, vecDot (matVecMul (A x).transpose (u.grad x) + u.toFun x • b x) (φ.grad x) = 0) →
    ∀ {ηE ηI : ℝ}, 0 ≤ ηE → 0 ≤ ηI →
      eLpNorm (fun x => fluxMagnitude (A x) (b x)) (driftExponent d) (volume.restrict (U ∩ E)) ≤
        ENNReal.ofReal ηE →
      eLpNorm (fun x => fluxMagnitude (A x) (b x)) (driftExponent d) (volume.restrict (U ∩ Eᶜ)) ≤
        ENNReal.ofReal (lam ^ ((1 + harnackKappa d) / 4) * ηI) →
      ∀ᵐ x ∂volume.restrict S, ∀ᵐ y ∂volume.restrict S,
        Real.log (u.toFun x) - Real.log (u.toFun y) ≤ C * (1 + ηE + ηI) := by
  let U := eBall (0 : Vec d) 1.9
  let G := euclideanBall (0 : Vec d) 1.25
  let B := euclideanBall (0 : Vec d) 1
  let S := eBall (0 : Vec d) (1 / 2)
  have hU : IsOpen U := isOpen_eBall _ (by norm_num)
  have hUfin : volume U ≠ ⊤ := volume_eBall_ne_top _ (by norm_num)
  have hS : MeasurableSet S := (isOpen_eBall _ (by norm_num)).measurableSet
  have hSU : S ⊆ U := eBall_mono_radius _ (by norm_num)
  have hSB : S ⊆ B := by
    change S ⊆ euclideanBall (0 : Vec d) 1
    rw [← eBall_eq_euclideanBall (0 : Vec d) zero_lt_one]
    exact eBall_mono_radius _ (by norm_num)
  have hGU : G ⊆ U := by
    change euclideanBall (0 : Vec d) 1.25 ⊆ U
    rw [← eBall_eq_euclideanBall (0 : Vec d) (by norm_num : (0 : ℝ) < 1.25)]
    exact eBall_mono_radius _ (by norm_num)
  have hBU : B ⊆ U := euclideanBall_mono (by norm_num) (by norm_num) |>.trans hGU
  let c := volume.real S / 2
  have hc : 0 < c :=
    div_pos (ENNReal.toReal_pos (volume_eBall_pos (0 : Vec d) (by norm_num)).ne'
      (volume_eBall_ne_top _ (by norm_num))) (by norm_num)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let κ := harnackKappa d
  have hκ : 1 < κ := harnackKappa_gt_one (by linarith only [hd'])
  have hκ₂ : κ ≤ 2 := harnackKappa_le_two hd'
  obtain ⟨Crec, hCrec, hcap⟩ := exists_capped_recurrence hd hUfin hCS
  let w := (volume U ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (driftExponent d).toReal)).toReal
  let K := 16 * Real.sqrt (36 * volume.real U + w ^ 2)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨Cl, hCl, hmoment⟩ := exists_log_moment_from_energy hd hCP hK
  obtain ⟨C, hC, hcomp⟩ := comparison_of_recurrence (Cl := Cl / c) (c₂ := volume.real U) hκ hκ₂ hCrec hc
  refine ⟨C, hC, ?_⟩
  intro _U _G _B _S E F hE hEU hFU hmass hSob hP ψ hψ hψg hBall hShort hLog u A b hA hb
    a lam M ha hlam hlam₁ hM hlow hEll hExtEll hExtE hAbnd hflux hsol ηE ηI hηE hηI hBE hBI
  let μ := weightedMeasure U E lam
  let V (σ : ℝ) := {x | ψ x < σ}
  let Θ := 1 + ηE + ηI
  have hΘ₁ : 1 ≤ Θ := by dsimp only [Θ]; linarith only [hηE, hηI]
  have hΘ : 0 ≤ Θ := zero_le_one.trans hΘ₁
  have hμU := (weightedMeasure_le_and_ge U hE hlam hlam₁ hd).2
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUfin
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμU
  have hVm (σ : ℝ) : MeasurableSet (V σ) :=
    (isOpen_lt (hψ.continuous zero_le_one) continuous_const).measurableSet
  have hVmono (σ σ' : ℝ) (hh : σ ≤ σ') : V σ ⊆ V σ' := fun _ hx => lt_of_lt_of_le hx hh
  have hVU (σ : ℝ) (hσ : σ ≤ 2 / 3) : V σ ⊆ U := by
    intro x hx
    exact eBall_mono_radius _ (by norm_num : (0.9 : ℝ) ≤ 1.9)
      (hShort ((show ψ x < σ from hx).le.trans hσ))
  have hVB (σ : ℝ) (hσ : σ ≤ 2 / 3) : V σ ⊆ B := by
    change V σ ⊆ euclideanBall (0 : Vec d) 1
    rw [← eBall_eq_euclideanBall (0 : Vec d) zero_lt_one]
    exact (fun x hx => eBall_mono_radius _ (by norm_num : (0.9 : ℝ) ≤ 1)
      (hShort ((show ψ x < σ from hx).le.trans hσ)))
  have hSV : S ⊆ V (1 / 2) := hBall _ le_rfl (by norm_num)
  have hvol (σ : ℝ) (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 2 / 3) :
      c ≤ μ.real (V σ) ∧ μ.real (V σ) ≤ volume.real U :=
    weighted_sublevel_volume hd hE (hSV.trans (hVmono _ _ hσ)) hEU
      (hVm σ) hUfin hlam hlam₁ hmass
  have hext (ξ : Vec d → ℝ) (hg : ∀ᵐ x ∂volume.restrict U, x ∉ E → classicalGradient ξ x = 0) :
      ∀ᵐ x ∂volume.restrict U, classicalGradient ξ x ≠ 0 →
        (∀ v : Vec d, 1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v)) ∧
        (∀ v : Vec d, vecEuclideanNorm (matVecMul (A x) v) ≤ 2 * vecEuclideanNorm v) := by
    filter_upwards [hg, hExtE] with x hx he hn
    exact he (by by_contra h; exact hn (hx h))
  let r (t σ σ' : ℝ) :=
    Crec * ((1 + harnackBigM t) / (σ' - σ) ^ 2 + (harnackBigM t * ηE ^ 2) ^ 3 +
      (harnackBigM t * ηI ^ 2) ^ 2)
  have hrec : ∀ σ σ' t : ℝ, 1 / 2 ≤ σ → σ < σ' → σ' ≤ 2 / 3 → t ≠ 0 → t ≠ 1 →
      (∫⁻ x in V σ, ENNReal.ofReal (u.toFun x ^ (κ * t)) ∂μ) ^ (1 / κ) ≤
        ENNReal.ofReal (r t σ σ') * ∫⁻ x in V σ', ENNReal.ofReal (u.toFun x ^ t) ∂μ := by
    intro σ σ' t hσ hgap hσ' ht₀ ht₁
    have hh := (u.memL2.mono_measure hμU)
    have hp : 0 < r t σ σ' := by
      dsimp only [r]
      have : 0 ≤ harnackBigM t := by unfold harnackBigM; positivity
      have := sub_pos.mpr hgap
      have := zero_lt_one.trans_le hCrec
      positivity
    have hfin : (∫⁻ x in V σ', ENNReal.ofReal (u.toFun x ^ 2) ∂μ) ≠ ⊤ := by
      rw [← ofReal_sq_toReal_eLpNorm_two (hh.restrict (V σ'))]
      exact ENNReal.ofReal_ne_top
    apply power_recurrence_of_tests ha ht₁ (zero_lt_one.trans hκ)
      (hh.restrict (V σ)).aemeasurable (hh.restrict (V σ')).aemeasurable
      (ae_mono (Measure.restrict_le_self.trans hμU) (hlow.mono fun _ hx => hx.le))
      (ae_mono (Measure.restrict_le_self.trans hμU) (hlow.mono fun _ hx => hx.le))
      hfin (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    intro N hN
    obtain ⟨hL, hξc, hξU, hξone, hξzero⟩ := power_ramp hψ hgap hσ' hShort
    let ξ := ramp σ σ' ∘ ψ
    have hξg := hψg (ramp σ σ') _ (lipschitzWith_ramp σ σ' hgap)
    exact hcap hU hE hFU le_rfl hSob u hA hb hlam hlam₁ hM hEll hExtEll hAbnd hflux hsol
      ha hN hlow ht₀ ht₁ hηE hηI hBE hBI (hVm _) (hVm _) (hVU σ (hgap.le.trans hσ')) (hVU σ' hσ')
      (sub_pos.mpr hgap) hL
      (fun x => ⟨ramp_nonneg σ σ' (ψ x) hgap, ramp_le_one σ σ' (ψ x)⟩)
      hξc (hξU.trans (eBall_mono_radius _ (by norm_num))) hξone hξzero hξg (hext ξ hξg)
  have hlogBound :
      ∃ m : ℝ, (⨍ x in V (2 / 3), |Real.log (u.toFun x) - m| ∂μ) ≤ (Cl / c) * Θ := by
    let ζ := ramp 1.25 1.42 ∘ ψ
    have hζg := hψg (ramp 1.25 1.42) _ (lipschitzWith_ramp 1.25 1.42 (by norm_num))
    obtain ⟨hL, hζc, hζU, hone⟩ := log_ramp hψ (hBall _ (by norm_num) le_rfl) hLog
    have hζb (x : Vec d) : |ζ x| ≤ 1 := by
      change |ramp 1.25 1.42 (ψ x)| ≤ 1
      rw [abs_of_nonneg (ramp_nonneg _ _ _ (by norm_num))]
      exact ramp_le_one _ _ _
    have hgb := memLp_fluxMagnitude hlam hA hb.1 hb.2 hEll
    have hpower : lam ^ ((1 + κ) / 4) ≤ 1 :=
      Real.rpow_le_one hlam.le hlam₁ (by linarith only [hκ])
    have hBI' := hBI.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hηI hpower))
    obtain ⟨hg₂, hgb₂⟩ := drift_two_sq_le hd hE hUfin hgb hηE hηI hBE hBI'
    rw [eBall_eq_euclideanBall (0 : Vec d) (by norm_num : (0 : ℝ) < 1.25)] at hone
    obtain ⟨l, hl, henergy⟩ := exists_log_energy_le hU hUfin (isOpen_euclideanBall _ _).measurableSet
      hGU u hA hb.1.aemeasurable hg₂ hlam hM hEll hAbnd hflux hsol ha hlow hL (by norm_num) hζb
      hζc (hζU.trans (eBall_mono_radius _ (by norm_num))) hone (hext ζ hζg)
    have hek :
        256 * ((6 : ℝ) ^ 2 * volume.real U +
          (eLpNorm (fun x => fluxMagnitude (A x) (b x)) 2 (volume.restrict U)).toReal ^ 2) ≤
          (K * Θ) ^ 2 := by
      rw [show (6 : ℝ) ^ 2 = 36 by norm_num, show (K * Θ) ^ 2 =
        256 * (36 * volume.real U + w ^ 2) * Θ ^ 2 by
          dsimp only [K]
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring]
      have h0 : 0 ≤ volume.real U := measureReal_nonneg
      have hsum : ηE + ηI ≤ Θ := by dsimp only [Θ]; linarith only
      have hsum₂ := pow_le_pow_left₀ (add_nonneg hηE hηI) hsum 2
      have hs := pow_le_pow_left₀ zero_le_one hΘ₁ 2
      have hv : 36 * volume.real U ≤ 36 * volume.real U * Θ ^ 2 := by
        apply le_mul_of_one_le_right (by positivity)
        simpa only [one_pow] using hs
      have hww := mul_le_mul_of_nonneg_left hsum₂ (sq_nonneg w)
      have hh := add_le_add hv (hgb₂.trans hww)
      calc
        _ ≤ 256 * (36 * volume.real U * Θ ^ 2 + w ^ 2 * Θ ^ 2) := by gcongr
        _ = _ := by ring
    have hmassB := hmass.trans (ENNReal.toReal_mono
      (ne_top_of_le_ne_top hUfin (measure_mono (inter_subset_left.trans hBU)))
      (measure_mono (inter_subset_inter_left E hSB)))
    have hmassB' : (volume.real (euclideanBall (0 : Vec d) (1 / 2))) / 2 ≤ volume.real (B ∩ E) := by
      rw [← eBall_eq_euclideanBall (0 : Vec d) (by norm_num : (0 : ℝ) < 1 / 2)]
      exact hmassB
    obtain ⟨m, hm⟩ := hmoment hGU hE hmassB' hP l A hA hlam hlam₁ hM hΘ hEll
      (ae_mono (Measure.restrict_mono_set _ inter_subset_right) hExtEll) hAbnd (henergy.trans hek)
    have hli : IntegrableOn (fun x => |l.toFun x - m|) B μ :=
      (((l.memL2.integrable (by norm_num)).mono_measure hμU).sub (integrable_const m)).abs.integrableOn
    have hmean := log_mean_le_of_integral (hVB _ le_rfl) hli (fun _ => abs_nonneg _) hc
      (hvol _ (by norm_num) le_rfl).1 hCl hΘ hm
    refine ⟨m, ?_⟩
    have hle : (fun x => |Real.log (u.toFun x) - m|) =ᵐ[μ.restrict (V (2 / 3))]
        (fun x => |l.toFun x - m|) := by
      have hν : μ.restrict (V (2 / 3)) ≤ volume.restrict U := Measure.restrict_le_self.trans hμU
      filter_upwards [ae_mono hν hl] with x hx
      rw [hx]
    rw [setAverage_eq, integral_congr_ae hle, ← setAverage_eq]
    exact hmean
  have hum := (u.memL2.mono_measure hμU).aemeasurable
  let v := fun x => max (hum.mk u.toFun x) a
  have hv : Measurable v := hum.measurable_mk.max measurable_const
  have hvp : ∀ x, 0 < v x := fun _ => ha.trans_le (le_max_right _ _)
  have hvu : v =ᵐ[μ] u.toFun := by
    filter_upwards [hum.ae_eq_mk, ae_mono hμU hlow] with x hx hl
    change max (hum.mk u.toFun x) a = u.toFun x
    rw [← hx, max_eq_left hl.le]
  have hvInt : IntegrableOn v (V (2 / 3)) μ :=
    ((u.memL2.integrable (by norm_num)).mono_measure hμU).congr hvu.symm |>.integrableOn
  have hrec_v : ∀ σ σ' t : ℝ, 1 / 2 ≤ σ → σ < σ' → σ' ≤ 2 / 3 → t ≠ 0 → t ≠ 1 →
      (∫⁻ x in V σ, ENNReal.ofReal (v x ^ (κ * t)) ∂μ) ^ (1 / κ) ≤
        ENNReal.ofReal (r t σ σ') * ∫⁻ x in V σ', ENNReal.ofReal (v x ^ t) ∂μ := by
    intro σ σ' t hσ hσσ' hσ' ht₀ ht₁
    have he (σ p : ℝ) : ∫⁻ x in V σ, ENNReal.ofReal (v x ^ p) ∂μ =
        ∫⁻ x in V σ, ENNReal.ofReal (u.toFun x ^ p) ∂μ :=
      lintegral_congr_ae ((ae_restrict_of_ae hvu).mono fun _ hx =>
        congrArg (fun z : ℝ => ENNReal.ofReal (z ^ p)) hx)
    rw [he, he]
    exact hrec σ σ' t hσ hσσ' hσ' ht₀ ht₁
  obtain ⟨m, hm⟩ := hlogBound
  have hvLog : (⨍ x in V (2 / 3), |Real.log (v x) - m| ∂μ) ≤ (Cl / c) * Θ := by
    rw [setAverage_eq, integral_congr_ae ((ae_restrict_of_ae hvu).mono
      (fun x hx => by rw [hx])), ← setAverage_eq]
    exact hm
  have hres := hcomp μ V v ηE ηI hηE hηI hv hvp
    ⟨a, ha, Eventually.of_forall fun _ => le_max_right _ _⟩ hvInt
    (fun σ _ _ => hVm σ) (fun σ σ' _ h _ => hVmono σ σ' h) hvol hrec_v ⟨m, hvLog⟩
  apply ae_weighted_sublevel_restrict hd hE hS hSV hSU hlam hlam₁
  filter_upwards [hres, ae_restrict_of_ae hvu] with x hx he
  apply ae_weighted_sublevel_restrict hd hE hS hSV hSU hlam hlam₁
  filter_upwards [hx, ae_restrict_of_ae hvu] with y hy he'
  simpa only [he, he'] using hy

end IsotropicDrift.Foundations.HarnackCore

end
