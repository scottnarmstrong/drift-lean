/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Foundations.PatchCore.Sobolev
import IsotropicDrift.Foundations.PatchCore.Truncation
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.RoughDrift.Uniqueness
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.UpdateTrialCap.Energy
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# The `L^∞` bound of the uncapped trials

Section 11: by `p.extension`(i) at `p = 2` for `closure 𝒦_n` and Sobolev's
inequality, `H¹₀(Ω)` satisfies the Sobolev premise of `l.truncation`(i) on
`Z = E = Ω ∖ closure 𝒦_n`; applied to `±φ*` it bounds `‖φ*‖_{L^∞(Ω)}` by
`C S ‖f‖_{L̲^{2d}(Ω)}`, where `Ω = B_{6S}(z)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations RoughDrift

variable {d : ℕ}

/-- The Euclidean ball of positive radius is open, bounded and of finite volume. -/
private theorem trialCap_ball_facts (z : Vec d) {R : ℝ} (hR : 0 < R) :
    IsOpen (eBall z R) ∧ Bornology.IsBounded (eBall z R) ∧ volume (eBall z R) ≠ ∞ ∧
      volume (eBall z R) ≠ 0 := by
  refine ⟨isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const, ?_, volume_eBall_ne_top z R, volume_eBall_pos z hR⟩
  refine Metric.isBounded_ball.subset (show eBall z R ⊆ Metric.ball z R from fun x hx => ?_)
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_vecEuclideanNorm (x - z)).trans_lt hx

/-- **The maximum bound of the trials** (Section 11). The constant depends on `d`
and on the constants `κ` of `p.extension` only. -/
theorem trialCap_maximum_bound (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ConstructionParams d) (n : ℕ) (Bs : Set (Label d)),
      κ.Standing p → IsFixedObstacleBalls p n Bs →
      ∀ ext : Set (Label d) → (Vec d → ℝ) → Vec d → ℝ, ExtSpec κ p ext →
      ∀ (z : Vec d) (R : ℝ), 0 < R →
      ∀ (A : Vec d → Mat d) (μ M : ℝ), 0 < μ → IsBoundedCoercive A (eBall z R) μ M →
      (∀ᵐ x ∂volume.restrict (eBall z R), x ∉ obstacleSet Bs → ∀ v : Vec d,
        1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (A x) v)) →
      ∀ F : Vec d → Vec d, VecMemLp (2 * d : ℕ) (eBall z R) F →
      (∀ᵐ x ∂volume.restrict (eBall z R), x ∈ obstacleSet Bs → F x = 0) →
      ∀ (φ : Vec d → ℝ) (dφ : Vec d → Vec d),
        IsDirichletSolution (eBall z R) A F (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ →
        eLpNorm φ ⊤ (volume.restrict (eBall z R)) ≤
          ENNReal.ofReal (C * R) * vecAvgLpNorm (2 * d : ℕ) (eBall z R) F := by
  obtain ⟨Cs, hCs, hSob⟩ := Foundations.PatchCore.patch_sobolev_after_extension hd κ
  obtain ⟨Ct, hCt, htrunc⟩ := Foundations.PatchCore.patch_dirichlet_truncation hd
  let V1 := (volume (eBall (0 : Vec d) 1)).toReal
  have hV1 : 0 < V1 :=
    ENNReal.toReal_pos (volume_eBall_pos _ one_pos) (volume_eBall_ne_top _ _)
  refine ⟨2 * Ct * Cs * V1 ^ (1 / (d : ℝ)),
    mul_pos (mul_pos (mul_pos two_pos hCt) hCs) (Real.rpow_pos_of_pos hV1 _), ?_⟩
  intro p n Bs hκ hBs ext hExt z R hR A μ M hμ hA hhalf F hF hFz φ dφ hsol
  classical
  obtain ⟨hB, hBb, hBt, hB0⟩ := trialCap_ball_facts z hR
  set B := eBall z R with hBdef
  let K := obstacleSet Bs
  have hK : MeasurableSet K := isClosed_closure.measurableSet
  let D := B \ K
  have hDm : MeasurableSet D := hB.measurableSet.diff hK
  obtain ⟨w, hwu, -, hweak⟩ := trialCap_h10_rep hB hsol
  have hAm : AEMeasurable A (volume.restrict B) :=
    AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => (hA.meas i j).aemeasurable
  have hfloor : ∀ᵐ x ∂volume.restrict D, ∀ v : Vec d,
      1 / 2 * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v) := by
    have h := ae_restrict_of_ae_restrict_of_subset (show D ⊆ B from sdiff_subset) hhalf
    filter_upwards [h, ae_restrict_mem hDm] with x hx hxD v
    rw [Truncation.vecDot_matVecMul_symmPart]
    exact hx hxD.2 v
  have hco : ∀ᵐ x ∂volume.restrict B, ∀ v : Vec d,
      μ * vecNormSq v ≤ vecDot v (matVecMul (symmPart (A x)) v) := by
    filter_upwards [hA.coercive] with x hx v
    rw [Truncation.vecDot_matVecMul_symmPart]
    exact hx v
  have hSob' : ∀ y : H10Function B,
      (eLpNorm y.toFun (sobolevTwoStar d) (volume.restrict D)).toReal ≤
        Cs * (vecLpNorm 2 D y.grad).toReal := by
    intro y
    have h := hSob p n Bs hκ hBs ext hExt B D hB hDm subset_rfl y
    have hfin : vecLpNorm 2 D y.grad ≠ ∞ := by
      have hm := GradMemLpOn.memLp_vecEuclideanNorm
        (show GradMemLpOn B 2 y.toH1Function.grad from y.toH1Function.gradMemL2)
      exact (hm.mono_measure (Measure.restrict_mono_set _
        (show D ⊆ B from sdiff_subset))).eLpNorm_ne_top
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCs.le] at h'
  have hFn : MemLp (fun x => vecEuclideanNorm (F x)) ((2 * d : ℕ) : ℝ≥0∞) (volume.restrict B) :=
    GradMemLpOn.memLp_vecEuclideanNorm (show GradMemLpOn B ((2 * d : ℕ) : ℝ≥0∞) F from hF)
  have hFm : AEStronglyMeasurable F (volume.restrict B) :=
    (AEMeasurable.of_eval fun j => (hF j).aemeasurable).aestronglyMeasurable
  have hp : ((2 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (d : ℝ)) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hFD : ∀ᵐ x ∂volume.restrict (B \ D), F x = 0 := by
    have h := ae_restrict_of_ae_restrict_of_subset (show B \ D ⊆ B from sdiff_subset) hFz
    filter_upwards [h, ae_restrict_mem (hB.measurableSet.diff hDm)] with x hx hxD
    refine hx ?_
    by_contra hxK
    exact hxD.2 ⟨hxD.1, hxK⟩
  have hsol' : IsWeakDivergenceFormH10SolutionOn A B w.toH1Function 0 F := by
    intro ψ
    have hflux := integrableOn_flux hA w.toH1Function ψ
    have hF2 : MemVectorL2On B F := by
      have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBt
      exact fun i => (hF i).mono_exponent (by exact_mod_cast (by omega : 2 ≤ 2 * d))
    have hforce := integrableOn_vecDot_of_memVectorL2On hF2 ψ.toH1Function.gradMemL2
    refine ⟨⟨hflux, by simp only [Pi.zero_apply, zero_mul, integrableOn_zero], hforce⟩, ?_⟩
    have hsum : (∫ x in B, vecDot (matVecMul (A x) (w.toH1Function.grad x))
        (ψ.toH1Function.grad x)) + ∫ x in B, vecDot (F x) (ψ.toH1Function.grad x) = 0 := by
      rw [← integral_add hflux hforce]
      refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans (hweak ψ).2
      simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub]
    linarith only [hsum]
  have hmax := htrunc B D D hB hBb hDm hDm subset_rfl sdiff_subset A μ (1 / 2) Cs hμ
    (by norm_num) hCs.le hAm ⟨M, hA.bound⟩ hco hfloor hSob' F hFm (hp ▸ hFn) hFD w hsol'
  rw [← eLpNorm_congr_ae hwu]
  refine hmax.trans ?_
  -- convert the plain norm on `D` to the normalized norm on the ball
  let q : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)
  let a : ℝ := 1 / (2 * (d : ℝ))
  have ha : 0 ≤ a := by positivity
  have hqa : (1 / q).toReal = a := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
    push_cast
    rfl
  let V := (volume B).toReal
  have hV : 0 < V := ENNReal.toReal_pos hB0 hBt
  have hconv : vecLpNorm q B F = ENNReal.ofReal (V ^ a) * vecAvgLpNorm q B F := by
    rw [vecAvgLpNorm, PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hBt, ← mul_assoc, hqa,
      show ENNReal.ofReal (V ^ a) = volume B ^ a by
        rw [← ENNReal.ofReal_rpow_of_nonneg hV.le ha, ENNReal.ofReal_toReal hBt],
      ← ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_inv_cancel hB0 hBt,
      ENNReal.one_rpow, one_mul, vecLpNorm]
  have hmono : vecLpNorm q D F ≤ ENNReal.ofReal (V ^ a) * vecAvgLpNorm q B F := by
    rw [← hconv]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ sdiff_subset)
  have hDV : (volume D).toReal ^ a ≤ V ^ a :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hBt (measure_mono sdiff_subset)) ha
  have hprod : V ^ a * V ^ a = R * V1 ^ (1 / (d : ℝ)) := by
    have hVR : V = R ^ d * V1 := by
      have h := volume_eBall_scale (0 : Vec d) z one_pos hR
      rw [div_one] at h
      change (volume B).toReal = _
      rw [hBdef, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
    have hd0 : d ≠ 0 := by omega
    rw [← Real.rpow_add hV, show a + a = 1 / (d : ℝ) by
      simp only [a]
      field_simp
      ring, hVR, Real.mul_rpow (pow_nonneg hR.le _) hV1.le, one_div,
      Real.pow_rpow_inv_natCast hR.le hd0]
  refine (mul_le_mul_right hmono _).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hc : 0 ≤ Ct * Cs * (1 / 2 : ℝ)⁻¹ := by positivity
  rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    Ct * Cs * (1 / 2 : ℝ)⁻¹ * (volume D).toReal ^ (1 / (2 * (d : ℝ))) * V ^ a
        ≤ Ct * Cs * (1 / 2 : ℝ)⁻¹ * V ^ a * V ^ a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDV hc)
        (Real.rpow_nonneg hV.le _)
    _ = 2 * Ct * Cs * V1 ^ (1 / (d : ℝ)) * R := by
      rw [mul_assoc _ (V ^ a), hprod]
      ring

end IsotropicDrift.Construction

end
