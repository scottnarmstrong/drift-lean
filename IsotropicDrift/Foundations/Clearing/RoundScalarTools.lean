/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Round
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Foundations.Neumann.ScaledGradientProjection
import IsotropicDrift.Foundations.Poincare.CrescentSobolev
import IsotropicDrift.Foundations.Poincare.ParentWalls
import IsotropicDrift.Foundations.Poincare.ScalarFlux
import IsotropicDrift.Foundations.PoincareForms.SobolevPoincare
import PDEFoundation.PDE.DirichletGradientConvergence
import PDEFoundation.Analysis.Inequalities.Bridges.ExponentLowering
import PDEFoundation.Measure.BallVolume
import PDEFoundation.Measure.AffineVolume

/-! # Scalar-to-gradient Neumann bounds on the round domains in clearing -/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.Clearing

open PDE Poincare Neumann

variable {d : ℕ}

private theorem exponent_gain {s q : ℝ} (hd : 3 ≤ d) (hs : 1 < s) (hq : 2 ≤ q)
    (h : 1 / s - 1 / q ≤ 1 / (d : ℝ)) :
    Real.conjExponent q ≤ 2 ∧ Real.conjExponent q < d ∧
      Real.conjExponent s ≤ sobolevConjugate d (Real.conjExponent q) := by
  have hd₃ : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hq₁ : 1 < q := (by norm_num : (1 : ℝ) < 2).trans_le hq
  have hs' := Real.HolderConjugate.conjExponent hs
  have hq' := Real.HolderConjugate.conjExponent hq₁
  have hq₂ : Real.conjExponent q ≤ 2 := by
    rw [Real.conjExponent, div_le_iff₀ hq'.sub_one_pos]
    linarith only [hq]
  have hqd : Real.conjExponent q < d := hq₂.trans_lt (by linarith only [hd₃])
  refine ⟨hq₂, hqd, ?_⟩
  apply (inv_le_inv₀ (sobolevConjugate_pos hq'.symm.pos hqd) hs'.symm.pos).mp
  rw [inv_sobolevConjugate hq'.symm.pos hqd]
  simp only [one_div] at h
  linarith only [h, hs'.inv_add_inv_eq_one, hq'.inv_add_inv_eq_one]

private theorem avg_norm_eq {U : Set (Vec d)} (htop : volume U ≠ ∞)
    {p : ℝ} (hp : 0 < p) (f : Vec d → ℝ) :
    avgLpNorm (ENNReal.ofReal p) U f =
      volume U ^ (-(1 / p)) * eLpNormOn U (ENNReal.ofReal p) f := by
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ htop,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp.le,
    ENNReal.inv_rpow, ← ENNReal.rpow_neg]
  rfl

private theorem ordinary_norm_eq {U : Set (Vec d)} (hpos : volume U ≠ 0) (htop : volume U ≠ ∞)
    {p : ℝ} (hp : 0 < p) (f : Vec d → ℝ) :
    eLpNormOn U (ENNReal.ofReal p) f = volume U ^ (1 / p) * avgLpNorm (ENNReal.ofReal p) U f := by
  rw [avg_norm_eq htop hp, ← mul_assoc, ← ENNReal.rpow_add _ _ hpos htop,
    add_neg_cancel, ENNReal.rpow_zero, one_mul]

private theorem exists_scalar_flux_of_avg_poincare {U : Set (Vec d)}
    (hpos : 0 < volume U) (hfin : volume U < ∞) {s q : ℝ} (hs : 1 < s) (hq : 1 < q)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hP : ∀ v : W1pFunction U (ENNReal.ofReal (Real.conjExponent q)),
      ∃ c : ℝ, avgLpNorm (ENNReal.ofReal (Real.conjExponent s)) U (fun x => v x - c) ≤
        K * avgLpNorm (ENNReal.ofReal (Real.conjExponent q)) U
          (fun x => vecEuclideanNorm (v.grad x)))
    {f : Vec d → ℝ} (hf : MemLpOn U (ENNReal.ofReal s) f) (hf₀ : MeanZeroOn U f) :
    ∃ Y : Vec d → Vec d, GradMemLpOn U (ENNReal.ofReal q) Y ∧
      avgLpNorm (ENNReal.ofReal q) U (fun x => vecEuclideanNorm (Y x)) ≤
        K * avgLpNorm (ENNReal.ofReal s) U f ∧
      ∀ v : W1pFunction U (ENNReal.ofReal (Real.conjExponent q)),
        (∫ x in U, vecDot (Y x) (v.grad x)) = ∫ x in U, f x * v x := by
  let V := volume U
  let δ := 1 / q - 1 / s
  let a := Real.conjExponent s
  let b := Real.conjExponent q
  have hs' := Real.HolderConjugate.conjExponent hs
  have hq' := Real.HolderConjugate.conjExponent hq
  have he : (1 / a) + -(1 / b) = δ := by
    dsimp only [a, b, δ]
    simp only [one_div]
    linarith only [hs'.inv_add_inv_eq_one, hq'.inv_add_inv_eq_one]
  have hQ (v : W1pFunction U (ENNReal.ofReal b)) :
      ∃ c : ℝ, eLpNormOn U (ENNReal.ofReal a) (fun x => v x - c) ≤
        (K * V ^ δ) * euclideanFieldELpNormOn U (ENNReal.ofReal b) v.grad := by
    obtain ⟨c, hc⟩ := hP v
    refine ⟨c, ?_⟩
    rw [ordinary_norm_eq hpos.ne' hfin.ne hs'.symm.pos]
    have h := mul_le_mul_right hc (V ^ (1 / a))
    rw [avg_norm_eq hfin.ne hq'.symm.pos] at h
    refine h.trans_eq ?_
    change V ^ (1 / a) * (K * (V ^ (-(1 / b)) * _)) = _
    rw [← mul_left_comm K, ← mul_assoc K, mul_assoc K,
      ← mul_assoc (V ^ (1 / a)), ← ENNReal.rpow_add _ _ hpos.ne' hfin.ne, he, ← mul_assoc K]
    rfl
  obtain ⟨Y, hY, hn, hPair⟩ := exists_flux_of_centered_sobolev hfin hq hs'
    (ENNReal.mul_ne_top hK (ENNReal.rpow_ne_top_of_ne_zero hpos.ne' hfin.ne)) hQ hf hf₀
  refine ⟨Y, hY, ?_, hPair⟩
  rw [avg_norm_eq hfin.ne hq'.pos, avg_norm_eq hfin.ne hs'.pos]
  change V ^ (-(1 / q)) * eLpNormOn U (ENNReal.ofReal q) (fun x => vecEuclideanNorm (Y x)) ≤
    K * (V ^ (-(1 / s)) * eLpNormOn U (ENNReal.ofReal s) f)
  refine (mul_le_mul_right hn _).trans_eq ?_
  have he' : -(1 / q) + δ = -(1 / s) := by dsimp [δ]; ring
  rw [mul_assoc K, mul_left_comm (V ^ (-(1 / q))) K, ← mul_assoc (V ^ (-(1 / q))),
    ← ENNReal.rpow_add _ _ hpos.ne' hfin.ne, he']

private theorem solve_scalar_from_flux {U : Set (Vec d)} (hfin : volume U < ∞)
    {q C : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C)
    (hSolve : ∀ Y : Vec d → Vec d, GradMemLpOn U 2 Y →
      ∃ u : H1Function U, MeanZeroOn U u ∧ IsWeakSolution u 0 Y)
    (hProj : ∀ (u : H1Function U) (Y : Vec d → Vec d), IsWeakSolution u 0 Y →
      ∀ hY : GradMemLpOn U (ENNReal.ofReal q) Y, ∃ hG : GradMemLpOn U (ENNReal.ofReal q) u.grad,
        ‖hG.toHilbertVectorLp‖ ≤ C * ‖hY.toHilbertVectorLp‖)
    {f : Vec d → ℝ} {Y : Vec d → Vec d} (hY : GradMemLpOn U (ENNReal.ofReal q) Y)
    (hPair : ∀ v : W1pFunction U (ENNReal.ofReal (Real.conjExponent q)),
      (∫ x in U, vecDot (Y x) (v.grad x)) = ∫ x in U, f x * v x) :
    ∃ u : H1Function U, MeanZeroOn U u ∧
      (∀ v : H1Function U, (∫ x in U, vecDot (u.grad x) (v.grad x)) = ∫ x in U, f x * v x) ∧
      GradMemLpOn U (ENNReal.ofReal q) u.grad ∧
      avgLpNorm (ENNReal.ofReal q) U (fun x => vecEuclideanNorm (u.grad x)) ≤
        ENNReal.ofReal C * avgLpNorm (ENNReal.ofReal q) U (fun x => vecEuclideanNorm (Y x)) := by
  let _ : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin.ne
  have hq₂ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq
  have hq₁ : 1 < q := (by norm_num : (1 : ℝ) < 2).trans_le hq
  have hq' : Real.conjExponent q ≤ 2 := by
    rw [Real.conjExponent, div_le_iff₀ (sub_pos.mpr hq₁)]
    linarith only [hq]
  have hq'E : ENNReal.ofReal (Real.conjExponent q) ≤ (2 : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq'
  obtain ⟨u, hu₀, hu⟩ := hSolve Y (fun j => (hY j).mono_exponent hq₂)
  obtain ⟨hG, hn⟩ := hProj u Y hu hY
  refine ⟨u, hu₀, ?_, hG, ?_⟩
  · intro v
    have he : (∫ x in U, vecDot (u.grad x) (v.grad x)) =
        ∫ x in U, vecDot (Y x) (v.grad x) := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_add] using hu.2.2 v
    exact he.trans (hPair (Ch1Bridges.H1Function.toW1p hfin.ne hq'E v))
  · rw [GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm,
      GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm] at hn
    have he := ENNReal.ofReal_le_ofReal hn
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hG.memLp_vecEuclideanNorm.eLpNorm_ne_top,
      ENNReal.ofReal_toReal hY.memLp_vecEuclideanNorm.eLpNorm_ne_top] at he
    exact PoincareForms.avgLpNorm_le_mul_of_eLpNorm_le hfin.ne he

/-- The ball scalar-to-gradient estimate from Section 8,
in the volume-normalized norms on the physical ball. -/
theorem exists_round_ball_scalar_neumann (hd : 3 ≤ d) {s q : ℝ} (hs : 1 < s) (hq : 2 ≤ q)
    (hgain : 1 / s - 1 / q ≤ 1 / (d : ℝ)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (z : Vec d) (R : ℝ), 0 < R →
      let U := euclideanBall z R
      ∀ f : Vec d → ℝ, MemLpOn U (ENNReal.ofReal s) f → MeanZeroOn U f →
        ∃ u : H1Function U, MeanZeroOn U u ∧
          (∀ v : H1Function U, (∫ x in U, vecDot (u.grad x) (v.grad x)) = ∫ x in U, f x * v x) ∧
          GradMemLpOn U (ENNReal.ofReal q) u.grad ∧
          avgLpNorm (ENNReal.ofReal q) U (fun x => vecEuclideanNorm (u.grad x)) ≤
            C * ENNReal.ofReal R * avgLpNorm (ENNReal.ofReal s) U f := by
  have hd₂ : 2 ≤ d := by omega
  have hq₁ : 1 < q := by linarith only [hq]
  have hq' := Real.HolderConjugate.conjExponent hq₁
  obtain ⟨_, hqd, hgain'⟩ := exponent_gain hd hs hq hgain
  obtain ⟨A, hA, hP⟩ := PoincareForms.exists_sobolevPoincare_ball d hd₂
  obtain ⟨B, hB, hProj⟩ := exists_gradient_projection_bound_on_euclideanBall hd₂ hq
  let K := A * (Real.conjExponent q * ((d : ℝ) - 1) / ((d : ℝ) - Real.conjExponent q))
  have hK : 0 ≤ K := mul_nonneg hA.le
    (div_nonneg (mul_nonneg hq'.symm.nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ d by omega))))
      (sub_nonneg.mpr hqd.le))
  refine ⟨ENNReal.ofReal B * ENNReal.ofReal K, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ?_⟩
  intro z R hR U f hf hf₀
  have hpos : 0 < volume U := volume_euclideanBall_pos z hR
  have hfin : volume U < ∞ := (volume_euclideanBall_ne_top z hR.le).lt_top
  have hSob (v : W1pFunction U (ENNReal.ofReal (Real.conjExponent q))) :
      ∃ c : ℝ, avgLpNorm (ENNReal.ofReal (Real.conjExponent s)) U (fun x => v x - c) ≤
        ENNReal.ofReal (K * R) * avgLpNorm (ENNReal.ofReal (Real.conjExponent q)) U
          (fun x => vecEuclideanNorm (v.grad x)) :=
    ⟨integralAverage U v, hP _ hq'.symm.lt.le hqd _ (ENNReal.ofReal_le_ofReal hgain') z R hR v⟩
  obtain ⟨Y, hY, hYn, hPair⟩ := exists_scalar_flux_of_avg_poincare hpos hfin hs hq₁
    ENNReal.ofReal_ne_top hSob hf hf₀
  have hSolve (Y : Vec d → Vec d) (hY₂ : GradMemLpOn U 2 Y) :
      ∃ u : H1Function U, MeanZeroOn U u ∧ IsWeakSolution u 0 Y := by
    obtain ⟨u, hu₀, hu, _⟩ := exists_weakSolution_on_euclideanBall z hR
      (show MemL2On U (0 : Vec d → ℝ) from MemLp.zero) (by simp [MeanZeroOn]) hY₂
    exact ⟨u, hu₀, hu⟩
  obtain ⟨u, hu₀, hWeak, hg, hn⟩ := solve_scalar_from_flux hfin hq hB hSolve
    (fun u Y hu hY' => hProj z hR u hu hY') hY hPair
  refine ⟨u, hu₀, hWeak, hg, hn.trans ?_⟩
  rw [ENNReal.ofReal_mul hK] at hYn
  exact (mul_le_mul_right hYn _).trans_eq (by ac_rfl)


/-- The fixed-proportion shell scalar-to-gradient estimate from
Section 8, including the annular seed used in the paper.
The inner radius is the scale, and the shell ratio is fixed before
choosing the dimensional and exponent-dependent constant. -/
theorem exists_round_shell_scalar_neumann (hd : 3 ≤ d) {Q s q : ℝ} (hQ : 1 < Q)
    (hs : 1 < s) (hq : 2 ≤ q) (hgain : 1 / s - 1 / q ≤ 1 / (d : ℝ)) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (z : Vec d) (R : ℝ), 0 < R →
      let U := Neumann.roundAnnulus z (R * 1) (R * Q)
      ∀ f : Vec d → ℝ, MemLpOn U (ENNReal.ofReal s) f → MeanZeroOn U f →
        ∃ u : H1Function U, MeanZeroOn U u ∧
          (∀ v : H1Function U, (∫ x in U, vecDot (u.grad x) (v.grad x)) = ∫ x in U, f x * v x) ∧
          GradMemLpOn U (ENNReal.ofReal q) u.grad ∧
          avgLpNorm (ENNReal.ofReal q) U (fun x => vecEuclideanNorm (u.grad x)) ≤
            C * ENNReal.ofReal R * avgLpNorm (ENNReal.ofReal s) U f := by
  have hd₂ : 2 ≤ d := by omega
  have hd₀ : 0 < d := by omega
  have hq₁ : 1 < q := by linarith only [hq]
  have hq' := Real.HolderConjugate.conjExponent hq₁
  let p := Real.conjExponent q
  let pStar := sobolevConjugate d p
  have hp : 1 < p := hq'.symm.lt
  obtain ⟨_, hpd, hsp⟩ := exponent_gain hd hs hq hgain
  have hpStar : 0 < pStar := sobolevConjugate_pos hq'.symm.pos hpd
  let V₀ := volume (IsotropicDrift.Foundations.roundAnnulus (0 : Vec d) 1 Q)
  have hV₀ : V₀ < ∞ := IsotropicDrift.Foundations.volume_roundAnnulus_lt_top _ _
    (zero_lt_one.trans hQ).le
  obtain ⟨A, hA, hSP⟩ := exists_uniform_sobolev_poincare_on_scaledPhysicalCrescent hd₂ hQ 1 hp hpd
  obtain ⟨B, hB, hProj⟩ := exists_gradient_projection_bound_on_scaled_roundAnnulus hd₂ one_pos hQ hq
  obtain ⟨_, _, hEnergy⟩ := exists_weakSolution_on_scaled_roundAnnulus hd₂ one_pos hQ
  let K := A * V₀ ^ (1 / (d : ℝ))
  have hK : K ≠ ∞ := ENNReal.mul_ne_top hA (ENNReal.rpow_ne_top_of_nonneg (by positivity) hV₀.ne)
  refine ⟨ENNReal.ofReal B * K, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.lt_top, ?_⟩
  intro z R hR U f hf hf₀
  have hRQ := mul_pos hR (zero_lt_one.trans hQ)
  have hRne : R ≠ 0 := hR.ne'
  have he : U = IsotropicDrift.Foundations.roundAnnulus z R (R * Q) := by
    change Neumann.roundAnnulus z (R * 1) (R * Q) = _
    rw [mul_one, Neumann.roundAnnulus_eq_ball_sdiff_closedBall z hR.le hRQ]
    rfl
  have hpos : 0 < volume U := by
    rw [he]
    exact IsotropicDrift.Foundations.volume_roundAnnulus_pos hd₀ z hR.le
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hQ hR)
  have hfin : volume U < ∞ := by
    rw [he]
    exact IsotropicDrift.Foundations.volume_roundAnnulus_lt_top z _ hRQ.le
  have hVU : volume U = ENNReal.ofReal (R ^ d) * V₀ := by
    rw [he, IsotropicDrift.Foundations.roundAnnulus_eq_translate_dilate z hR,
      mul_div_cancel_left₀ _ hRne, volume_translateSet_eq, volume_smul_set_of_nonneg hR.le]
  have hScale : volume U ^ (1 / (d : ℝ)) = ENNReal.ofReal R * V₀ ^ (1 / (d : ℝ)) := by
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd₀)
    rw [hVU, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_pow hR.le,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (d : ℝ) * (1 / (d : ℝ)) = 1 by rw [one_div, mul_inv_cancel₀ hdR], ENNReal.rpow_one]
  let T : CoordEquiv d := ContinuousLinearEquiv.refl ℝ _
  have hT : ‖T.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hTpl : scaledPhysicalCrescent z R T 0 ∅ Q = U := by
    rw [he, scaledPhysicalCrescent_eq_roundAnnulus_sdiff_parentBalls T 0 ∅ z hR 0 0
      (by simp) (by simp) (by simp) (by simp)]
    simp
  have hSobCrit (v : W1pFunction U (ENNReal.ofReal p)) :
      ∃ c : ℝ, eLpNormOn U (ENNReal.ofReal pStar) (fun x => v x - c) ≤
        A * euclideanFieldELpNormOn U (ENNReal.ofReal p) v.grad := by
    revert v
    rw [← hTpl]
    exact hSP T 0 hT hT (by simp)
      (by simpa [vecNormSq, vecDot] using sq_nonneg (1 / (4 * Q))) ∅ z R hR
  have hSob (v : W1pFunction U (ENNReal.ofReal p)) :
      ∃ c : ℝ, avgLpNorm (ENNReal.ofReal (Real.conjExponent s)) U (fun x => v x - c) ≤
        (K * ENNReal.ofReal R) * avgLpNorm (ENNReal.ofReal p) U (fun x => vecEuclideanNorm (v.grad x)) := by
    obtain ⟨c, hc⟩ := hSobCrit v
    refine ⟨c, (PoincareForms.avgLpNorm_mono_exponent (ENNReal.ofReal_le_ofReal hsp) hpos hfin _).trans ?_⟩
    rw [avg_norm_eq hfin.ne hpStar]
    have h := mul_le_mul_right hc (volume U ^ (-(1 / pStar)))
    rw [show euclideanFieldELpNormOn U (ENNReal.ofReal p) v.grad =
        eLpNormOn U (ENNReal.ofReal p) (fun x => vecEuclideanNorm (v.grad x)) by rfl,
      ordinary_norm_eq hpos.ne' hfin.ne hq'.symm.pos] at h
    refine h.trans_eq ?_
    have hp' : 0 < p := hq'.symm.pos
    have hInv : pStar⁻¹ = p⁻¹ - (d : ℝ)⁻¹ := inv_sobolevConjugate hp' hpd
    have he' : -(1 / pStar) + 1 / p = 1 / (d : ℝ) := by
      simp only [one_div, hInv]
      ring
    let W := volume U
    let N := avgLpNorm (ENNReal.ofReal p) U (fun x => vecEuclideanNorm (v.grad x))
    change W ^ (-(1 / pStar)) * (A * (W ^ (1 / p) * N)) = (K * ENNReal.ofReal R) * N
    calc
      _ = A * (W ^ (-(1 / pStar)) * W ^ (1 / p)) * N := by ac_rfl
      _ = _ := by
        rw [← ENNReal.rpow_add _ _ hpos.ne' hfin.ne, he', show W ^ (1 / (d : ℝ)) = _ from hScale]
        dsimp only [K]
        ac_rfl
  obtain ⟨Y, hY, hYn, hPair⟩ :=
    exists_scalar_flux_of_avg_poincare hpos hfin hs hq₁ (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top)
      hSob hf hf₀
  have hSolve (Y : Vec d → Vec d) (hY₂ : GradMemLpOn U 2 Y) :
      ∃ u : H1Function U, MeanZeroOn U u ∧ IsWeakSolution u 0 Y := by
    obtain ⟨u, hu₀, hu, _⟩ := hEnergy z R hR
      (show MemL2On U (0 : Vec d → ℝ) from MemLp.zero) (by simp [MeanZeroOn]) hY₂
    exact ⟨u, hu₀, hu⟩
  obtain ⟨u, hu₀, hWeak, hg, hn⟩ := solve_scalar_from_flux hfin hq hB hSolve
    (fun u Y hu hY' => hProj z hR u hu hY') hY hPair
  exact ⟨u, hu₀, hWeak, hg, hn.trans ((mul_le_mul_right hYn _).trans_eq (by ac_rfl))⟩

end IsotropicDrift.Foundations.Clearing
