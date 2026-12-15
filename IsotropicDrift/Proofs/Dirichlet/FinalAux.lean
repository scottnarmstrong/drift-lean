/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Foundations.RoughDrift.Exponents
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.PoincareForms.Morrey
import IsotropicDrift.Foundations.ConstitutiveCore.L2Sizes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Auxiliary estimates for the Dirichlet endgame

Small analytic facts: normalization of an `L²` bound on a cube, boundedness of functions continuous
on a closed cube, continuity from a finite Hölder seminorm, an `L²` triangle estimate, a
polynomial-times-exponential decay bound and the `L^{2d}` form of the drift bound.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Foundations IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.Proofs.Dirichlet

variable {d : ℕ}

/-- Passing from the unnormalized `L²` bound to the normalized form of `t.dirichlet`. -/
theorem normalize_estimate (z : Vec d) {R : ℝ} (hR : 0 < R) {X : Vec d → ℝ}
    (hX : MemLp X 2 (volume.restrict (cube z R))) {dg A2 Hs : ℝ≥0∞} (hdg : dg ≠ ⊤)
    (hA2 : A2 ≠ ⊤) (hHs : Hs ≠ ⊤) {Rs θ : ℝ} (hRs : 0 ≤ Rs) (hθ : 0 ≤ θ)
    (h : (eLpNorm X 2 (volume.restrict (cube z R))).toReal ≤
      R ^ ((d : ℝ) / 2) * R * θ * (dg.toReal + R * A2.toReal + Rs * Hs.toReal)) :
    ENNReal.ofReal R⁻¹ * avgLpNorm 2 (cube z R) X ≤
      ENNReal.ofReal θ * (dg + ENNReal.ofReal R * A2 + ENNReal.ofReal Rs * Hs) := by
  have hV : volume (cube z R) = ENNReal.ofReal (R ^ d) := PoincareForms.volume_cube z hR
  have hVne : volume (cube z R) ≠ ⊤ := by rw [hV]; exact ENNReal.ofReal_ne_top
  have hE := hX.eLpNorm_ne_top
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm 2 hVne, hV]
  have e : dg + ENNReal.ofReal R * A2 + ENNReal.ofReal Rs * Hs =
      ENNReal.ofReal (dg.toReal + R * A2.toReal + Rs * Hs.toReal) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hR.le,
      ENNReal.ofReal_mul hRs, ENNReal.ofReal_toReal hdg, ENNReal.ofReal_toReal hA2,
      ENNReal.ofReal_toReal hHs]
  rw [e, ← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_toReal hE,
    ← ENNReal.ofReal_inv_of_pos (pow_pos hR d), ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hR d)),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set S := dg.toReal + R * A2.toReal + Rs * Hs.toReal
  have h12 : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
  rw [h12]
  have key : ((R ^ d)⁻¹) ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) = 1 := by
    rw [Real.inv_rpow (pow_pos hR d).le, ← Real.rpow_natCast, ← Real.rpow_mul hR.le,
      inv_mul_eq_one₀ (by positivity)]
    congr 1; ring
  have hm : 0 ≤ ((R ^ d)⁻¹) ^ (1 / 2 : ℝ) := by positivity
  calc R⁻¹ * (((R ^ d)⁻¹) ^ (1 / 2 : ℝ) * (eLpNorm X 2 (volume.restrict (cube z R))).toReal)
      ≤ R⁻¹ * (((R ^ d)⁻¹) ^ (1 / 2 : ℝ) * (R ^ ((d : ℝ) / 2) * R * θ * S)) := by
        gcongr
    _ = θ * S := by
        have : R⁻¹ * (((R ^ d)⁻¹) ^ (1 / 2 : ℝ) * (R ^ ((d : ℝ) / 2) * R * θ * S)) =
          (((R ^ d)⁻¹) ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2)) * (R⁻¹ * R) * (θ * S) := by ring
        rw [this, key, inv_mul_cancel₀ hR.ne']; ring

/-- A function continuous on the closure of a cube is bounded and square integrable on it. -/
theorem memLp_top_of_continuousOn_cube (z : Vec d) {R : ℝ} (hR : 0 < R) {f : Vec d → ℝ}
    (hf : ContinuousOn f (closure (cube z R))) : MemLp f ⊤ (volume.restrict (cube z R)) := by
  have _ := hR
  have hb := (PoincareForms.isOpenBoundedConvexDomain_cube z R).isBoundedDomain.isBounded
  have hK : IsCompact (closure (cube z R)) := hb.isCompact_closure
  have hU : MeasurableSet (cube z R) := (PoincareForms.isOpen_cube z R).measurableSet
  obtain ⟨B, hB⟩ := hK.bddAbove_image hf.norm
  apply memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable hU) B
  filter_upwards [ae_restrict_mem hU] with x hx
  exact hB (mem_image_of_mem _ (subset_closure hx))

theorem memLp_two_of_continuousOn_cube (z : Vec d) {R : ℝ} (hR : 0 < R) {f : Vec d → ℝ}
    (hf : ContinuousOn f (closure (cube z R))) : MemLp f 2 (volume.restrict (cube z R)) := by
  have hU : MeasurableSet (cube z R) := (PoincareForms.isOpen_cube z R).measurableSet
  have : IsFiniteMeasure (volume.restrict (cube z R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact PoincareForms.volume_cube_lt_top z hR⟩
  exact (memLp_top_of_continuousOn_cube z hR hf).mono_exponent le_top

/-- A finite Hölder seminorm on the closure gives continuity there (`0 < s`). -/
theorem continuousOn_of_holderSeminorm_lt_top' {S : Set (Vec d)} {s : ℝ} (hs : 0 < s)
    {f : Vec d → ℝ} (hf : holderSeminorm S s f < ⊤) : ContinuousOn f S := by
  apply PoincareForms.continuousOn_of_euclideanHolderSeminormLE hs
    (M := (holderSeminorm S s f).toReal)
  intro x hx y hy
  by_cases hxy : x = y
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)
  have hN := Real.rpow_pos_of_pos (vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxy)) s
  apply (div_le_iff₀ hN).mp
  have h : ENNReal.ofReal (|f x - f y| / vecEuclideanNorm (x - y) ^ s) ≤ holderSeminorm S s f :=
    le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y
      (le_iSup_of_le hy (le_iSup_of_le hxy le_rfl))))
  exact (ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hN.le)).symm.le.trans
    (ENNReal.toReal_mono hf.ne h)

/-- `‖ρ - ρ̄‖_{L²(U)} ≤ 5 |U|^{1/2}` from `‖ρ‖_{L̲²(U)} ≤ 3` and `|ρ̄| ≤ 2`. -/
theorem sqrt_integral_sub_const_le (z : Vec d) {R : ℝ} (hR : 0 < R) {ρ : Vec d → ℝ}
    (hρ : MemLp ρ 2 (volume.restrict (cube z R))) {ρbar : ℝ} (hρbar : |ρbar| ≤ 2)
    (h : avgLpNorm 2 (cube z R) ρ ≤ 3) :
    Real.sqrt (∫ x in cube z R, (ρ x - ρbar) ^ 2) ≤ 5 * Real.sqrt (volume.real (cube z R)) := by
  have hV : volume (cube z R) = ENNReal.ofReal (R ^ d) := PoincareForms.volume_cube z hR
  have hVne : volume (cube z R) ≠ ⊤ := by rw [hV]; exact ENNReal.ofReal_ne_top
  have hc : MemLp (fun _ : Vec d => -ρbar) 2 (volume.restrict (cube z R)) := by
    have : IsFiniteMeasure (volume.restrict (cube z R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hVne.lt_top⟩
    exact memLp_const _
  have h1 := ConstitutiveCore.sqrt_setIntegral_sq_add_le hρ hc
  have hvr : volume.real (cube z R) = R ^ d := by
    rw [Measure.real, hV, ENNReal.toReal_ofReal (pow_pos hR d).le]
  have hvpos : 0 < volume.real (cube z R) := by rw [hvr]; exact pow_pos hR d
  -- second term
  have h2 : Real.sqrt (∫ x in cube z R, (-ρbar) ^ 2) ≤ 2 * Real.sqrt (volume.real (cube z R)) := by
    rw [setIntegral_const, smul_eq_mul, Real.sqrt_mul hvpos.le, neg_sq, Real.sqrt_sq_eq_abs,
      mul_comm]
    exact mul_le_mul_of_nonneg_right hρbar (Real.sqrt_nonneg _)
  -- first term
  have hA : avgLpNorm 2 (cube z R) ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top h
  have h3 : (avgLpNorm 2 (cube z R) ρ).toReal ≤ 3 := by
    have := ENNReal.toReal_mono ENNReal.ofNat_ne_top h
    simpa using this
  have h4 : (avgLpNorm 2 (cube z R) ρ).toReal =
      (volume.real (cube z R))⁻¹ ^ (1 / 2 : ℝ) *
        (eLpNorm ρ 2 (volume.restrict (cube z R))).toReal := by
    rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm 2 hVne, ENNReal.toReal_mul,
      ← ENNReal.toReal_rpow, ENNReal.toReal_inv]
    simp [Measure.real]
  have h5 : Real.sqrt (∫ x in cube z R, ρ x ^ 2) ≤ 3 * Real.sqrt (volume.real (cube z R)) := by
    rw [← ConstitutiveCore.toReal_eLpNorm_two_eq_sqrt_sq hρ, Real.sqrt_eq_rpow]
    have hE : (eLpNorm ρ 2 (volume.restrict (cube z R))).toReal =
        (avgLpNorm 2 (cube z R) ρ).toReal * (volume.real (cube z R)) ^ (1 / 2 : ℝ) := by
      rw [h4, mul_right_comm, ← Real.mul_rpow (inv_nonneg.mpr hvpos.le) hvpos.le,
        inv_mul_cancel₀ hvpos.ne', Real.one_rpow, one_mul]
    rw [hE]
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hvpos.le _)
  simp only [sub_eq_add_neg]
  linarith

/-- A polynomial factor times an exponentially small term is eventually below any `ε > 0`. -/
theorem exists_small_poly (B : ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ m : ℕ, T ≤ m → (m : ℝ) ^ B * (3 : ℝ) ^ (-(a * m)) ≤ ε := by
  let b := a * Real.log (3 : ℝ)
  have hb : 0 < b := mul_pos ha (Real.log_pos (by norm_num))
  have hF : Filter.Tendsto (fun x : ℝ => x ^ B * Real.exp (-b * x)) Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero B b hb
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hF.eventually (ge_mem_nhds hε))
  obtain ⟨N, hN⟩ := exists_nat_ge T
  refine ⟨N, fun m hm => ?_⟩
  have hmT : T ≤ (m : ℝ) := hN.trans (by exact_mod_cast hm)
  have := hT _ hmT
  have hid : (3 : ℝ) ^ (-(a * m)) = Real.exp (-b * m) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    dsimp only [b]
    ring
  rw [hid]
  exact this

/-- The `L^{2d}` bound of the drift in the form used by `e.end.drift`. -/
theorem theta_toReal_le {U : Set (Vec d)} {R Y : ℝ} {X : Vec d → ℝ} (hR : 0 < R) (hY : 0 ≤ Y)
    (h : ENNReal.ofReal R * avgLpNorm ((2 * d : ℕ) : ℝ≥0∞) U X ≤ ENNReal.ofReal Y) :
    R * (avgLpNorm (driftExponent d) U X).toReal ≤ Y := by
  have hp : ((2 * d : ℕ) : ℝ≥0∞) = driftExponent d := by
    rw [driftExponent, ← ENNReal.ofReal_natCast]; push_cast; rfl
  rw [hp] at h
  have hne : avgLpNorm (driftExponent d) U X ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by simpa using hR)] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal hY] at this

end IsotropicDrift.Proofs.Dirichlet
