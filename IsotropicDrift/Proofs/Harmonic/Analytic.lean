/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Harmonic.Comparison
public import IsotropicDrift.Proofs.Harmonic.EnergyStage
public import IsotropicDrift.Proofs.Harmonic.VectorData
public import IsotropicDrift.Proofs.Harmonic.Derivatives
public import IsotropicDrift.Proofs.Harmonic.BallVolume
import IsotropicDrift.Proofs.Harmonic.FinalArith
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The harmonic approximation for an abstract fill

Given a fill `H` of `h` on `B_{1.9 s}` whose gradient is controlled by the exterior gradient
of `h`, and a sampling family for the obstacle, the harmonic function of Section 8 and
all its estimates, with a constant depending only on `d` and the extension constant.
-/

public section

open PDE PDE.Ch4Infra Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace IsotropicDrift.Construction

open Foundations.Flattening Foundations.HarnackCore

variable {d : ℕ}

universe u

/-- `√|B_{r s}| = √(r^d) √|B_s|`. -/
theorem sqrt_volume_eBall (x : Vec d) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Real.sqrt (volume (eBall x (r * s))).toReal =
      Real.sqrt (r ^ d) * Real.sqrt (volume (eBall x s)).toReal := by
  rw [volume_eBall_toReal x (mul_pos hr hs), volume_eBall_toReal x hs, mul_pow, mul_assoc,
    Real.sqrt_mul (pow_nonneg hr.le _)]

/-- The harmonic approximation (Section 8) for an abstract fill. -/
theorem harmonic_analytic (hd : 3 ≤ d) {Cx : ℝ} (hCx : 1 ≤ Cx) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : Vec d) {s : ℝ}, 0 < s → ∀ {K : Set (Vec d)}, IsClosed K →
      ∀ {ι : Type u} [Fintype ι] (A : SamplingFamily d ι (eBall x (1.6 * s)) 4.5),
      K ∩ eBall x (1.58 * s) ⊆ A.coreUnion → (∀ i, A.radius i ≤ 0.0015 * s) →
      ∀ {kap ω : ℝ}, 0 < kap → kap ≤ 1 / 2 → 0 ≤ ω → ω ≤ 1 →
      volume (⋃ i, A.ball i) ≤ ENNReal.ofReal ω * volume (eBall x (1.6 * s)) →
      ∀ (a : Vec d → Mat d), AEStronglyMeasurable a (volume.restrict (eBall x (4 * s))) →
      (∃ Ma : ℝ, ∀ᵐ y ∂volume.restrict (eBall x (4 * s)), ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (a y) ξ) ≤ Ma * vecEuclideanNorm ξ) →
      (∀ᵐ y ∂volume.restrict (eBall x (4 * s)), ∀ ξ : Vec d,
        0 ≤ vecDot ξ (matVecMul (symmPart (a y)) ξ)) →
      (∀ᵐ y ∂volume.restrict (eBall x (4 * s) \ K), OpNormLe (a y - 1) kap) →
      ∀ h : H1Function (eBall x (4 * s)),
      (∀ ψ : H10Function (eBall x (4 * s)),
        ∫ y in eBall x (4 * s), vecDot (matVecMul (a y) (h.grad y)) (ψ.grad y) = 0) →
      ∀ H : H1Function (eBall x (1.9 * s)),
      EqOn H.toFun h.toFun (eBall x (1.9 * s) \ K) →
      vecLpNorm 2 (eBall x (1.9 * s)) H.grad ≤
        ENNReal.ofReal Cx * vecLpNorm 2 (eBall x (4 * s) \ K) h.grad →
      ∃ g : Vec d → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) g (eBall x (1.55 * s)) ∧
        (∀ y ∈ eBall x (1.55 * s), euclideanCoordLaplacian g y = 0) ∧
        AEStronglyMeasurable (classicalGradient g) (volume.restrict (eBall x (1.55 * s))) ∧
        LocallyIntegrableOn (classicalGradient g) (eBall x (1.55 * s)) volume ∧
        HasWeakGradientOn (eBall x (1.55 * s)) g (classicalGradient g) ∧
        (∀ y ∈ eBall x (1.51 * s), vecEuclideanNorm (classicalGradient g y) ≤
          C * (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator Kᶜ h.grad)).toReal) ∧
        (∀ y ∈ eBall x s, OpNormLe (fun i j => euclideanCoordSecondDeriv i j g y)
          (C * s⁻¹ * (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator Kᶜ h.grad)).toReal)) ∧
        Real.sqrt (⨍ y in eBall x (1.45 * s),
          (Kᶜ.indicator (fun y => vecNormSq (h.grad y - classicalGradient g y)) y +
            K.indicator (fun y => vecDot (h.grad y)
              (matVecMul (symmPart (a y)) (h.grad y))) y)) ≤
          C * (kap + ω ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) *
            (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator Kᶜ h.grad)).toReal := by
  obtain ⟨Ccmp, hCcmp, hcmp⟩ := exists_harmonic_comparison.{u} hd
  obtain ⟨Cen, hCen, hen⟩ := exists_harmonic_energy_estimate.{u} hd
  obtain ⟨Cder, hCder, hder⟩ := harmonic_derivatives_on_ball (show 0 < d by omega)
  let ρ : ℝ → ℝ := fun r => Real.sqrt (r ^ d)
  have hρ : ∀ r : ℝ, 0 < r → 0 < ρ r := fun r hr => Real.sqrt_pos.mpr (pow_pos hr _)
  let cM : ℝ := Ccmp * Cx * (ρ 4 / ρ 1.55)
  let E3 : ℝ := Ccmp * (1 + Cx) * ρ 4
  let C : ℝ := 1 + cM + Cder * cM +
    Cen * (cM * ρ 1.6 + E3 + Real.sqrt (cM * ρ 1.6 * Cx * ρ 4)) / ρ 1.45
  have hCx0 : 0 ≤ Cx := by linarith only [hCx]
  have hcM0 : 0 ≤ cM := by
    have := hρ 4 (by norm_num); have := hρ 1.55 (by norm_num); positivity
  have hE30 : 0 ≤ E3 := by have := hρ 4 (by norm_num); positivity
  have hC1 : 1 ≤ C := by
    have h1 := hρ 1.6 (by norm_num); have h2 := hρ 1.45 (by norm_num)
    have t2 : 0 ≤ Cen * (cM * ρ 1.6 + E3 + Real.sqrt (cM * ρ 1.6 * Cx * ρ 4)) / ρ 1.45 := by
      positivity
    have t1 : 0 ≤ Cder * cM := by positivity
    show 1 ≤ 1 + cM + Cder * cM +
      Cen * (cM * ρ 1.6 + E3 + Real.sqrt (cM * ρ 1.6 * Cx * ρ 4)) / ρ 1.45
    linarith only [t1, t2, hcM0]
  refine ⟨C, hC1, ?_⟩
  intro x s hs K hK ι _ A hcore hrad kap ω hkap0 hkap hω0 hω1 hVω a haM hMa hpos hnear h hweak H
    hHeq hHn
  obtain ⟨Ma, hMa'⟩ := hMa
  have hs16 : 0 < 1.6 * s := by positivity
  have hs4 : 0 < 4 * s := by positivity
  have hΩ : IsOpen (eBall x (1.6 * s)) := isOpen_eBall x hs16
  have hΩ19 : eBall x (1.6 * s) ⊆ eBall x (1.9 * s) :=
    eBall_mono_radius x (by linarith only [hs])
  have hKm : MeasurableSet K := hK.measurableSet
  let H₆ : H1Function (eBall x (1.6 * s)) := H.restrict hΩ hΩ19
  have hHeq6 : EqOn H₆.toFun h.toFun (eBall x (1.6 * s) \ K) :=
    fun y hy => hHeq ⟨hΩ19 hy.1, hy.2⟩
  set Nu : ℝ := (vecLpNorm 2 (eBall x (4 * s) \ K) h.grad).toReal with hNudef
  have hNu0 : 0 ≤ Nu := ENNReal.toReal_nonneg
  have hH6n : (vecLpNorm 2 (eBall x (1.6 * s)) H₆.grad).toReal ≤ Cx * Nu := by
    have h1 := vec_norm_two_mono hΩ19 H.gradMemL2
    have hfin : vecLpNorm 2 (eBall x (4 * s) \ K) h.grad ≠ ⊤ :=
      (gradMemL2On_mono sdiff_subset h.gradMemL2).memLp_vecEuclideanNorm.eLpNorm_ne_top
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hHn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCx0] at h2
    exact h1.trans h2
  obtain ⟨p, J, Jall, hpG, hJG, hHp, hJe, hweakΩ, hpn, hJn, hpJ⟩ :=
    exists_harmonic_vector_data hs hK h a hweak haM hMa' hkap0.le hkap hnear H₆ hHeq6
  have hVω' : (volume (⋃ i, A.ball i)).toReal ≤ ω * (volume (eBall x (1.6 * s))).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (volume_eBall_ne_top x hs16)) hVω
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hω0] at h1
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hcmp x hs hK A hcore hrad H₆ p J Jall hpG hJG hHp hJe
    hweakΩ (Nu := Nu) (T := kap) (ω := ω) (Cx := Cx) hNu0 hkap0.le hω0 hCx0 hpn hJn hpJ hH6n
    hVω'
  have hs155 : 0 < 1.55 * s := by positivity
  have hvol155 : 0 < (volume (eBall x (1.55 * s))).toReal := volume_eBall_toReal_pos x hs155
  set M : ℝ := Ccmp * (Cx * Nu) / Real.sqrt (volume (eBall x (1.55 * s))).toReal with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hεdef : 0 ≤ Ccmp * (1 + Cx) * (kap + ω ^ (1 / (d : ℝ))) * s * Nu := by positivity
  obtain ⟨hmeas, hloc, hweakg, hhess⟩ := hder x hs g hM0 hg1 hg2 hg3
  have hen' := hen x hs hK A hcore hrad h a hweak haM ⟨Ma, hMa'⟩ hpos hkap0.le hkap hnear H₆
    hHeq6 hM0 hεdef hg1 hg2 hg3 hg4
  -- the scale
  set Λ : ℝ := Real.sqrt (volume (eBall x s)).toReal with hΛdef
  have hΛ : 0 < Λ := Real.sqrt_pos.mpr (volume_eBall_toReal_pos x hs)
  have sv : ∀ r : ℝ, 0 < r → Real.sqrt (volume (eBall x (r * s))).toReal = ρ r * Λ :=
    fun r hr => sqrt_volume_eBall x hs hr
  have hvecInd : AEMeasurable (vecIndicator Kᶜ h.grad) (volumeOn (eBall x (4 * s))) :=
    aemeasurable_of_gradMemL2On (gradMemL2On_vecIndicator hKm.compl h.gradMemL2)
  set N : ℝ := (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator Kᶜ h.grad)).toReal with hNdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hNeq : N = Nu / (ρ 4 * Λ) := by
    rw [hNdef, vecAvgLpNorm_toReal _ hvecInd, vecLpNorm_vecIndicator_compl hKm, sv 4 (by norm_num)]
  have hNu_eq : Nu = N * (ρ 4 * Λ) := by
    have := (hρ 4 (by norm_num)).trans_le' le_rfl
    rw [hNeq]; field_simp
  have hMeq : M = cM * N := by
    rw [hMdef, sv 1.55 (by norm_num), hNu_eq]
    have := hρ 1.55 (by norm_num)
    simp only [cM]
    field_simp
  have hε_eq : Ccmp * (1 + Cx) * (kap + ω ^ (1 / (d : ℝ))) * s * Nu / s =
      E3 * (kap + ω ^ (1 / (d : ℝ))) * (N * Λ) := by
    rw [hNu_eq]; simp only [E3]; field_simp
  have hVm : (volume (⋃ i, A.ball i)).toReal ^ (1 / 2 : ℝ) ≤
      Real.sqrt ω * (ρ 1.6 * Λ) := by
    rw [← Real.sqrt_eq_rpow, ← sv 1.6 (by norm_num), ← Real.sqrt_mul hω0]
    exact Real.sqrt_le_sqrt hVω'
  have hPn : (vecLpNorm 2 (eBall x (1.6 * s)) H.grad).toReal ≤ Cx * (N * ρ 4 * Λ) := by
    have : Nu = N * ρ 4 * Λ := by rw [hNu_eq]; ring
    rw [← this]; exact hH6n
  have hfin := harmonic_final_arith hd (Cen := Cen) (cM := cM) (E3 := E3) (ρ16 := ρ 1.6)
    (ρ145 := ρ 1.45) (Cx := Cx) (ρ4 := ρ 4) (Λ := Λ) (N := N) (kap := kap) (ω := ω) (s := s)
    (S := Real.sqrt (∫ y in eBall x (1.45 * s),
          (Kᶜ.indicator (fun y => vecNormSq (h.grad y - classicalGradient g y)) y +
            K.indicator (fun y => vecDot (h.grad y)
              (matVecMul (symmPart (a y)) (h.grad y))) y)))
    (M := M) (Vm := (volume (⋃ i, A.ball i)).toReal ^ (1 / 2 : ℝ))
    (Pn := (vecLpNorm 2 (eBall x (1.6 * s)) H.grad).toReal)
    (ε := Ccmp * (1 + Cx) * (kap + ω ^ (1 / (d : ℝ))) * s * Nu) hCen.le hcM0 hE30
    (hρ 1.6 (by norm_num)) (hρ 1.45 (by norm_num)) hCx0 (hρ 4 (by norm_num)) hΛ hN0 hkap0.le
    hω0 hω1 hMeq hVm ENNReal.toReal_nonneg hPn hε_eq (by
      have := hen'
      rwa [sv 1.6 (by norm_num)] at this)
  have hcMC : cM ≤ C := by
    have : 0 ≤ Cder * cM := by positivity
    have : 0 ≤ Cen * (cM * ρ 1.6 + E3 + Real.sqrt (cM * ρ 1.6 * Cx * ρ 4)) / ρ 1.45 := by
      have := hρ 1.6 (by norm_num); have := hρ 1.45 (by norm_num); positivity
    show cM ≤ 1 + cM + Cder * cM +
      Cen * (cM * ρ 1.6 + E3 + Real.sqrt (cM * ρ 1.6 * Cx * ρ 4)) / ρ 1.45
    linarith only [‹0 ≤ Cder * cM›, this]
  have hderC : Cder * cM ≤ C := by
    have h1 : 0 ≤ cM := hcM0
    have : 0 ≤ Cen * (cM * ρ 1.6 + E3 + Real.sqrt (cM * ρ 1.6 * Cx * ρ 4)) / ρ 1.45 := by
      have := hρ 1.6 (by norm_num); have := hρ 1.45 (by norm_num); positivity
    show Cder * cM ≤ 1 + cM + Cder * cM +
      Cen * (cM * ρ 1.6 + E3 + Real.sqrt (cM * ρ 1.6 * Cx * ρ 4)) / ρ 1.45
    linarith only [h1, this]
  have hCbig : Cen * (cM * ρ 1.6 + E3 + Real.sqrt (cM * ρ 1.6 * Cx * ρ 4)) / ρ 1.45 ≤ C := by
    show _ ≤ 1 + cM + Cder * cM + _
    have : 0 ≤ Cder * cM := by positivity
    linarith only [hcM0, this]
  refine ⟨g, hg1, hg2, hmeas, hloc, hweakg, ?_, ?_, ?_⟩
  · intro y hy
    refine (hg3 y hy).trans ?_
    rw [hMeq]
    exact mul_le_mul_of_nonneg_right hcMC hN0
  · intro y hy ξ
    refine (hhess y hy ξ).trans (mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg _))
    rw [hMeq]
    have hs0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
    calc Cder * s⁻¹ * (cM * N) = (Cder * cM) * (s⁻¹ * N) := by ring
      _ ≤ C * (s⁻¹ * N) := mul_le_mul_of_nonneg_right hderC (mul_nonneg hs0 hN0)
      _ = C * s⁻¹ * N := by ring
  · rw [setAverage_eq, smul_eq_mul, Measure.real, Real.sqrt_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      Real.sqrt_inv, sv 1.45 (by norm_num), inv_mul_eq_div]
    refine hfin.trans ?_
    have hm0 : 0 ≤ ω ^ min (1 / 4 : ℝ) (1 / (d : ℝ)) := Real.rpow_nonneg hω0 _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCbig (by positivity)) hN0

end IsotropicDrift.Construction

end
