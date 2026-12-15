/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Harmonic.NormFacts
public import IsotropicDrift.Proofs.Harmonic.ResidualBound
import IsotropicDrift.Proofs.Harmonic.Pairing
import IsotropicDrift.Proofs.Harmonic.FieldFacts
import IsotropicDrift.Foundations.HarnackCore.BallTools
import PDEFoundation.Sobolev.H1.MeanEnergyOperator

/-!
# The fields in the harmonic approximation

The exterior gradient `1_E ∇h`, the exterior flux `1_E a ∇h` and the bounds on their norms in
terms of `‖1_E ∇h‖_{L²(B_{4s})}` (Section 8).
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.HarnackCore

variable {d : ℕ}

theorem gradMemL2On_vecIndicator {U D : Set (Vec d)} (hD : MeasurableSet D)
    {F : Vec d → Vec d} (hF : GradMemL2On U F) : GradMemL2On U (vecIndicator D F) := by
  intro i
  have : (fun y => vecIndicator D F y i) = D.indicator (fun y => F y i) := by
    funext y
    unfold vecIndicator
    by_cases hy : y ∈ D <;> simp [hy]
  rw [this]
  exact (hF i).indicator hD

/-- The exterior fields of the harmonic approximation and their norms. -/
theorem exists_harmonic_vector_data {x : Vec d} {s : ℝ} (hs : 0 < s) {K : Set (Vec d)}
    (hK : IsClosed K) (h : H1Function (eBall x (4 * s))) (a : Vec d → Mat d)
    (hweakB4 : ∀ ψ : H10Function (eBall x (4 * s)),
      ∫ y in eBall x (4 * s), vecDot (matVecMul (a y) (h.grad y)) (ψ.grad y) = 0)
    (haM : AEStronglyMeasurable a (volume.restrict (eBall x (4 * s))))
    {Ma : ℝ} (hMa : ∀ᵐ y ∂volume.restrict (eBall x (4 * s)), ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a y) ξ) ≤ Ma * vecEuclideanNorm ξ)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 1 / 2)
    (hnear : ∀ᵐ y ∂volume.restrict (eBall x (4 * s) \ K), OpNormLe (a y - 1) T)
    (H : H1Function (eBall x (1.6 * s))) (hHeq : EqOn H.toFun h.toFun (eBall x (1.6 * s) \ K)) :
    ∃ p J Jall : Vec d → Vec d, GradMemL2On (eBall x (1.6 * s)) p ∧
      GradMemL2On (eBall x (1.6 * s)) J ∧
      H.grad =ᵐ[volumeOn (eBall x (1.6 * s) \ K)] p ∧ EqOn J Jall Kᶜ ∧
      (∀ ψ : H10Function (eBall x (1.6 * s)),
        ∫ y in eBall x (1.6 * s), vecDot (Jall y) (ψ.grad y) = 0) ∧
      (vecLpNorm 2 (eBall x (1.6 * s)) p).toReal ≤
        (vecLpNorm 2 (eBall x (4 * s) \ K) h.grad).toReal ∧
      (vecLpNorm 2 (eBall x (1.6 * s)) J).toReal ≤
        2 * (vecLpNorm 2 (eBall x (4 * s) \ K) h.grad).toReal ∧
      (vecLpNorm 2 (eBall x (1.6 * s)) (fun y => p y - J y)).toReal ≤
        T * (vecLpNorm 2 (eBall x (4 * s) \ K) h.grad).toReal := by
  have hs16 : 0 < 1.6 * s := by positivity
  have hs4 : 0 < 4 * s := by positivity
  have hΩ : IsOpen (eBall x (1.6 * s)) := isOpen_eBall x hs16
  have hΩ4 : eBall x (1.6 * s) ⊆ eBall x (4 * s) := eBall_mono_radius x (by linarith only [hs])
  have hKm : MeasurableSet K := hK.measurableSet
  have hμ4 : volumeOn (eBall x (1.6 * s)) ≤ volumeOn (eBall x (4 * s)) :=
    Measure.restrict_mono hΩ4 le_rfl
  obtain ⟨p, hp⟩ : ∃ p : Vec d → Vec d, p = vecIndicator Kᶜ h.grad := ⟨_, rfl⟩
  obtain ⟨Jall, hJall⟩ : ∃ J : Vec d → Vec d, J = fun y => matVecMul (a y) (h.grad y) :=
    ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Vec d → Vec d, J = vecIndicator Kᶜ Jall := ⟨_, rfl⟩
  have hpG4 : GradMemL2On (eBall x (4 * s)) p := by
    rw [hp]; exact gradMemL2On_vecIndicator hKm.compl h.gradMemL2
  have hJallG4 : GradMemL2On (eBall x (4 * s)) Jall := by
    rw [hJall]
    exact memVectorL2On_matVecMul_of_ae_operator_bound (U := eBall x (4 * s)) (a := a)
      (G := h.grad) (delta := max Ma 0) h.gradMemL2 (aestronglyMeasurable_entry haM)
      (le_max_right _ _)
      (hMa.mono fun y hy ξ => (hy ξ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _)))
  have hJG4 : GradMemL2On (eBall x (4 * s)) J := by
    rw [hJ]; exact gradMemL2On_vecIndicator hKm.compl hJallG4
  have hpG := gradMemL2On_mono hΩ4 hpG4
  have hJG := gradMemL2On_mono hΩ4 hJG4
  have hNu : (vecLpNorm 2 (eBall x (1.6 * s)) p).toReal ≤
      (vecLpNorm 2 (eBall x (4 * s) \ K) h.grad).toReal := by
    rw [← vecLpNorm_vecIndicator_compl hKm, ← hp]
    exact vec_norm_two_mono hΩ4 hpG4
  have hpJ : ∀ᵐ y ∂volumeOn (eBall x (1.6 * s)),
      vecEuclideanNorm (p y - J y) ≤ T * vecEuclideanNorm (p y) := by
    have hn := (ae_restrict_iff' ((isOpen_eBall x hs4).measurableSet.diff hKm)).mp hnear
    rw [volumeOn, ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hn] with y hy hyΩ
    by_cases hyK : y ∈ K
    · have hyE : y ∉ Kᶜ := fun h => h hyK
      simp [hp, hJ, vecIndicator, hyE, vecEuclideanNorm_eq_zero_iff.mpr (rfl : (0 : Vec d) = 0)]
    · have hyE : y ∈ Kᶜ := hyK
      have h1 := hy ⟨hΩ4 hyΩ, hyK⟩ (h.grad y)
      have : p y - J y = -(matVecMul (a y - 1) (h.grad y)) := by
        simp only [hp, hJ, hJall, vecIndicator, hyE]
        rw [← matVecMul_sub_one]; simp
      rw [this, vecEuclideanNorm_neg]
      simpa [hp, vecIndicator, hyE] using h1
  have hJp : ∀ᵐ y ∂volumeOn (eBall x (1.6 * s)),
      vecEuclideanNorm (J y) ≤ (1 + T) * vecEuclideanNorm (p y) := by
    filter_upwards [hpJ] with y hy
    have : J y = p y + -(p y - J y) := by abel
    rw [this]
    refine (vecEuclideanNorm_add_le _ _).trans ?_
    rw [vecEuclideanNorm_neg]
    linarith only [hy]
  refine ⟨p, J, Jall, hpG, hJG, ?_, ?_, ?_, hNu, ?_, ?_⟩
  · have hae := harmonic_grad_ae_eq_on (hΩ.sdiff hK) sdiff_subset (sdiff_subset.trans hΩ4)
      H h hHeq
    have hmem := ae_restrict_mem (μ := volume) (hΩ.sdiff hK).measurableSet
    filter_upwards [hae, hmem] with y h1 h2
    rw [h1, hp]
    simp [vecIndicator, h2.2]
  · intro y hy
    rw [hJ]
    simp [vecIndicator, hy]
  · rw [hJall]
    exact harmonic_weak_flux_restrict (isOpen_eBall x hs4) hΩ hΩ4 hweakB4
  · have h1 := vecLpNorm_toReal_le_mul (by linarith only [hT0] : (0 : ℝ) ≤ 1 + T)
      (aemeasurable_of_gradMemL2On hJG) hpG hJp
    have hNu0 : 0 ≤ (vecLpNorm 2 (eBall x (4 * s) \ K) h.grad).toReal := ENNReal.toReal_nonneg
    calc _ ≤ (1 + T) * (vecLpNorm 2 (eBall x (1.6 * s)) p).toReal := h1
      _ ≤ (1 + T) * (vecLpNorm 2 (eBall x (4 * s) \ K) h.grad).toReal :=
          mul_le_mul_of_nonneg_left hNu (by linarith only [hT0])
      _ ≤ 2 * _ := by nlinarith only [hNu0, hT]
  · have h1 := vecLpNorm_toReal_le_mul hT0
      (((aemeasurable_of_gradMemL2On hpG).sub (aemeasurable_of_gradMemL2On hJG))) hpG hpJ
    exact h1.trans (mul_le_mul_of_nonneg_left hNu hT0)

end IsotropicDrift.Construction

end
