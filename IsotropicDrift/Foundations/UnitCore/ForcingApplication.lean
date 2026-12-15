/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import IsotropicDrift.Foundations.UnitCore.ExteriorSobolev
import IsotropicDrift.Foundations.UnitCore.ScaledCorrection

/-!
# Application of additive truncation to the repair force

The correction in Section 13, is supported as a force
on the union of the 4-hat candidate balls off the fixed obstacle.
Zero extension gives the Sobolev input for its zero-trace domain.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift Truncation

/-- Apply the scaled forced correction on the core exterior, using
the exterior Sobolev inequality of the paper and (T2)–(T3). -/
theorem eventually_repair_forcing_application (d : ℕ) (hd : 3 ≤ d)
    (Λ C_count : ℝ) (hΛ : 0 ≤ Λ) (hCount : 0 ≤ C_count) (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ r : ℝ in atTop,
    ∀ (T L ε W₀ A : ℝ), 0 < T → r ≤ T → T ^ (τ / 2) ≤ L →
      0 ≤ ε → ε ≤ 0.0001 * T ^ (-τ) →
      1 ≤ W₀ → W₀ ≤ C_count * Real.log r →
      0 ≤ A → A ≤ r ^ (0.0005 * τ) →
    ∀ (U K : Set (Vec d)), IsOpen U → Bornology.IsBounded U → MeasurableSet K →
    ∀ (J : ℕ) (z : Fin J → Vec d) (ρ : Fin J → ℝ), (J : ℝ) ≤ W₀ →
      (∀ j, 0 < ρ j ∧ 4 * ρ j ≤ 0.01 * r ^ (-(2.25 * τ)) * T) →
      let V := ⋃ j, euclideanBall (z j) (4 * ρ j)
      (∀ w : H1Function (univ : Set (Vec d)),
        (eLpNorm w.toFun (sobolevTwoStar d) (volumeOn Kᶜ)).toReal ≤
          Λ * (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Kᶜ)).toReal) →
    ∀ (a : CoeffField d) (κ M : ℝ), 0 < κ → IsBoundedCoercive a U κ M →
      (∀ᵐ x ∂volumeOn U, x ∉ K → ∀ v : Vec d,
        (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (a x) v)) →
    ∀ F : Vec d → Vec d, MemDriftLpOn U F →
      (∀ᵐ x ∂volumeOn (U ∩ K), F x = 0) →
      (∀ᵐ x ∂volumeOn (U \ V), F x = 0) →
      T ^ (1 / 2 : ℝ) *
        (eLpNorm (fun x => vecEuclideanNorm (F x)) (driftExponent d) (volumeOn U)).toReal ≤
          2 * ε * L ^ (-(5 / 4 : ℝ)) →
    ∀ u : H1Function U, (∀ᵐ x ∂volumeOn U, |u x| ≤ A) →
    ∃ v : H10Function U,
      IsWeakDivergenceFormH10SolutionOn a U v.toH1Function 0 (fun x => u x • F x) ∧
        ∀ᵐ x ∂volumeOn U, |v x| ≤ r ^ (-(2.60 * τ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_exists_scaled_correction d hd Λ C_count hΛ hCount τ hτ] with r hr hcorr
  intro T L ε W₀ A hT hrT hL hε hεT hW₀ hlog hA hAcap U K hU hUb hK J z ρ hJ hρ V hSob
    a κ M hκ ha hsharp F hF hFK hFV hT2 u hUcap
  let E := U \ K
  let Z := E ∩ V
  let aMax := 0.01 * r ^ (-(2.25 * τ)) * T / 4
  have hMax : 0 < aMax := by
    dsimp [aMax]
    exact div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) _)) hT)
      (by norm_num)
  have hMax' : 4 * aMax ≤ 0.01 * r ^ (-(2.25 * τ)) * T := by dsimp [aMax]; linarith
  have hVm : MeasurableSet V := (isOpen_iUnion fun j => isOpen_euclideanBall (z j) (4 * ρ j)).measurableSet
  have hEm : MeasurableSet E := hU.measurableSet.diff hK
  have hZm : MeasurableSet Z := hEm.inter hVm
  have he : ∀ᵐ x ∂volumeOn E, ∀ v : Vec d,
      (1 / 2 : ℝ) * vecNormSq v ≤ vecDot v (matVecMul (symmPart (a x)) v) := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (sdiff_subset : E ⊆ U)) hsharp,
      ae_restrict_mem hEm] with x hx hxe v
    rw [vecDot_matVecMul_symmPart]
    exact hx hxe.2 v
  have hz : ∀ᵐ x ∂volumeOn (U \ Z), F x = 0 := by
    have h₁ := ae_restrict_of_ae ((ae_restrict_iff' (hU.measurableSet.inter hK)).mp hFK)
      (s := U \ Z)
    have h₂ := ae_restrict_of_ae ((ae_restrict_iff' (hU.measurableSet.diff hVm)).mp hFV)
      (s := U \ Z)
    filter_upwards [h₁, h₂, ae_restrict_mem (hU.measurableSet.diff hZm)] with x hx₁ hx₂ hx
    by_cases h : x ∈ K
    · exact hx₁ ⟨hx.1, h⟩
    · exact hx₂ ⟨hx.1, fun hv => hx.2 ⟨⟨hx.1, h⟩, hv⟩⟩
  refine hcorr T L ε aMax W₀ A hT hrT hL hε hεT hMax hMax' hW₀ hlog hA hAcap
    U E Z hU hUb hEm hZm inter_subset_left sdiff_subset J z ρ hJ ?_ inter_subset_right
    a κ M hκ ha he ?_ F hF hz hT2 u hUcap
  · intro j
    exact ⟨(hρ j).1.le, (le_div_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using (hρ j).2)⟩
  · intro w
    apply exterior_sobolev_for_zero_extension hd hU hK hEm Subset.rfl inter_subset_left hSob w
    simp [E, volumeOn]

end IsotropicDrift.Foundations.UnitCore
