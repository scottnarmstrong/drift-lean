/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapSup.Scales
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The supremum bound on `V_{1.8}`

Section 11: iterating the one-step estimate along `ϱ_i = 2 - 0.2 μ^i`, `μ = 2^{-q/(2d)}`,
over `i < N = ⌈2 log₂ (1+l)⌉` gives
`sup_{V_{1.8}} |u| ≤ C X + (1+l)^{-2} sup_{V_2} |u|`, `X = ‖1_{E_a} u‖_{L̲^q(V_2)}`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- **The iterated supremum bound** (Section 11). -/
theorem ovSup_sup_bound (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      (ovSupKit hd).Standing p → ∀ (Bs₁ Bs₂ : Set (Label d)),
      IsAdmissiblePairBalls p n Bs₁ Bs₂ → obstacleSet Bs₁ ⊆ obstacleSet Bs₂ →
      ∀ (H : Set (Label d)), IsAdmissibleHierarchy T n H →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ obstacleSet Bs₂ → x ∈ overlapHFour H) →
      (∀ β ∈ Bs₂, ∃ β' ∈ H, β.radius ≤ cRad d * cAttach d * β'.radius) →
      (∀ (y : Vec d) (s : ℝ), 0 < s → (∀ β ∈ H, 16 * (cRad d * β.radius) ≤ s) →
        volume (eBall y s) / 2 ≤ volume (eBall y s \ overlapHFour H)) →
      ∀ (z₀ : Vec d) (S l : ℝ), 0 < S → 0 ≤ l →
      9 * (3 : ℝ) ^ T.mShifted n ≤ ovSupGap d l * S / 2 →
      (∀ β ∈ H, ovSupRadConst d * β.radius ≤ ovSupGap d l * S / 18) →
      ∀ {A : Vec d → Mat d} {μ M : ℝ}, 0 < μ → IsBoundedCoercive A (eBall z₀ (39 / 10 * S)) μ M →
      (∀ᵐ x ∂volume.restrict (eBall z₀ (39 / 10 * S)), x ∉ obstacleSet Bs₁ →
        OpNormLe (A x - 1) (2 * K.cEff)) →
      ∀ u : H1Function (eBall z₀ (39 / 10 * S)),
      (∀ ψ : H10Function (eBall z₀ (39 / 10 * S)),
        ∫ x in eBall z₀ (39 / 10 * S), vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) = 0) →
        eLpNorm u.toFun ⊤ (volume.restrict (eBall z₀ (9 / 5 * S))) ≤
          ENNReal.ofReal C *
              avgLpNorm (ENNReal.ofReal (ovSupQ d)) (eBall z₀ (2 * S))
                ((eBall z₀ (2 * S) \ ballUnion (3.6 * cRad d) H).indicator u.toFun) +
            ENNReal.ofReal (1 / (1 + l) ^ 2) *
              eLpNorm u.toFun ⊤ (volume.restrict (eBall z₀ (2 * S))) := by
  obtain ⟨C₁, hC₁, hstep⟩ := ovSup_one_step hd
  have he := ovSup_exponent_pos (d := d) (by omega)
  set e : ℝ := (d : ℝ) / ovSupQ d with hedef
  have hμ1 : 0 < 1 - overlapRatio e := by linarith only [overlapRatio_lt_one he]
  have hCit : 0 < overlapIterConst e := by
    unfold overlapIterConst
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨overlapIterConst e * C₁, mul_pos hCit hC₁, ?_⟩
  refine ForHierarchyScales.mono hstep ?_
  intro K α T hstep E η Λ n p hκ Bs₁ Bs₂ hpair hK₁₂ H hH hK₂Z hBs₂rad hhalf z₀ S l hS hl hm hrad
    A μ M hμ hA hnear u hsol
  have hg₀ : 0 < ovSupGap d l := by
    unfold ovSupGap
    rw [← hedef]
    exact mul_pos (mul_pos (by norm_num) hμ1)
      (Real.rpow_pos_of_pos (by linarith only [hl]) _)
  set X : ℝ≥0∞ := avgLpNorm (ENNReal.ofReal (ovSupQ d)) (eBall z₀ (2 * S))
    ((eBall z₀ (2 * S) \ ballUnion (3.6 * cRad d) H).indicator u.toFun) with hX
  set F : ℝ → ℝ≥0∞ := fun ρ => eLpNorm u.toFun ⊤ (volume.restrict (eBall z₀ (ρ * S))) with hF
  have hmono : ∀ ρ ρ' : ℝ, 9 / 5 ≤ ρ → ρ ≤ ρ' → ρ' ≤ 2 → F ρ ≤ F ρ' := by
    intro ρ ρ' _ h _
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _
      (Foundations.HarnackCore.eBall_mono_radius z₀ (mul_le_mul_of_nonneg_right h hS.le)))
  have hstep' : ∀ ρ ρ' : ℝ, 9 / 5 ≤ ρ → ρ < ρ' → ρ' ≤ 2 → ovSupGap d l ≤ ρ' - ρ →
      F ρ ≤ 2⁻¹ * F ρ' + ENNReal.ofReal (C₁ * (ρ' - ρ) ^ (-e)) * X := by
    intro ρ ρ' h1 h2 h3 h4
    exact hstep E η Λ n hκ Bs₁ Bs₂ hpair hK₁₂ H hH hK₂Z hBs₂rad hhalf z₀ S (ovSupGap d l) hS hg₀
      hm hrad hμ hA hnear u hsol ρ ρ' h1 h2 h3 h4
  have hgap : ∀ i < ⌈2 * Real.logb 2 (1 + l)⌉₊,
      ovSupGap d l ≤ overlapRadius (overlapRatio e) (i + 1) - overlapRadius (overlapRatio e) i :=
    fun i hi => overlap_gap_ge he hl hi
  have h := overlap_iteration he hC₁.le X F hmono hstep' _ hgap
  refine h.trans (add_le_add le_rfl ?_)
  exact mul_le_mul' (overlap_pow_half_le hl) le_rfl

end IsotropicDrift.UpdateOverlap

end
