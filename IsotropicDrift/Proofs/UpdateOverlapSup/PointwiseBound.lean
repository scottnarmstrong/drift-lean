/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapSup.OscillationStep
public import IsotropicDrift.Proofs.UpdateOverlapSup.OscSup
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The pointwise bound on `B_{ε/9}(y) ∖ 𝒦_n`

Section 11: with `ε = 8R`, the gradient step (Caccioppoli and `t.gradient`), the
oscillation step (`p.extension`(ii) and Morrey) and the half-volume of `B_{ε/9}(y) ∖ H(4)`
(Lemma `l.hierarchy`(c)) give `|u| ≤ C ‖1_{ℝ^d ∖ H(4)} u‖_{L̲²(B_ε(y))}` a.e. on `B_{ε/9}(y) ∖ 𝒦_n`.
The half-volume and `𝒦_n ⊆ H(4)` a.e. are hypotheses about the sets (they hold by
`GeometryFacts.half` and `trialCap_obstacles`).
-/

public section

open MeasureTheory Set Filter PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- **The pointwise bound** (Section 11; see the module docstring). -/
theorem ovSup_pointwise_bound (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      (ovSupKit hd).Standing p → ∀ (Bs₁ Bs₂ : Set (Label d)),
      IsAdmissiblePairBalls p n Bs₁ Bs₂ → obstacleSet Bs₁ ⊆ obstacleSet Bs₂ →
      ∀ (H : Set (Label d)), IsAdmissibleHierarchy T n H →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ obstacleSet Bs₂ → x ∈ overlapHFour H) →
      ∀ (y : Vec d) (R : ℝ), (3 : ℝ) ^ T.mShifted n ≤ 8 * R →
      (∀ β ∈ Bs₂, β.radius ≤ etaExt d * (8 * R / 9)) →
      volume (eBall y (8 * R / 9)) / 2 ≤ volume (eBall y (8 * R / 9) \ overlapHFour H) →
      ∀ {V : Set (Vec d)}, IsOpen V → eBall y (8 * R) ⊆ V →
      ∀ {A : Vec d → Mat d} {μ M : ℝ}, 0 < μ → IsBoundedCoercive A V μ M →
      (∀ᵐ x ∂volume.restrict V, x ∉ obstacleSet Bs₁ → OpNormLe (A x - 1) (2 * K.cEff)) →
      ∀ u : H1Function V,
      (∀ ψ : H10Function V, ∫ x in V, vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) = 0) →
      ∀ {C₀ : ℝ}, 0 ≤ C₀ → (∀ᵐ x ∂volume.restrict (eBall y R), |u.toFun x| ≤ C₀) →
      ∀ᵐ x ∂volume.restrict (eBall y (8 * R / 9) \ obstacleSet Bs₂),
        ‖u.toFun x‖ₑ ≤ ENNReal.ofReal C *
          avgLpNorm 2 (eBall y (8 * R)) ((overlapHFour H)ᶜ.indicator u.toFun) := by
  classical
  obtain ⟨Cg, hCg, hgs⟩ := ovSup_gradient_step hd
  obtain ⟨Co, hCo, hos⟩ := ovSup_oscillation_step hd
  refine ⟨Co * Cg + 2 * 3 ^ d, by positivity, ?_⟩
  refine ForHierarchyScales.mono hgs ?_
  intro K α T hg E η Λ n p hκ Bs₁ Bs₂ hpair hK₁₂ H hH hK₂Z y R hR hrad hhalf V hV hball A μ M hμ hA
    hnear u hsol C₀ hC₀ hbdd
  have hm : (0 : ℝ) < 3 ^ T.mShifted n := by positivity
  have hR0 : 0 < R := by linarith only [hm, hR]
  have hρ : 0 < 8 * R / 9 := by positivity
  have h8 : 0 < 8 * R := by positivity
  have hVR : IsOpen (eBall y R) := Foundations.HarnackCore.isOpen_eBall y hR0
  have hRsub : eBall y R ⊆ V :=
    (Foundations.HarnackCore.eBall_mono_radius y (by linarith only [hR0])).trans hball
  have hK₁Z : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ obstacleSet Bs₁ → x ∈ overlapHFour H := by
    filter_upwards [hK₂Z] with x hx h1 using hx (hK₁₂ h1)
  -- the gradient step
  obtain ⟨hmem, hG⟩ := hg E η Λ n hκ Bs₁ Bs₂ hpair H hH hK₁Z y R hR hV hball hμ hA hnear u hsol
  -- the oscillation step
  have hfix : IsFixedObstacleBalls p n Bs₂ := by
    obtain ⟨H', hH', A', t₁, t₂, L, hA', hA1, hL, ht₁, ht12, ht₂, -, -, hB₂⟩ := hpair
    exact ⟨H', hH', A', t₂, L, hA', hA1, hL, by linarith only [ht₁, ht12], ht₂, hB₂⟩
  let u' : H1Function (eBall y R) := u.restrict hVR hRsub
  obtain ⟨v, hv, hosc⟩ := hos p hκ n Bs₂ hfix y R hR0 hrad u' hC₀ hbdd hmem
  -- the half-volume set
  set ρ : ℝ := 8 * R / 9 with hρdef
  set B := eBall y ρ with hB
  set B₈ := eBall y (8 * R) with hB₈
  set Z := overlapHFour H with hZ
  set P := avgLpNorm 2 B₈ (Zᶜ.indicator u.toFun) with hP
  set G := vecAvgLpNorm ((4 * d : ℕ) : ℝ≥0∞) (eBall y R)
    (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) with hGdef
  have hK₂m : MeasurableSet (obstacleSet Bs₂) := isClosed_closure.measurableSet
  have hZo : IsOpen Z :=
    isOpen_biUnion fun β _ => isOpen_lt
      (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  have hBm : MeasurableSet B := (Foundations.HarnackCore.isOpen_eBall y hρ).measurableSet
  have hB'm : MeasurableSet (B \ obstacleSet Bs₂) := hBm.diff hK₂m
  set G₀ : Set (Vec d) := B \ (Z ∪ obstacleSet Bs₂) with hG₀
  have hG₀m : MeasurableSet G₀ := hBm.diff (hZo.measurableSet.union hK₂m)
  have hG₀B' : G₀ ⊆ B \ obstacleSet Bs₂ := fun x hx => ⟨hx.1, fun h => hx.2 (Or.inr h)⟩
  have hBB₈ : B ⊆ B₈ :=
    Foundations.HarnackCore.eBall_mono_radius y (by rw [hρdef]; linarith only [hR0])
  have hG₀vol : volume B / 2 ≤ volume G₀ := by
    refine hhalf.trans ?_
    have hnull : volume (obstacleSet Bs₂ \ Z) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hK₂Z)
      exact fun hh => hx.2 (hh hx.1)
    calc volume (B \ Z) ≤ volume (G₀ ∪ (obstacleSet Bs₂ \ Z)) := by
          refine measure_mono fun x hx => ?_
          by_cases h : x ∈ obstacleSet Bs₂
          · exact Or.inr ⟨h, hx.2⟩
          · exact Or.inl ⟨hx.1, fun hh => hh.elim hx.2 h⟩
      _ ≤ volume G₀ + volume (obstacleSet Bs₂ \ Z) := measure_union_le _ _
      _ = volume G₀ := by rw [hnull, add_zero]
  have hB0 : volume B ≠ 0 := (Foundations.HarnackCore.volume_eBall_pos y hρ).ne'
  have hBt : volume B ≠ ∞ := Foundations.HarnackCore.volume_eBall_ne_top y hρ
  have hV₈0 : volume B₈ ≠ 0 := (Foundations.HarnackCore.volume_eBall_pos y h8).ne'
  have hV₈t : volume B₈ ≠ ∞ := Foundations.HarnackCore.volume_eBall_ne_top y h8
  have hh : MemLp (Zᶜ.indicator u.toFun) 2 (volume.restrict B₈) :=
    (u.memL2.mono_measure (Measure.restrict_mono_set _ hball)).indicator hZo.measurableSet.compl
  have hP2 := ovSup_avg_two_sq_lintegral hV₈t hh.aestronglyMeasurable
  have hvol : volume B₈ = ENNReal.ofReal (9 ^ d) * volume B := by
    have := Construction.volume_eBall_scale y y hρ h8
    rw [show (8 * R) / ρ = 9 by rw [hρdef]; field_simp] at this
    exact this
  have hYe : ENNReal.ofReal (9 ^ d) = ENNReal.ofReal (3 ^ d) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  set Y := ENNReal.ofReal (3 ^ d) * P with hYdef
  have hY : ∫⁻ x in G₀, ‖u.toFun x‖ₑ ^ 2 ≤ volume B * Y ^ 2 := by
    have h1 : ∫⁻ x in G₀, ‖u.toFun x‖ₑ ^ 2 = ∫⁻ x in G₀, ‖(Zᶜ.indicator u.toFun) x‖ₑ ^ 2 :=
      setLIntegral_congr_fun hG₀m (fun x hx => by
        rw [Set.indicator_of_mem (show x ∈ Zᶜ from fun hz => hx.2 (Or.inl hz))])
    have h2 : ∫⁻ x in G₀, ‖(Zᶜ.indicator u.toFun) x‖ₑ ^ 2 ≤
        ∫⁻ x in B₈, ‖(Zᶜ.indicator u.toFun) x‖ₑ ^ 2 :=
      lintegral_mono_set (fun x hx => hBB₈ hx.1)
    have h3 : ∫⁻ x in B₈, ‖(Zᶜ.indicator u.toFun) x‖ₑ ^ 2 = volume B₈ * P ^ 2 := by
      rw [hP2, ← mul_assoc, ENNReal.mul_inv_cancel hV₈0 hV₈t, one_mul]
    calc ∫⁻ x in G₀, ‖u.toFun x‖ₑ ^ 2 ≤ volume B₈ * P ^ 2 := h1.trans_le (h2.trans_eq h3)
      _ = volume B * Y ^ 2 := by
          rw [hvol, hYe, hYdef, mul_pow]; ring
  have hu : AEMeasurable u.toFun (volume.restrict (B \ obstacleSet Bs₂)) :=
    (u.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set _
      (sdiff_subset.trans (hBB₈.trans hball)))).aemeasurable
  have hbound := ovSup_enorm_le_of_osc (μ := volume) (B := B) (B' := B \ obstacleSet Bs₂)
    (G := G₀) hB'm hG₀m sdiff_subset hG₀B' hB0 hBt hG₀vol hu hv hosc hY
  -- constants
  have hPfin : P ≠ ∞ := ovSup_avg_ne_top hV₈0 hV₈t hh
  have hGfin : G ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPfin) hG
  filter_upwards [hbound] with x hx
  refine hx.trans ?_
  have h1 : ENNReal.ofReal (Co * R * G.toReal) ≤ ENNReal.ofReal (Co * Cg) * P := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hGfin]
    calc ENNReal.ofReal (Co * R) * G ≤ ENNReal.ofReal (Co * R) * (ENNReal.ofReal (Cg / R) * P) :=
          mul_le_mul' le_rfl hG
      _ = ENNReal.ofReal (Co * Cg) * P := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
  calc ENNReal.ofReal (Co * R * G.toReal) + 2 * Y
      ≤ ENNReal.ofReal (Co * Cg) * P + ENNReal.ofReal (2 * 3 ^ d) * P := by
        refine add_le_add h1 (le_of_eq ?_)
        rw [hYdef, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
    _ = ENNReal.ofReal (Co * Cg + 2 * 3 ^ d) * P := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end IsotropicDrift.UpdateOverlap

end
