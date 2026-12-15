/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapSup.PointwiseBound
public import IsotropicDrift.Proofs.UpdateOverlapSup.BallSup
public import IsotropicDrift.Proofs.UpdateOverlapSup.Cover
public import IsotropicDrift.Proofs.UpdateOverlapSup.Interpolation
public import IsotropicDrift.Frozen.Defs.BallUnion
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.UpdateOverlapSup.NormTransfer
import IsotropicDrift.Proofs.UpdateOverlapSup.Restriction
import IsotropicDrift.Proofs.UpdateOverlapSup.Norms
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The one-step estimate of the supremum bound

Section 11: for `1.8 ≤ ϱ < ϱ' ≤ 2`, `γ = ϱ' - ϱ`, `ε = γ S/2 ≥ s`,
`sup_{V_ϱ}|u| ≤ ½ sup_{V_ϱ'}|u| + C γ^{-d/q} X`, `X = ‖1_{E_a} u‖_{L̲^q(V_2)}`, `q = (2d)'`,
`E_a = V_2 ∖ H(3.6)`.  The pointwise bound uses the smaller set `H(4)ᶜ`; as `H(3.6) ⊆ H(4)`,
`‖1_{ℝ^d ∖ H(4)} u‖ ≤ ‖1_{E_a} u‖` on `B_ε(y) ⊆ V_2`.  The proof: the pointwise bound on
`B_{ε/9}(y) ∖ 𝒦_n`, the maximum principle, interpolation and Young's inequality, and a countable
cover of `V_ϱ` by the balls `B_{ε/36}(y)`.  Of the printed condition `ε ≥ s` only
`ε ≥ 9 r_{n-2}` (and that the hierarchy balls are small against `ε`) is used.
-/

public section

open MeasureTheory Set Filter PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- The exponent `q = (2d)' = 2d/(2d-1)` of the printed `X`. -/
@[expose] noncomputable def ovSupQ (d : ℕ) : ℝ := 2 * d / (2 * d - 1)

theorem ovSupQ_pos {d : ℕ} (hd : 2 ≤ d) : 0 < ovSupQ d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold ovSupQ; apply div_pos <;> linarith only [this]

theorem ovSupQ_one_le {d : ℕ} (hd : 2 ≤ d) : 1 ≤ ovSupQ d := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold ovSupQ
  rw [le_div_iff₀ (by linarith only [this])]
  linarith only [this]

theorem ovSupQ_lt_two {d : ℕ} (hd : 2 ≤ d) : ovSupQ d < 2 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold ovSupQ
  rw [div_lt_iff₀ (by linarith only [this])]
  linarith only [this]

/-- The scale constant: the radii of the hierarchy are small against the scale of the step. -/
@[expose] noncomputable def ovSupRadConst (d : ℕ) : ℝ :=
  cRad d * cAttach d * (etaExt d)⁻¹ + 16 * cRad d

/-- Boundedness and coercivity pass to subsets. -/
theorem ovSup_isBoundedCoercive_mono {A : Vec d → Mat d} {V W : Set (Vec d)} {μ M : ℝ}
    (hA : IsBoundedCoercive A V μ M) (hWV : W ⊆ V) : IsBoundedCoercive A W μ M :=
  ⟨fun i j => (hA.meas i j).mono_measure (Measure.restrict_mono_set _ hWV), hA.bound_nonneg,
    ae_mono (Measure.restrict_mono_set _ hWV) hA.bound,
    ae_mono (Measure.restrict_mono_set _ hWV) hA.coercive⟩

/-- Quotient balls are open for every radius. -/
theorem ovSup_isOpen_eBall (x : Vec d) (r : ℝ) : IsOpen (eBall x r) :=
  isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

theorem ovSup_etaExt_pos (hd : 3 ≤ d) : 0 < etaExt d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold etaExt cZero cRad
  have : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  positivity

/-- **The one-step estimate** (Section 11; see the module docstring). -/
theorem ovSup_one_step (hd : 3 ≤ d) :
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
      ∀ (z₀ : Vec d) (S g₀ : ℝ), 0 < S → 0 < g₀ →
      9 * (3 : ℝ) ^ T.mShifted n ≤ g₀ * S / 2 →
      (∀ β ∈ H, ovSupRadConst d * β.radius ≤ g₀ * S / 18) →
      ∀ {A : Vec d → Mat d} {μ M : ℝ}, 0 < μ → IsBoundedCoercive A (eBall z₀ (39 / 10 * S)) μ M →
      (∀ᵐ x ∂volume.restrict (eBall z₀ (39 / 10 * S)), x ∉ obstacleSet Bs₁ →
        OpNormLe (A x - 1) (2 * K.cEff)) →
      ∀ u : H1Function (eBall z₀ (39 / 10 * S)),
      (∀ ψ : H10Function (eBall z₀ (39 / 10 * S)),
        ∫ x in eBall z₀ (39 / 10 * S), vecDot (matVecMul (A x) (u.grad x)) (ψ.grad x) = 0) →
      ∀ ρ ρ' : ℝ, 9 / 5 ≤ ρ → ρ < ρ' → ρ' ≤ 2 → g₀ ≤ ρ' - ρ →
        eLpNorm u.toFun ⊤ (volume.restrict (eBall z₀ (ρ * S))) ≤
          2⁻¹ * eLpNorm u.toFun ⊤ (volume.restrict (eBall z₀ (ρ' * S))) +
            ENNReal.ofReal (C * (ρ' - ρ) ^ (-((d : ℝ) / ovSupQ d))) *
              avgLpNorm (ENNReal.ofReal (ovSupQ d)) (eBall z₀ (2 * S))
                ((eBall z₀ (2 * S) \ ballUnion (3.6 * cRad d) H).indicator u.toFun) := by
  classical
  obtain ⟨C₄, hC₄, hpw⟩ := ovSup_pointwise_bound hd
  obtain ⟨c', hc', hyoung⟩ := ovSup_young (θ := ovSupQ d / 2) (by
      have := ovSupQ_pos (d := d) (by omega); positivity)
    (by have := ovSupQ_lt_two (d := d) (by omega); linarith only [this]) C₄ hC₄.le
  refine ⟨c' * (4 : ℝ) ^ ((d : ℝ) / ovSupQ d), mul_pos hc' (Real.rpow_pos_of_pos (by norm_num) _),
    ?_⟩
  refine ForHierarchyScales.mono (ForHierarchyScales.and hpw (ovSup_ball_sup hd)) ?_
  intro K α T ⟨hpw, hbs⟩ E η Λ n p hκ Bs₁ Bs₂ hpair hK₁₂ H hH hK₂Z hBs₂rad hhalf z₀ S g₀ hS hg₀
    hm hHrad A μ M hμ hA hnear u hsol ρ ρ' hρ hρρ' hρ'2 hg
  set γ : ℝ := ρ' - ρ with hγdef
  have hγ : 0 < γ := by linarith only [hρρ']
  set a : ℝ≥0∞ := eLpNorm u.toFun ⊤ (volume.restrict (eBall z₀ (ρ' * S))) with ha
  by_cases hatop : a = ∞
  · rw [hatop]; simp
  have hθ0 : 0 < ovSupQ d / 2 := by
    have := ovSupQ_pos (d := d) (by omega); positivity
  have hθ1 : ovSupQ d / 2 < 1 := by
    have := ovSupQ_lt_two (d := d) (by omega); linarith only [this]
  set X : ℝ≥0∞ := avgLpNorm (ENNReal.ofReal (ovSupQ d)) (eBall z₀ (2 * S))
    ((eBall z₀ (2 * S) \ ballUnion (3.6 * cRad d) H).indicator u.toFun) with hX
  set r : ℝ := (4 / γ) ^ ((d : ℝ) / ovSupQ d) with hr
  set Tbd : ℝ≥0∞ := ENNReal.ofReal C₄ *
    (a ^ (1 - ovSupQ d / 2) * (ENNReal.ofReal r * X) ^ (ovSupQ d / 2)) with hTbd
  have hV : IsOpen (eBall z₀ (39 / 10 * S)) :=
    Foundations.HarnackCore.isOpen_eBall z₀ (by positivity)
  have hρ'V : eBall z₀ (ρ' * S) ⊆ eBall z₀ (39 / 10 * S) :=
    Foundations.HarnackCore.eBall_mono_radius z₀ (by nlinarith only [hρ'2, hS])
  have hcover : eLpNorm u.toFun ⊤ (volume.restrict (eBall z₀ (ρ * S))) ≤ Tbd := by
    refine ovSup_essSup_of_cover (r := 2 * (γ * S / 16) / 9) (by positivity)
      (u.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set _
        ((Foundations.HarnackCore.eBall_mono_radius z₀
          (by nlinarith only [hρρ', hρ'2, hS, hρ])).trans hρ'V))) ?_
    intro y hy
    set R : ℝ := γ * S / 16 with hRdef
    have hR0 : 0 < R := by positivity
    have h8R : 8 * R = γ * S / 2 := by rw [hRdef]; ring
    have hyn : vecEuclideanNorm (y - z₀) < ρ * S := hy
    have hρS : ρ' * S = ρ * S + γ * S := by rw [hγdef]; ring
    have hγS : 0 < γ * S := mul_pos hγ hS
    have hBερ' : eBall y (8 * R) ⊆ eBall z₀ (ρ' * S) := by
      intro x hx
      have hx' : vecEuclideanNorm (x - y) < 8 * R := hx
      show vecEuclideanNorm (x - z₀) < ρ' * S
      have h := vecEuclideanNorm_add_le (x - y) (y - z₀)
      rw [sub_add_sub_cancel] at h
      linarith only [h, hx', hyn, h8R, hρS, hγS]
    have h2S : ρ' * S ≤ 2 * S := by nlinarith only [hρ'2, hS]
    have hBε2 : eBall y (8 * R) ⊆ eBall z₀ (2 * S) :=
      hBερ'.trans (Foundations.HarnackCore.eBall_mono_radius z₀ h2S)
    have hBεV : eBall y (8 * R) ⊆ eBall z₀ (39 / 10 * S) :=
      hBε2.trans (Foundations.HarnackCore.eBall_mono_radius z₀ (by nlinarith only [hS]))
    have hRε : eBall y R ⊆ eBall y (8 * R) :=
      Foundations.HarnackCore.eBall_mono_radius y (by linarith only [hR0])
    have hVRo : IsOpen (eBall y R) := Foundations.HarnackCore.isOpen_eBall y hR0
    have hRV : eBall y R ⊆ eBall z₀ (39 / 10 * S) := hRε.trans hBεV
    have hubound : ∀ᵐ x ∂volume.restrict (eBall z₀ (ρ' * S)), ‖u.toFun x‖ₑ ≤ a := by
      have hm : AEStronglyMeasurable u.toFun (volume.restrict (eBall z₀ (ρ' * S))) :=
        u.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set _ hρ'V)
      rw [ha, eLpNorm_exponent_top hm]
      exact enorm_ae_le_eLpNormEssSup u.toFun _
    have hC₀ : ∀ᵐ x ∂volume.restrict (eBall y R), |u.toFun x| ≤ a.toReal := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hRε.trans hBερ') hubound] with x hx
      rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hatop] at hx
      simpa [Real.norm_eq_abs] using hx
    -- the scale conditions
    have hg0γ : g₀ * S ≤ γ * S := mul_le_mul_of_nonneg_right hg hS.le
    have hRm : 9 * (3 : ℝ) ^ T.mShifted n ≤ 8 * R := by
      linarith only [hm, hg0γ, h8R]
    have hRm' : (3 : ℝ) ^ T.mShifted n ≤ 8 * R := by
      have h3 : (0 : ℝ) < 3 ^ T.mShifted n := by positivity
      linarith only [hRm, h3]
    have h89 : g₀ * S / 18 ≤ 8 * R / 9 := by linarith only [hg0γ, h8R]
    have hη : 0 < etaExt d := ovSup_etaExt_pos hd
    have hcR : 0 < cRad d := by unfold cRad; positivity
    have hcA : 0 < cAttach d := lt_of_lt_of_le one_pos (Construction.one_le_cAttach d)
    have hrad : ∀ β ∈ Bs₂, β.radius ≤ etaExt d * (8 * R / 9) := by
      intro β hβ
      obtain ⟨β', hβ', hle⟩ := hBs₂rad β hβ
      refine hle.trans ?_
      by_cases hr0 : β'.radius ≤ 0
      · have h1 : cRad d * cAttach d * β'.radius ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_pos hcR hcA).le hr0
        have h2 : 0 ≤ etaExt d * (8 * R / 9) := mul_nonneg hη.le (by linarith only [hR0])
        linarith only [h1, h2]
      · have hr0' : 0 ≤ β'.radius := (not_le.mp hr0).le
        have h1 : cRad d * cAttach d * (etaExt d)⁻¹ * β'.radius ≤ 8 * R / 9 := by
          refine le_trans ?_ ((hHrad β' hβ').trans h89)
          refine mul_le_mul_of_nonneg_right ?_ hr0'
          unfold ovSupRadConst
          linarith only [hcR]
        calc cRad d * cAttach d * β'.radius
            = etaExt d * (cRad d * cAttach d * (etaExt d)⁻¹ * β'.radius) := by
              field_simp
          _ ≤ etaExt d * (8 * R / 9) := mul_le_mul_of_nonneg_left h1 hη.le
    have h16 : ∀ β ∈ H, 16 * (cRad d * β.radius) ≤ 8 * R / 9 := by
      intro β hβ
      by_cases hr0 : β.radius ≤ 0
      · have h1 : cRad d * β.radius ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcR.le hr0
        linarith only [h1, hR0]
      · have hr0' : 0 ≤ β.radius := (not_le.mp hr0).le
        refine le_trans ?_ ((hHrad β hβ).trans h89)
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hr0'
        unfold ovSupRadConst
        have : 0 ≤ cRad d * cAttach d * (etaExt d)⁻¹ :=
          mul_nonneg (mul_pos hcR hcA).le (inv_nonneg.mpr hη.le)
        linarith only [this]
    -- the pointwise bound off the obstacle
    have hpt := hpw E η Λ n hκ Bs₁ Bs₂ hpair hK₁₂ H hH hK₂Z y R hRm' hrad
      (hhalf y (8 * R / 9) (by positivity) h16) hV hBεV hμ hA hnear u hsol
      ENNReal.toReal_nonneg hC₀
    -- interpolation
    set Z := overlapHFour H with hZ
    set P := avgLpNorm 2 (eBall y (8 * R)) (Zᶜ.indicator u.toFun) with hPdef
    set Ea := eBall z₀ (2 * S) \ ballUnion (3.6 * cRad d) H with hEa
    set v := Ea.indicator u.toFun with hvdef
    have hEam : MeasurableSet Ea :=
      (Foundations.HarnackCore.isOpen_eBall z₀ (by positivity)).measurableSet.diff
        (isOpen_biUnion fun β _ => ovSup_isOpen_eBall β.center _).measurableSet
    have h8R0 : 0 < 8 * R := by positivity
    have hP : P ≤ avgLpNorm 2 (eBall y (8 * R)) v := by
      have hZo : IsOpen Z :=
        isOpen_biUnion fun β _ => ovSup_isOpen_eBall β.center _
      have hm : AEStronglyMeasurable (Zᶜ.indicator u.toFun)
          ((volume (eBall y (8 * R)))⁻¹ • volume.restrict (eBall y (8 * R))) :=
        ((u.memL2.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono_set _ hBεV)).indicator hZo.measurableSet.compl).smul_measure _
      refine eLpNorm_mono_ae hm (Measure.ae_smul_measure ?_ _)
      filter_upwards [ae_restrict_mem
        (Foundations.HarnackCore.isOpen_eBall y h8R0).measurableSet] with x hx
      by_cases hxZ : x ∈ Z
      · rw [Set.indicator_of_notMem (show x ∉ Zᶜ from fun h => h hxZ), norm_zero]
        exact norm_nonneg _
      · have hxE : x ∈ Ea := by
          refine ⟨hBε2 hx, fun h => hxZ ?_⟩
          obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp h
          refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
          have hxβ' : vecEuclideanNorm (x - β.center) < 3.6 * cRad d * β.radius := hxβ
          show vecEuclideanNorm (x - β.center) < 4 * (cRad d * β.radius)
          have h0 : 0 < 3.6 * cRad d * β.radius := (vecEuclideanNorm_nonneg _).trans_lt hxβ'
          have hr0 : 0 < β.radius :=
            pos_of_mul_pos_right h0 (by positivity)
          have h1 : 0 < cRad d * β.radius := mul_pos hcR hr0
          linarith only [hxβ', h1]
        rw [hvdef, Set.indicator_of_mem (show x ∈ Zᶜ from hxZ), Set.indicator_of_mem hxE]
    have hvm : AEStronglyMeasurable v (volume.restrict (eBall y (8 * R))) :=
      (u.memL2.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono_set _ hBεV)).indicator hEam
    have hva : ∀ᵐ x ∂volume.restrict (eBall y (8 * R)), ‖v x‖ₑ ≤ a := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hBερ' hubound] with x hx
      exact (enorm_indicator_le_enorm_self u.toFun x).trans hx
    have hint := ovSup_avg_interpolation h8R0 (show 0 < 2 * S by positivity) hBε2
      (ovSupQ_pos (d := d) (by omega)) (ovSupQ_lt_two (d := d) (by omega)) hvm hva
    have hratio : 2 * S / (8 * R) = 4 / γ := by
      rw [h8R]; field_simp; ring
    rw [hratio] at hint
    have hPT : ENNReal.ofReal C₄ * P ≤ Tbd := mul_le_mul' le_rfl (hP.trans hint)
    -- the maximum principle near the obstacle
    have hAR : IsBoundedCoercive A (eBall y R) μ M := ovSup_isBoundedCoercive_mono hA hRV
    exact hbs n H hH y R hRm hμ hAR (u.restrict hVRo hRV)
      (ovSup_restrict_solution hV hVRo hRV u hsol) (Kobs := obstacleSet Bs₂)
      isClosed_closure.measurableSet hK₂Z Tbd (hpt.mono fun x hx => hx.trans hPT)
  have hyg := hyoung a (ENNReal.ofReal r * X)
  calc eLpNorm u.toFun ⊤ (volume.restrict (eBall z₀ (ρ * S))) ≤ Tbd := hcover
    _ ≤ 2⁻¹ * a + ENNReal.ofReal c' * (ENNReal.ofReal r * X) := hyg
    _ = 2⁻¹ * a + ENNReal.ofReal ((c' * (4 : ℝ) ^ ((d : ℝ) / ovSupQ d)) *
          γ ^ (-((d : ℝ) / ovSupQ d))) * X := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc'.le]
        congr 3
        rw [hr, Real.div_rpow (by norm_num) hγ.le, Real.rpow_neg hγ.le, div_eq_mul_inv, mul_assoc]

end IsotropicDrift.UpdateOverlap

end
