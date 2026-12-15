/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Proofs.UpdateOverlapSup.GradientStep
public import IsotropicDrift.Proofs.UpdateOverlapSup.CutExtension
import IsotropicDrift.Foundations.Scaling.MorreyBall
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Hierarchy.Volume
import PDEFoundation.Sobolev.Ch4.Cutoff

/-!
# The oscillation step: `p.extension`(ii) and Morrey's inequality

Section 11: `u` is bounded on `B_R(y)` with `1_{ℝ^d ∖ 𝒦_n} ∇u ∈ L^{4d}(B_R(y))`; cut off
`u` at radius `1.05 ρ`–`1.1 ρ`, `ρ = 8R/9`, extend by zero to `(𝒦_n)ᶜ`, apply the extension of
`p.extension`(ii) on `B_ρ(y)` (the balls of `𝒦_n` are small: radius at most `η_ext ρ`), and Morrey's
inequality on `B_ρ(y)`.  The result is a representative `v` of `u` on `B_ρ(y) ∖ 𝒦_n`
whose oscillation on `B_ρ(y)` is at most `C R ‖1_{ℝ^d ∖ 𝒦_n} ∇u‖_{L̲^{4d}(B_R(y))}`.
-/

public section

open MeasureTheory Set Filter PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- A function equal to `1` on an open ball has zero classical gradient there. -/
theorem ovSup_gradient_zero_of_eq_one {η : Vec d → ℝ} {y : Vec d} {r : ℝ}
    (h : ∀ x, vecEuclideanNorm (x - y) < r → η x = 1) {x : Vec d}
    (hx : vecEuclideanNorm (x - y) < r) : classicalGradient η x = 0 := by
  have hopen : IsOpen {z : Vec d | vecEuclideanNorm (z - y) < r} :=
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hconst : η =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with z hz using h z hz
  funext i
  rw [classicalGradient_apply, hconst.fderiv_eq, fderiv_const_apply]
  rfl

/-- **The oscillation step** (Section 11; see the module docstring). -/
theorem ovSup_oscillation_step (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ConstructionParams d), (ovSupKit hd).Standing p →
      ∀ (n : ℕ) (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
      ∀ (y : Vec d) (R : ℝ), 0 < R → (∀ β ∈ Bs, β.radius ≤ etaExt d * (8 * R / 9)) →
      ∀ (u : H1Function (eBall y R)) {C₀ : ℝ}, 0 ≤ C₀ →
      (∀ᵐ x ∂volume.restrict (eBall y R), |u.toFun x| ≤ C₀) →
      VecMemLp (4 * d : ℕ) (eBall y R) (vecIndicator (obstacleSet Bs)ᶜ u.grad) →
      ∃ v : Vec d → ℝ,
        v =ᵐ[volume.restrict (eBall y (8 * R / 9) \ obstacleSet Bs)] u.toFun ∧
        ∀ x ∈ eBall y (8 * R / 9), ∀ x' ∈ eBall y (8 * R / 9),
          |v x - v x'| ≤ C * R *
            (vecAvgLpNorm (4 * d : ℕ) (eBall y R)
              (vecIndicator (obstacleSet Bs)ᶜ u.grad)).toReal := by
  classical
  set κE := (p_extension hd).choose with hκE
  set ext := (p_extension hd).choose_spec.choose with hext
  have hExt : ∀ p, ExtSpec κE p ext := (p_extension hd).choose_spec.choose_spec
  have hd0 : 0 < d := by omega
  have hd2 : 2 ≤ d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hp : (d : ℝ) < ((4 * d : ℕ) : ℝ) := by push_cast; linarith only [hdR]
  obtain ⟨CM, hCM, hMorrey⟩ := Foundations.Scaling.exists_holder_on_ball_of_w1p hd2 hp
  set V₁ : ℝ := (volume (eBall (0 : Vec d) 1)).toReal with hV₁def
  have hV₁ : 0 < V₁ := ENNReal.toReal_pos
    (Foundations.HarnackCore.volume_eBall_pos _ one_pos).ne'
    (Foundations.HarnackCore.volume_eBall_ne_top _ one_pos)
  have hκC : 0 < κE.C := zero_lt_one.trans_le κE.one_le_C
  refine ⟨CM * κE.C * V₁ ^ (1 / ((4 * d : ℕ) : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 4), by positivity, ?_⟩
  intro p hκ n Bs hfix y R hR hrad u C₀ hC₀ hbdd hgrad
  set ρ : ℝ := 8 * R / 9 with hρdef
  have hρ : 0 < ρ := by positivity
  have hVR : IsOpen (eBall y R) := Foundations.HarnackCore.isOpen_eBall y hR
  have hρR : ρ ≤ R := by rw [hρdef]; linarith only [hR]
  -- the cut-off
  have hr12 : 1.05 * ρ < 1.1 * ρ := by linarith only [hρ]
  have hr2R : 1.1 * ρ < R := by rw [hρdef]; linarith only [hR]
  have hr2 : (0 : ℝ) ≤ 1.1 * ρ := by positivity
  set η := radialCutoff y (1.05 * ρ) (1.1 * ρ) with hηdef
  have hηLip := radialCutoff_eucLip y hr12
  have hL : (0 : ℝ) ≤ (1.1 * ρ - 1.05 * ρ)⁻¹ := by
    have : 0 < 1.1 * ρ - 1.05 * ρ := by linarith only [hρ]
    positivity
  have h01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x =>
    ⟨radialCutoff_nonneg y _ _ x, radialCutoff_le_one y _ _ x⟩
  have hηc : HasCompactSupport η := hasCompactSupport_radialCutoff y hr12 hr2
  have hηsub : tsupport η ⊆ eBall y R := by
    intro x hx
    have := tsupport_radialCutoff_subset y hr12 hr2 hx
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr2] at this
    exact lt_of_le_of_lt this hr2R
  have hη1 : ∀ x, vecEuclideanNorm (x - y) < 1.05 * ρ → η x = 1 := fun x hx =>
    radialCutoff_eq_one hr12 hx.le
  have hK : IsClosed (obstacleSet Bs) := isClosed_closure
  obtain ⟨w, hwf, hwg⟩ := ovSup_cutoff_w1p hVR hK u hC₀ hgrad hbdd hηLip hL h01 hηc hηsub
  -- the extension
  obtain ⟨hext1, -, -, -, -, -, -, hii, -⟩ := hExt p (ovSupKit_standing_extension hd hκ) n Bs hfix
  have hradcond : ∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall y ρ).Nonempty →
      β.radius ≤ etaExt d * ρ := fun β hβ _ => hrad β hβ
  have hq : ((4 * d : ℕ) : ℝ≥0∞) ∈ extExponents d :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨DT, hDTweak, hTmem, hDTmem, hDTnorm, -⟩ := (hii y ρ hρ hradcond).2 _ hq w
  -- Morrey on `B_ρ(y)`
  set q' : ℝ := ((4 * d : ℕ) : ℝ) with hq'def
  have hq' : ENNReal.ofReal q' = ((4 * d : ℕ) : ℝ≥0∞) := ENNReal.ofReal_natCast _
  have hball : eBall y ρ = euclideanBall y ρ := Foundations.HarnackCore.eBall_eq_euclideanBall y hρ
  let W : W1pFunction (euclideanBall y ρ) (ENNReal.ofReal q') :=
    { toFun := ext Bs w.toFun
      grad := DT
      memLp := by
        rw [hq', ← hball]
        exact hTmem.mono_measure Measure.restrict_le_self
      gradMemLp := fun i => by
        rw [hq', ← hball]
        exact (hDTmem i).mono_measure (Measure.restrict_mono_set _ (subset_univ _))
      hasWeakGradient := fun i => by
        rw [← hball]
        exact (hDTweak i).restrict (Foundations.HarnackCore.isOpen_eBall y hρ) (subset_univ _) }
  obtain ⟨v, hv, hH⟩ := hMorrey y ρ hρ W
  have hmeasB : MeasurableSet (eBall y ρ) :=
    (Foundations.HarnackCore.isOpen_eBall y hρ).measurableSet
  have hBρR : eBall y ρ ⊆ eBall y R := Foundations.HarnackCore.eBall_mono_radius y hρR
  refine ⟨v, ?_, ?_⟩
  · have h1 : v =ᵐ[volume.restrict (eBall y ρ)] ext Bs w.toFun := by
      rw [hball]; exact hv
    have h2 : ∀ x ∈ eBall y ρ \ obstacleSet Bs, ext Bs w.toFun x = u.toFun x := by
      rintro x ⟨hx, hxK⟩
      rw [hext1 w.toFun x hxK, hwf, Set.indicator_of_mem (hBρR hx)]
      have : η x = 1 := hη1 x (lt_of_lt_of_le hx (by rw [hρdef]; linarith only [hR]))
      rw [show radialCutoff y (1.05 * ρ) (1.1 * ρ) x = 1 from this, one_mul]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset h1,
      ae_restrict_mem (hmeasB.diff hK.measurableSet)] with x hx hxm
    rw [hx, h2 x hxm]
  · intro x hx x' hx'
    have hxb : x ∈ euclideanBall y ρ := hball ▸ hx
    have hx'b : x' ∈ euclideanBall y ρ := hball ▸ hx'
    have hH' := hH x hxb x' hx'b
    set g₁ := vecIndicator (obstacleSet Bs)ᶜ u.grad with hg₁
    set N : ℝ≥0∞ := vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) (eBall y R) g₁ with hN
    have hNfin : N ≠ ∞ := by
      have hm : MemLp (fun x => vecEuclideanNorm (g₁ x)) ((4 * d : ℕ) : ℝ≥0∞)
          (volume.restrict (eBall y R)) :=
        GradMemLpOn.memLp_vecEuclideanNorm (show GradMemLpOn (eBall y R) _ g₁ from hgrad)
      exact hm.eLpNorm_ne_top
    have hB105 : eBall y (1.05 * ρ) ⊆ eBall y R :=
      Foundations.HarnackCore.eBall_mono_radius y (by rw [hρdef]; linarith only [hR])
    have hDT : vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) (eBall y ρ) DT ≤ ENNReal.ofReal κE.C * N := by
      refine hDTnorm.trans (mul_le_mul' le_rfl ?_)
      unfold vecLpNorm
      have hae : (fun x => vecEuclideanNorm (w.grad x)) =ᵐ[volume.restrict
          (eBall y (1.05 * ρ) \ obstacleSet Bs)] fun x => vecEuclideanNorm (g₁ x) := by
        have hm105 : MeasurableSet (eBall y (1.05 * ρ)) :=
          (Foundations.HarnackCore.isOpen_eBall y (by positivity)).measurableSet
        filter_upwards [ae_restrict_mem (hm105.diff hK.measurableSet)] with x hx
        have hxB : x ∈ eBall y R := hB105 hx.1
        have hgz : classicalGradient η x = 0 := ovSup_gradient_zero_of_eq_one hη1 hx.1
        have hη' : η x = 1 := hη1 x hx.1
        have hg1x : g₁ x = u.grad x := by simp [hg₁, vecIndicator, hx.2]
        rw [hwg x, Set.indicator_of_mem hxB, hg1x]
        show vecEuclideanNorm (η x • u.grad x + u.toFun x • classicalGradient η x) = _
        rw [hη', hgz, one_smul, smul_zero, add_zero]
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (sdiff_subset.trans hB105))
    have hMe : eLpNorm (fun x => vecEuclideanNorm (DT x)) (ENNReal.ofReal q')
        (volumeOn (euclideanBall y ρ)) =
          vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) (eBall y ρ) DT := by
      rw [hq', ← hball]; rfl
    have hMwrite : (eLpNorm (fun x => vecEuclideanNorm (W.grad x)) (ENNReal.ofReal q')
        (volumeOn (euclideanBall y ρ))) = vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) (eBall y ρ) DT := hMe
    rw [hMwrite] at hH'
    have hDTreal : (vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) (eBall y ρ) DT).toReal ≤ κE.C * N.toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNfin) hDT
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκC.le] at this
    have hVt : volume (eBall y R) ≠ ∞ := Foundations.HarnackCore.volume_eBall_ne_top y hR
    have hV0 : volume (eBall y R) ≠ 0 := (Foundations.HarnackCore.volume_eBall_pos y hR).ne'
    have hvR : (volume (eBall y R)).toReal = V₁ * R ^ d := by
      have := Construction.volume_eBall_scale (0 : Vec d) y one_pos hR
      rw [div_one] at this
      rw [this, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
    have hVR0 : 0 < (volume (eBall y R)).toReal := ENNReal.toReal_pos hV0 hVt
    set G := vecAvgLpNorm ((4 * d : ℕ) : ℝ≥0∞) (eBall y R) g₁ with hG
    have ht : (1 / ((4 * d : ℕ) : ℝ≥0∞)).toReal = 1 / q' := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
    have hGN : G.toReal = ((volume (eBall y R)).toReal)⁻¹ ^ (1 / q') * N.toReal := by
      have h := Foundations.PoincareForms.avgLpNorm_eq_mul_eLpNorm ((4 * d : ℕ) : ℝ≥0∞) hVt
        (fun x => vecEuclideanNorm (g₁ x))
      have : G = (volume (eBall y R))⁻¹ ^ (1 / ((4 * d : ℕ) : ℝ≥0∞)).toReal * N := h
      rw [this, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv, ht]
    have hNG : N.toReal = ((volume (eBall y R)).toReal) ^ (1 / q') * G.toReal := by
      rw [hGN, ← mul_assoc, ← Real.mul_rpow hVR0.le (inv_nonneg.mpr hVR0.le),
        mul_inv_cancel₀ hVR0.ne', Real.one_rpow, one_mul]
    have hα : 1 - (d : ℝ) / q' = 3 / 4 := by
      rw [hq'def]; push_cast; field_simp; norm_num
    have hnorm : vecEuclideanNorm (x - x') ≤ 2 * R := by
      have h := vecEuclideanNorm_add_le (x - y) (y - x')
      rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm y x'] at h
      have h1 : vecEuclideanNorm (x - y) < ρ := hx
      have h2 : vecEuclideanNorm (x' - y) < ρ := hx'
      linarith only [h, h1, h2, hρR]
    have hpow : vecEuclideanNorm (x - x') ^ (1 - (d : ℝ) / q') ≤ (2 * R) ^ ((3 : ℝ) / 4) := by
      rw [hα]; exact Real.rpow_le_rpow (vecEuclideanNorm_nonneg _) hnorm (by norm_num)
    have hVt' : ((volume (eBall y R)).toReal) ^ (1 / q') = V₁ ^ (1 / q') * R ^ ((1 : ℝ) / 4) := by
      rw [hvR, Real.mul_rpow hV₁.le (pow_nonneg hR.le d), ← Real.rpow_natCast R d,
        ← Real.rpow_mul hR.le]
      congr 2
      rw [hq'def]; push_cast; field_simp
    have h2R : (2 * R) ^ ((3 : ℝ) / 4) = (2 : ℝ) ^ ((3 : ℝ) / 4) * R ^ ((3 : ℝ) / 4) :=
      Real.mul_rpow (by norm_num) hR.le
    have hRR : R ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 4) = R := by
      rw [← Real.rpow_add hR]; norm_num
    have hDTnn : 0 ≤ (vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) (eBall y ρ) DT).toReal := ENNReal.toReal_nonneg
    calc |v x - v x'|
        ≤ CM * (vecLpNorm ((4 * d : ℕ) : ℝ≥0∞) (eBall y ρ) DT).toReal *
            vecEuclideanNorm (x - x') ^ (1 - (d : ℝ) / q') := hH'
      _ ≤ CM * (κE.C * N.toReal) * (2 * R) ^ ((3 : ℝ) / 4) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hDTreal hCM.le) hpow
            (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _) (by positivity)
      _ = (CM * κE.C * V₁ ^ (1 / ((4 * d : ℕ) : ℝ)) * (2 : ℝ) ^ ((3 : ℝ) / 4)) * R * G.toReal := by
          rw [hNG, hVt', h2R]
          have : CM * (κE.C * (V₁ ^ (1 / q') * R ^ ((1 : ℝ) / 4) * G.toReal)) *
              ((2 : ℝ) ^ ((3 : ℝ) / 4) * R ^ ((3 : ℝ) / 4)) =
              (CM * κE.C * V₁ ^ (1 / q') * (2 : ℝ) ^ ((3 : ℝ) / 4)) *
                (R ^ ((1 : ℝ) / 4) * R ^ ((3 : ℝ) / 4)) * G.toReal := by ring
          rw [this, hRR]

end IsotropicDrift.UpdateOverlap

end
