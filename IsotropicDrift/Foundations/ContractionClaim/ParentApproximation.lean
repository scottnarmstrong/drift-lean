/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ContractionClaim.ExteriorEnergy
public import PDEFoundation.PDE.HarmonicDerivativeBounds
import PDEFoundation.Sobolev.H1.Pairing
import PDEFoundation.Measure.BallVolume
import Mathlib.Tactic.Linarith

/-! # Weighted harmonic approximation on the inner ball

The paper, Section 10 of an earlier version and
Section 8 of an earlier version. The approximation uses the classical gradient.
The port uses the current closed obstacle and the square of the printed
smallness factor in the comparison on the smaller ball.
-/

public section

open MeasureTheory PDE Set Matrix
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator ContDiff

namespace IsotropicDrift.Foundations.ContractionClaim

open PoincareForms

private theorem sq_norm_add_le {d : ℕ} (u v : Vec d) :
    vecEuclideanNorm (u + v) ^ 2 ≤
      2 * (vecEuclideanNorm u ^ 2 + vecEuclideanNorm v ^ 2) := by
  exact (pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_add_le u v) 2).trans
    (by nlinarith only [sq_nonneg (vecEuclideanNorm u - vecEuclideanNorm v)])

private theorem sq_weighted_sub_le {d : ℕ} {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    {a : Mat d} (hclose : MatOpNormLE (a - 1) κ) (ha : (symmPart a).PosSemidef)
    (v g : Vec d) :
    vecEuclideanNorm (CFC.sqrt (symmPart a) *ᵥ v - g) ^ 2 ≤
      8 * vecEuclideanNorm (v - g) ^ 2 + 2 * κ ^ 2 * vecEuclideanNorm g ^ 2 := by
  let S := CFC.sqrt (symmPart a)
  have hEq : S *ᵥ v - g = S *ᵥ (v - g) + (S - 1) *ᵥ g := by
    rw [mulVec_sub, sub_mulVec, one_mulVec]
    abel
  have h₁ := (vecEuclideanNorm_sq_sqrt_symmPart_bounds hκ hclose ha (v - g)).2
  have h₂ := matOpNormLE_sqrt_symmPart_sub_one hκ₀ hclose ha g
  have hs₁ := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) h₁ 2
  have hs₂ := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) h₂ 2
  rw [mul_pow] at hs₁ hs₂
  change vecEuclideanNorm ((S - 1) *ᵥ g) ^ 2 ≤ κ ^ 2 * vecEuclideanNorm g ^ 2 at hs₂
  rw [hEq]
  have ht := sq_norm_add_le (S *ᵥ (v - g)) ((S - 1) *ᵥ g)
  linarith only [ht, hs₁, hs₂]

private theorem integralAverage_ball_le {d : ℕ} {w : Vec d} {s t : ℝ}
    (hs : 0 < s) (ht : s ≤ t) {f : Vec d → ℝ}
    (hf : IntegrableOn f (euclideanBall w t)) (hf₀ : ∀ x, 0 ≤ f x) :
    integralAverage (euclideanBall w s) f ≤
      (t / s) ^ d * integralAverage (euclideanBall w t) f := by
  have hvol := volume_euclideanBall_toReal_div_eq_div_pow w w hs (hs.trans_le ht)
  have hVs := volume_euclideanBall_toReal_pos w hs
  have hVt := volume_euclideanBall_toReal_pos w (hs.trans_le ht)
  have hmono := setIntegral_mono_set hf (Filter.Eventually.of_forall hf₀)
    (Filter.Eventually.of_forall (euclideanBall_mono hs.le ht))
  rw [integralAverage, integralAverage, ← hvol]
  rw [show (volume (euclideanBall w t)).toReal / (volume (euclideanBall w s)).toReal *
    ((volume (euclideanBall w t)).toReal⁻¹ * ∫ x in euclideanBall w t, f x) =
    (volume (euclideanBall w s)).toReal⁻¹ * ∫ x in euclideanBall w t, f x by field_simp]
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hVs.le)

private theorem square_smallness_le {d : ℕ} {κ θ : ℝ} (hθ : 0 ≤ θ) :
    (κ + θ ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) ^ 2 ≤
      2 * (κ ^ 2 + θ ^ min (1 / 2 : ℝ) (2 / (d : ℝ))) := by
  let a := min (1 / 4 : ℝ) (1 / (d : ℝ))
  have he : a * (2 : ℝ) = min (1 / 2 : ℝ) (2 / (d : ℝ)) := by
    rw [show a * 2 = 2 * a by ring, show a = min (1 / 4 : ℝ) (1 / (d : ℝ)) from rfl,
      mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1 <;> ring
  rw [← he]
  have hpow := Real.rpow_mul_natCast hθ a 2
  norm_num only [Nat.cast_ofNat] at hpow
  rw [hpow]
  change (κ + θ ^ a) ^ 2 ≤ 2 * (κ ^ 2 + (θ ^ a) ^ 2)
  nlinarith only [sq_nonneg (κ - θ ^ a)]

private theorem pow_le_smallness {d : ℕ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    θ ≤ θ ^ min (1 / 2 : ℝ) (2 / (d : ℝ)) := by
  conv_lhs => rw [← Real.rpow_one θ]
  exact Real.rpow_le_rpow_of_exponent_ge' hθ.1 hθ.2 (by positivity)
    ((min_le_left _ _).trans (by norm_num))

/-- The estimate follows from the scale-normalized approximation of Section 8 of an earlier version,
the pointwise perturbation bound in Section 10 of an earlier version, and the obstacle fraction in Section 10 of an earlier version.
The harmonic approximation constant is fixed before the realization data. -/
theorem weighted_parent_approximation (d : ℕ) (Cₕ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : Vec d) {s : ℝ}, 0 < s →
    ∀ (K : Set (Vec d)), MeasurableSet K →
    ∀ {κ θ : ℝ}, 0 ≤ κ → κ ≤ 1 / 2 → θ ∈ Icc (0 : ℝ) 1 →
    let B := euclideanBall w s
    let B₀ := euclideanBall w (4 * s)
    let B₁ := euclideanBall w (1.45 * s)
    let B₂ := euclideanBall w (1.51 * s)
    let B₃ := euclideanBall w (1.55 * s)
    volume.real (B ∩ K) ≤ θ * volume.real (euclideanBall w (1.6 * s)) →
    ∀ (c : Vec d → Mat d) {μ M : ℝ}, EllipticOn B₀ c μ M →
    (∀ᵐ x ∂volume.restrict B₀, x ∉ K → MatOpNormLE (c x - 1) κ) →
    ∀ (v : Vec d → Vec d), MemVectorL2On B₀ v →
    ∀ (g : Vec d → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) g B₃ →
    (∀ x ∈ B₃, euclideanCoordLaplacian g x = 0) →
    let Y := fun x => CFC.sqrt (symmPart (c x)) *ᵥ v x
    let N := Real.sqrt (integralAverage B₀ (Kᶜ.indicator fun x => vecEuclideanNorm (v x) ^ 2))
    (∀ x ∈ B₂, vecEuclideanNorm (classicalGradient g x) ≤ Cₕ * N) →
    Real.sqrt (integralAverage B₁ (fun x =>
      Kᶜ.indicator (fun y => vecEuclideanNorm (v y - classicalGradient g y) ^ 2) x +
      K.indicator (fun y => vecEuclideanNorm (Y y) ^ 2) x)) ≤
      Cₕ * (κ + θ ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) * N →
    integralAverage B (fun x => vecEuclideanNorm (Y x - classicalGradient g x) ^ 2) ≤
      C * (κ ^ 2 + θ ^ min (1 / 2 : ℝ) (2 / (d : ℝ))) * N ^ 2 := by
  let C := (16 * (1.45 : ℝ) ^ d + 2 + 2 * (1.6 : ℝ) ^ d) * Cₕ ^ 2
  refine ⟨C, by positivity, ?_⟩
  intro w s hs K hK κ θ hκ₀ hκ hθ B B₀ B₁ B₂ B₃ hfrac c μ M hc hclose v hv
    g hg hharm Y N hgrad herr
  let G := classicalGradient g
  let T := Cₕ * N
  let E := fun x => Kᶜ.indicator (fun y => vecEuclideanNorm (v y - G y) ^ 2) x +
    K.indicator (fun y => vecEuclideanNorm (Y y) ^ 2) x
  have hB₁₀ : B₁ ⊆ B₀ := euclideanBall_mono (by positivity) (by linarith only [hs])
  have hB₁₂ : B₁ ⊆ B₂ := euclideanBall_mono (by positivity) (by linarith only [hs])
  have hB₁₃ : B₁ ⊆ B₃ := euclideanBall_mono (by positivity) (by linarith only [hs])
  have hBB₁ : B ⊆ B₁ := euclideanBall_mono hs.le (by linarith only [hs])
  have hB₁m := (isOpen_euclideanBall w (1.45 * s)).measurableSet
  have hBm := (isOpen_euclideanBall w s).measurableSet
  have hBpos := volume_euclideanBall_pos' w hs
  have hBfin := volume_euclideanBall_lt_top' w hs
  have : IsFiniteMeasure (volume.restrict B₁) :=
    isFiniteMeasure_restrict.2 (volume_euclideanBall_lt_top' w (show 0 < 1.45 * s by positivity)).ne
  have hGi : MemVectorL2On B₁ G := by
    intro i
    have hi := (contDiffOn_euclideanCoordDeriv_and_harmonic (isOpen_euclideanBall w (1.55 * s))
      hg hharm i).1
    apply MemLp.of_bound ((hi.continuousOn.mono hB₁₃).aestronglyMeasurable hB₁m) T
    filter_upwards [ae_restrict_mem hB₁m] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_vecEuclideanNorm (G x) i).trans (hgrad x (hB₁₂ hx))
  have hmono₁ := Measure.restrict_mono hB₁₀ (le_rfl : (volume : Measure (Vec d)) ≤ volume)
  have hmonoB := Measure.restrict_mono hBB₁ (le_rfl : (volume : Measure (Vec d)) ≤ volume)
  have hYi₁ : MemVectorL2On B₁ Y := fun i =>
    (memVectorL2On_sqrt_symmPart_mulVec hc hv i).mono_measure hmono₁
  have hvi₁ : MemVectorL2On B₁ v := fun i => (hv i).mono_measure hmono₁
  have hEi : IntegrableOn E B₁ := by
    dsimp only [E]
    simp only [vecEuclideanNorm_sq]
    exact ((integrableOn_vecNormSq_of_memVectorL2On (fun i => (hvi₁ i).sub (hGi i))).indicator
      hK.compl).add ((integrableOn_vecNormSq_of_memVectorL2On hYi₁).indicator hK)
  have hDi : IntegrableOn (fun x => vecEuclideanNorm (Y x - G x) ^ 2) B := by
    simp only [vecEuclideanNorm_sq]
    exact (integrableOn_vecNormSq_of_memVectorL2On (fun i => (hYi₁ i).sub (hGi i))).mono_set hBB₁
  let F : Vec d → ℝ := fun x => K.indicator (fun _ => (1 : ℝ)) x
  let ρ := normalizedVolumeOn B
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hBpos hBfin
  have hF : Integrable F ρ := (integrable_const _).indicator hK
  have hDiρ := integrable_normalizedVolumeOn_of_integrableOn hDi hBpos
  have hEiρ := integrable_normalizedVolumeOn_of_integrableOn (hEi.mono_set hBB₁) hBpos
  have hbound : ∀ᵐ x ∂ρ, vecEuclideanNorm (Y x - G x) ^ 2 ≤
      8 * E x + 2 * κ ^ 2 * T ^ 2 + 2 * F x * T ^ 2 := by
    have hρ : ρ ≪ volume.restrict B := Measure.smul_absolutelyContinuous
    have h₁ := hρ.trans (hmonoB.trans hmono₁).absolutelyContinuous
    filter_upwards [hρ.ae_le (ae_restrict_mem hBm), h₁.ae_le hc.symmPart_posSemidef_ae,
      h₁.ae_le hclose] with x hx hps hcx
    have hG := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) (hgrad x (hB₁₂ (hBB₁ hx))) 2
    by_cases h : x ∈ K
    · have ht := sq_norm_add_le (Y x) (-G x)
      rw [vecEuclideanNorm_neg, ← sub_eq_add_neg] at ht
      simp only [E, F, indicator_of_mem h, indicator_of_notMem (show x ∉ Kᶜ from not_not_intro h),
        zero_add, mul_one]
      linarith only [ht, hG, sq_nonneg (vecEuclideanNorm (Y x)),
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg κ)) (sq_nonneg T)]
    · have ht := sq_weighted_sub_le hκ₀ hκ (hcx h) hps (v x) (G x)
      simp only [E, F, indicator_of_mem (show x ∈ Kᶜ from h), indicator_of_notMem h,
        add_zero, mul_zero, zero_mul]
      have hk : 0 ≤ 2 * κ ^ 2 := by positivity
      exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left hG hk) _)
  have hFavg : (∫ x, F x ∂ρ) ≤ (1.6 : ℝ) ^ d * θ := by
    rw [integral_normalizedVolumeOn_eq_integralAverage, integralAverage]
    dsimp only [F]
    rw [setIntegral_indicator hK, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
    rw [← Measure.real]
    have h := mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (show 0 ≤ volume.real B by positivity))
    refine h.trans_eq ?_
    have hr := volume_euclideanBall_toReal_div_eq_div_pow w w hs
      (show 0 < 1.6 * s by positivity)
    rw [show (1.6 * s) / s = 1.6 by field_simp] at hr
    rw [← hr, div_eq_mul_inv, Measure.real, Measure.real]
    ring
  have hEiavg := integralAverage_ball_le hs (show s ≤ 1.45 * s by linarith only [hs]) hEi
    (by
      intro x
      exact add_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _)
        (indicator_nonneg (fun _ _ => sq_nonneg _) _))
  rw [show (1.45 * s) / s = 1.45 by field_simp] at hEiavg
  have hEsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) herr 2
  change Real.sqrt (integralAverage B₁ E) ^ 2 ≤ _ at hEsq
  rw [Real.sq_sqrt (integralAverage_nonneg hB₁m fun x _ =>
    add_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) x)
      (indicator_nonneg (fun _ _ => sq_nonneg _) x)), mul_pow, mul_pow] at hEsq
  have he : integralAverage B E ≤
      (1.45 : ℝ) ^ d * (2 * (κ ^ 2 + θ ^ min (1 / 2 : ℝ) (2 / (d : ℝ))) * T ^ 2) := by
    refine hEiavg.trans (mul_le_mul_of_nonneg_left (hEsq.trans ?_) (by positivity))
    rw [show T ^ 2 = Cₕ ^ 2 * N ^ 2 by exact mul_pow _ _ _]
    calc
      _ = (κ + θ ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) ^ 2 * (Cₕ ^ 2 * N ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (square_smallness_le (d := d) (κ := κ) hθ.1)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hi₁ := hEiρ.const_mul (8 : ℝ)
  have hi₂ : Integrable (fun _ : Vec d => 2 * κ ^ 2 * T ^ 2) ρ := integrable_const _
  have hi₃ := (hF.const_mul (2 : ℝ)).mul_const (T ^ 2)
  have hi := integral_mono_ae hDiρ ((hi₁.add hi₂).add hi₃) hbound
  rw [integral_add' (hi₁.add hi₂) hi₃, integral_add' hi₁ hi₂] at hi
  simp only [integral_const_mul, integral_mul_const, integral_const,
    probReal_univ, one_smul] at hi
  rw [integral_normalizedVolumeOn_eq_integralAverage, integral_normalizedVolumeOn_eq_integralAverage] at hi
  have hF' := hFavg.trans (mul_le_mul_of_nonneg_left (pow_le_smallness (d := d) hθ)
    (by positivity : 0 ≤ (1.6 : ℝ) ^ d))
  let δ := θ ^ min (1 / 2 : ℝ) (2 / (d : ℝ))
  change (∫ x, F x ∂ρ) ≤ (1.6 : ℝ) ^ d * δ at hF'
  change integralAverage B E ≤ (1.45 : ℝ) ^ d * (2 * (κ ^ 2 + δ) * T ^ 2) at he
  have hδ : 0 ≤ δ := Real.rpow_nonneg hθ.1 _
  have hm := mul_le_mul_of_nonneg_right hF' (sq_nonneg T)
  have hκ' := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ : κ ^ 2 ≤ κ ^ 2 + δ)
    (sq_nonneg T)
  change integralAverage B _ ≤ C * (κ ^ 2 + δ) * N ^ 2
  refine hi.trans ?_
  suffices 8 * integralAverage B E + 2 * κ ^ 2 * T ^ 2 +
      2 * (∫ x, F x ∂ρ) * T ^ 2 ≤
      (16 * (1.45 : ℝ) ^ d + 2 + 2 * (1.6 : ℝ) ^ d) * (κ ^ 2 + δ) * T ^ 2 by
    exact this.trans_eq (by dsimp only [C, T]; ring)
  have hδ'' : (1.6 : ℝ) ^ d * δ * T ^ 2 ≤ (1.6 : ℝ) ^ d * (κ ^ 2 + δ) * T ^ 2 := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg κ)) (by positivity)) (sq_nonneg T)
  linarith only [he, hm, hκ', hδ'']

end IsotropicDrift.Foundations.ContractionClaim

end
