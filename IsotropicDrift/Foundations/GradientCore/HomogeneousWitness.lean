/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.ScaleIteration
import IsotropicDrift.Foundations.GradientCore.SmallScales
import IsotropicDrift.Foundations.GradientCore.SmallWitness

/-! # The homogeneous contribution to the local distribution bound -/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda

variable {d : ℕ}

private theorem sq_energy_le {f : Vec d → Vec d} {x : Vec d} {r M : ℝ} (hr : 0 < r)
    (hf : IntegrableOn (fun y => vecNormSq (f y)) (eBall x r))
    (h : Real.sqrt (ballEnergy f x r).toReal ≤ M) :
    ballEnergy f x r ≤ ENNReal.ofReal (M ^ 2) := by
  have htop : ballEnergy f x r ≠ ⊤ := by
    rw [ballEnergy_eq_ofReal_average hr hf]
    exact ENNReal.ofReal_ne_top
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hh
  exact (ENNReal.ofReal_toReal htop).symm.trans_le (ENNReal.ofReal_le_ofReal hh)

private theorem density_integrable {U : Set (Vec d)} {f : Vec d → Vec d}
    (hf : MemVectorL2On U f) : IntegrableOn (fun y => vecNormSq (f y)) U := by
  simpa only [vecEuclideanNorm_sq, volumeOn, IntegrableOn] using hf.memLp_vecEuclideanNorm.integrable_sq

/-- The two homogeneous witness estimates of Section 8.
The first comparison field is obtained at eta = 1/K and the second at
eta = epsilon. The absolute bounds are written using the common uniform
bound E on the iterated mean norm and the squared threshold T = A₀ λ/16. -/
theorem volume_homogeneous_witness_le {ι : Type*} (I : Finset ι) (c : ι → Vec d)
    (a : ι → ℝ) (k : ι → ℕ) (z : Vec d) {r ψ ν ε K ρ g Cₕ Φlarge Φsmall E T : ℝ}
    (hr : 0 < r) (hψ : 0 < ψ) (hψ₁ : ψ ≤ 1 / 8) (hν : 0 ≤ ν)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : 1 ≤ K) (hg : 0 ≤ g)
    (hρ : 2 * K + 1 ≤ ρ) (hρ' : 1 + 32 / ε ≤ ρ)
    (hcut : (obstacleCutoff I c a z : ℝ) < r)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, k i < k j → a i ≤ g * a j)
    (hsame : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → k i = k j →
      ρ * (a i + a j) ≤ vecEuclideanNorm (c i - c j))
    (hCₕ : 0 ≤ Cₕ) (hΦsmall : 0 ≤ Φsmall)
    (hstep : Cₕ + (3 / (10 * ψ)) ^ ((d : ℝ) / 2) * Φlarge ≤ ψ ^ (-ν))
    (hT : 0 < T)
    (hmedium : (4 : ℝ) ^ d * E ^ 2 ≤ 4 * T)
    (hsmall : (Cₕ * E) ^ 2 ≤ T)
    (f : Vec d → Vec d) (hf : MemVectorL2On (eBall z (16 * r)) f) :
    let t₀ := (1 / 50 : ℝ) * ε * r / 64
    let u₀ := t₀ / 10
    let J := 1 + Real.log (500 * K) / |Real.log ψ|
    let e := fun x s => Real.sqrt (ballEnergy f x (4 * s)).toReal
    let l := obstacleCutoff I c a
    g * (500 * r) ≤ u₀ / K → g * (1200 * r) ≤ ε * t₀ →
    ψ ^ (-(J + 1) * d / 2) * (r / u₀) ^ ν * (2 : ℝ) ^ d *
      Real.sqrt (ballEnergy f z (16 * r)).toReal ≤ E →
    (∀ x ∈ eBall z r, ∀ s : ℝ, 0 < s → s ≤ r →
      (∀ i ∈ I, (eBall (c i) (a i) ∩ eBall x (2 * s)).Nonempty → a i ≤ s / K) →
      ∃ L : Vec d → Vec d,
        AEStronglyMeasurable L (volume.restrict (eBall x (6 * s / 5))) ∧
        (∀ y ∈ eBall x (6 * s / 5), vecEuclideanNorm (L y) ≤ Cₕ * e x s) ∧
        Real.sqrt (ballEnergy (fun y => f y - L y) x (6 * s / 5)).toReal ≤ Φlarge * e x s) →
    (∀ x ∈ eBall z r, ∀ s : ℝ, 0 < s → s ≤ r →
      (∀ i ∈ I, (eBall (c i) (a i) ∩ eBall x (2 * s)).Nonempty → a i ≤ ε * s) →
      ∃ L : Vec d → Vec d,
        (∀ y ∈ eBall x (6 * s / 5), vecEuclideanNorm (L y) ≤ Cₕ * e x s) ∧
        IntegrableOn (fun y => vecNormSq (f y - L y)) (eBall x (6 * s / 5)) ∧
        Real.sqrt (ballEnergy (fun y => f y - L y) x (6 * s / 5)).toReal ≤ Φsmall * e x s) →
    volume {x ∈ eBall z r | ∃ t : ℝ, (l x : ℝ) < t ∧ t < r ∧
      4 * ENNReal.ofReal T < ballEnergy f x t} ≤
        ENNReal.ofReal ((3 : ℝ) ^ d / T) * ENNReal.ofReal ((6 / 5 : ℝ) ^ d) *
          ENNReal.ofReal ((Φsmall * E) ^ 2) * ENNReal.ofReal ((6 : ℝ) ^ d) * volume (eBall z r) := by
  classical
  dsimp only
  intro hgap hgap' hstart hlarge hcsmall
  let t₀ := (1 / 50 : ℝ) * ε * r / 64
  let u₀ := t₀ / 10
  let J := 1 + Real.log (500 * K) / |Real.log ψ|
  let e := fun x s => Real.sqrt (ballEnergy f x (4 * s)).toReal
  let l := obstacleCutoff I c a
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have hu : 0 < u₀ := by dsimp [u₀]; positivity
  have htr : t₀ ≤ r := by
    dsimp only [t₀]
    linarith only [mul_le_mul_of_nonneg_right hε₁ hr.le, hr]
  have hf4 (x : Vec d) (hx : x ∈ eBall z r) : MemVectorL2On (eBall x (4 * r)) f := by
    intro i
    have hx' : vecEuclideanNorm (x - z) < r := hx
    have hsub : eBall x (4 * r) ⊆ eBall z (16 * r) :=
      eBall_subset_of_norm_add_le (by linarith only [hx', hr])
    exact (hf i).mono_measure (Measure.restrict_mono hsub le_rfl)
  have he (x : Vec d) (hx : x ∈ eBall z r) (q : ℝ) (hqu : u₀ ≤ q) (hqr : q ≤ r)
      (hqx : (l x : ℝ) ≤ q) : e x q ≤ E := by
    have hx' : vecEuclideanNorm (x - z) < r := hx
    have hsub : eBall x (4 * r) ⊆ eBall z (4 * (4 * r)) :=
      eBall_subset_of_norm_add_le (by linarith only [hx', hr])
    have h₀ : e x r ≤ (2 : ℝ) ^ d * e z (4 * r) := by
      have heq : (4 : ℝ) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ d := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          show (2 : ℝ) * (d / 2 : ℝ) = d by ring, Real.rpow_natCast]
      have hff : MemVectorL2On (eBall z (4 * (4 * r))) f := by
        rwa [show 4 * (4 * r) = 16 * r by ring]
      simpa only [e, heq] using sqrt_energy_le_dilate (by positivity) (by norm_num : 0 < (4 : ℝ)) hsub hff
    have h₁ := iterate_homogeneous_scales I c a k x hψ hψ₁ hν hu hqu hqr hqx
      hK hg hρ hgap hcross hsame hCₕ hstep f (hf4 x hx)
      (fun s hqs hsr hs => hlarge x hx s (hu.trans_le (hqu.trans hqs)) hsr hs)
    change e x q ≤ ψ ^ (-(J + 1) * d / 2) * (r / u₀) ^ ν * e x r at h₁
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₀ (by positivity)).trans ?_)
    change _ ≤ E
    dsimp only [e]
    rw [show 4 * (4 * r) = 16 * r by ring, ← mul_assoc]
    exact hstart
  have hlong (x : Vec d) (hx : x ∈ eBall z r) {t : ℝ} (htu : u₀ ≤ t) (htr' : t ≤ r)
      (htl : (l x : ℝ) ≤ t) : ballEnergy f x t ≤ 4 * ENNReal.ofReal T := by
    have ht := hu.trans_le htu
    have hsub : eBall x t ⊆ eBall x (4 * t) :=
      fun y hy => (show vecEuclideanNorm (y - x) < t from hy).trans_le (by linarith only [ht])
    have hf' : MemVectorL2On (eBall x (4 * t)) f := by
      intro i
      apply (hf4 x hx i).mono_measure (Measure.restrict_mono _ le_rfl)
      intro y hy
      exact (show vecEuclideanNorm (y - x) < 4 * t from hy).trans_le
        (mul_le_mul_of_nonneg_left htr' (by norm_num))
    have hq := sq_energy_le (by positivity : 0 < 4 * t) (density_integrable hf') (he x hx t htu htr' htl)
    calc
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d) * ballEnergy f x (4 * t) :=
        ballEnergy_le_dilate ht (by norm_num) hsub f
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ d) * ENNReal.ofReal (E ^ 2) := mul_le_mul_right hq _
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 4),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        exact ENNReal.ofReal_le_ofReal hmedium
  obtain ⟨s, hs, hgeo⟩ := small_scale_unobstructed I c a k hr hε hε₁ hg hρ' hcut hcross hsame hgap'
  have hs' : s = r ∨ s = t₀ := hs
  have hsp : 0 < s := hs'.elim (fun h => h ▸ hr) (fun h => h ▸ ht₀)
  have hsr : s ≤ r := hs'.elim (fun h => h ▸ le_rfl) (fun h => h ▸ htr)
  have hus : u₀ ≤ s / 5 := by
    dsimp only [u₀]
    rcases hs' with rfl | rfl <;> linarith only [htr, ht₀]
  let X := eBall z r ∩ {x | (l x : ℝ) < u₀}
  have hfields (x : Vec d) (hx : x ∈ X) :
      ∃ L : Vec d → Vec d,
        (∀ y ∈ eBall x (6 * s / 5), vecNormSq (L y) ≤ T) ∧
        IntegrableOn (fun y => vecNormSq (f y - L y)) (eBall x (6 * s / 5)) ∧
        ballEnergy (fun y => f y - L y) x (6 * s / 5) ≤ ENNReal.ofReal ((Φsmall * E) ^ 2) := by
    have hs₀ : u₀ ≤ s := hus.trans (by linarith only [hsp])
    have hiter := he x hx.1 s hs₀ hsr (hx.2.le.trans hs₀)
    obtain ⟨L, hL, hint, herr⟩ := hcsmall x hx.1 s hsp hsr (hgeo x hx.1 hx.2)
    refine ⟨L, ?_, hint, sq_energy_le (by positivity) hint
      (herr.trans (mul_le_mul_of_nonneg_left hiter hΦsmall))⟩
    intro y hy
    rw [← vecEuclideanNorm_sq]
    exact (pow_le_pow_left₀ (vecEuclideanNorm_nonneg _)
      ((hL y hy).trans (mul_le_mul_of_nonneg_left hiter hCₕ)) 2).trans hsmall
  refine (measure_mono ?_).trans (volume_small_witness_le f inter_subset_left hsp hsr hT _ hfields)
  rintro x ⟨hx, t, hlt, htr', hbig⟩
  have htu : t < u₀ := lt_of_not_ge fun hh => hbig.not_ge (hlong x hx hh htr'.le hlt.le)
  exact ⟨⟨hx, hlt.trans htu⟩, t, ((l x).coe_nonneg.trans_lt hlt), htu.le.trans hus, hbig⟩

end IsotropicDrift.Foundations.GradientCore

end
