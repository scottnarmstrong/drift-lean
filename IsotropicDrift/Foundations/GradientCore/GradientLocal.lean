/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.UnobstructedComparison
public import IsotropicDrift.Foundations.GradientCore.LocalRestriction
import IsotropicDrift.Foundations.GradientCore.LocalDistribution

/-! # The local distribution inequality for a fixed obstacle -/

public section

open PDE MeasureTheory Set
open scoped ENNReal Topology NNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

private theorem etaExt_pos (hd : 3 ≤ d) : 0 < etaExt d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold etaExt cZero cRad
  positivity

/-- Verification of the local hypothesis in gradient_distribution_of_local
(Section 8). The retained family I has the rescaling in
Section 7 and the gap and separation of e.grad.geo (Section 8).
The analytic input is p.harmonic (Section 8) on subballs of B-sharp. -/
theorem gradient_local_of_harmonic (hd : 3 ≤ d) (Cₕ : ℝ) (hCₕ : 0 ≤ Cₕ) :
    ∃ Cᵦ : ℝ, 0 < Cᵦ ∧
    ∀ {D : DimensionalConstants d} {α : ℝ}, 0 ≤ D.rSep → 1 < α →
    ∃ N₀ : ℕ, ∀ (S : ScaleParameters D α), N₀ ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (U K Z : Set (Vec d)) (a : Vec d → Mat d) (F : Vec d → Vec d)
        (z : Vec d) (r ρ v gap : ℝ) (I : Finset (LBall d)),
        IsOpen U → MeasurableSet K → MeasurableSet Z → 0 < r → eBall z (16 * r) ⊆ U →
        4 ≤ ρ → 0 ≤ v → 0 ≤ gap →
        Summable (fun j : ℕ => S.r j ^ (-((d : ℝ) * D.tau α / 8))) →
        (∑' j : ℕ, S.r j ^ (-((d : ℝ) * D.tau α / 8))) ≤ v →
        IsNearIdentityOff D.cEff U K a →
        U \ K ⊆ Z → VecMemLp 2 U F →
        (∀ᵐ y ∂volume.restrict U, y ∈ Z → ∀ ξ,
          (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a y)) ξ)) →
        IsRescaledList H (cRad d * cAttach d) (↑I : Set (LBall d)) →
        (∀ A ∈ I, ∀ B ∈ I, A.label.generation < B.label.generation → A.radius ≤ gap * B.radius) →
        (∀ A ∈ I, ∀ B ∈ I, A ≠ B → A.label.generation = B.label.generation →
          ρ * (A.radius + B.radius) ≤ vecEuclideanNorm (A.center - B.center)) →
        (∀ x ∈ eBall z r, ∀ s : ℝ, 0 < s → s ≤ r →
          (∀ A ∈ I, (A.ball ∩ eBall x (2 * s)).Nonempty → A.radius ≤ etaExt d * s) →
          ∀ ω : ℝ, 0 ≤ ω → ω ≤ 1 →
          volume (eBall x (1.6 * s) ∩ ⋃ A ∈ ballsMeeting (eBall x (2 * s)) (↑I : Set (LBall d)),
              eBall A.center (1.5 * A.radius)) ≤ ENNReal.ofReal ω * volume (eBall x (1.6 * s)) →
          ∀ h : H1Function (eBall x (4 * s)),
            (∀ φ : H10Function (eBall x (4 * s)), ∫ y in eBall x (4 * s),
              vecDot (matVecMul (a y) (h.grad y)) (φ.grad y) = 0) →
            ∃ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
              let W := eBall x (1.55 * s)
              let N := (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator Kᶜ h.grad)).toReal
              ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
              (∀ y ∈ W, euclideanCoordLaplacian g y = 0) ∧
              (∀ y ∈ W, Dg y = fun i => euclideanCoordDeriv i g y) ∧
              AEStronglyMeasurable Dg (volume.restrict W) ∧
              (∀ y ∈ eBall x (1.51 * s), vecEuclideanNorm (Dg y) ≤ Cₕ * N) ∧
              Real.sqrt (integralAverage (eBall x (1.45 * s)) (fun y =>
                Kᶜ.indicator (fun w => vecNormSq (h.grad w - Dg w)) y +
                K.indicator (fun w => vecDot (h.grad w)
                  (matVecMul (symmPart (a w)) (h.grad w))) y)) ≤
                Cₕ * (2 * D.cEff + ω ^ min (1 / 4 : ℝ) (1 / d)) * N) →
        ∀ (ψ ε κ Astar γ lam : ℝ),
          0 < ψ → ψ ≤ 1 / 8 → 0 < ε → ε ≤ 1 → 1 ≤ κ → 1 / etaExt d ≤ κ → ε ≤ 1 / κ →
          2 * κ + 1 ≤ ρ → 1 + 32 / ε ≤ ρ → (3 : ℝ) ^ d < Astar → 0 ≤ γ → γ ≤ 1 → 0 < lam →
          let ν : ℝ := 1 / (100 * d)
          let t₀ := (1 / 50 : ℝ) * ε * r / 64
          let u₀ := t₀ / 10
          let J := 1 + Real.log (500 * κ) / |Real.log ψ|
          let G := (2 : ℝ) ^ d * (2 * Real.sqrt ((2 : ℝ) ^ d)) * 32000 ^ ν * ψ ^ (-(J + 1) * d / 2)
          let A := Astar * ε ^ (-2 * ν)
          let Φ := fun η : ℝ => Cᵦ * (D.cEff + η ^ (1 / 4 : ℝ) + ρ⁻¹ ^ (1 / 4 : ℝ) + v ^ (1 / (4 * d) : ℝ))
          let l := obstacleCutoff I LBall.center LBall.radius
          gap * (500 * r) ≤ u₀ / κ → gap * (1200 * r) ≤ ε * t₀ →
          Cₕ + 1 ≤ ψ ^ (-ν) →
          Φ (1 / κ) ≤ (10 * ψ / 3) ^ ((d : ℝ) / 2) →
          Φ ε ≤ 4 * Cᵦ * ε ^ (1 / 4 : ℝ) →
          4 * (4 : ℝ) ^ d * G ^ 2 ≤ Astar → 16 * (Cₕ * G) ^ 2 ≤ Astar →
          (8 * (5 : ℝ) ^ d * Astar ^ (2 * d) *
            ((3 : ℝ) ^ d * (6 / 5 : ℝ) ^ d * 6 ^ d * 256 * Cᵦ ^ 2 * G ^ 2 / Astar)) *
            ε ^ (23 / 50 : ℝ) ≤ 1 →
          (8 * (5 : ℝ) ^ d * A ^ (2 * d) * (8 * (48 : ℝ) ^ d / A)) * γ ≤ 1 →
          ∀ u : H1Function U,
            let f := vecIndicator Z u.grad
            (∀ φ : H10Function U, ∫ y in U, vecDot (matVecMul (a y) (u.grad y) + F y) (φ.grad y) = 0) →
            (l z : ℝ) < r →
            ballEnergy f z (16 * r) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal lam →
            forcingMaximal U (sourceSize a F) z ≤ ENNReal.ofReal γ * ENNReal.ofReal lam →
            (∀ x ∈ eBall z r, ∀ t : ℝ, (l x : ℝ) < t → r ≤ t →
              ballEnergy f x t ≤ ENNReal.ofReal ((3 : ℝ) ^ d * lam)) →
            volume (eBall z r ∩ {x | ENNReal.ofReal (A * lam) < truncatedBallMaximal f l x}) ≤
              ENNReal.ofReal ((4 * (5 : ℝ) ^ d * A ^ (2 * d))⁻¹) * volume (eBall z r) := by
  classical
  obtain ⟨Cᵦ₀, hCᵦ₀, hcomp⟩ := harmonic_comparison_unobstructed hd Cₕ hCₕ
  let Cᵦ := max 1 Cᵦ₀
  have hCᵦ : 0 < Cᵦ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨Cᵦ, hCᵦ, ?_⟩
  intro D α hD hα
  obtain ⟨N₀, hcomp'⟩ := hcomp hD hα
  refine ⟨N₀, ?_⟩
  intro S hS n H hH U K Z a F z r ρ v gap I hU hK hZ hr hV hρ hv hgap₀ hsum htail ha hsamp hF hz hI
    hcross hsame hharm ψ ε κ Astar γ lam hψ hψ₁ hε hε₁ hκ hκη hεκ hρκ hρε hAstar hγ hγ₁ hlam
  dsimp only
  intro hgap hgap' hψcost hΦ₁ hΦ₂ hA₁ hA₂ hbudget hforce u hu hcut huStart hM hlong
  let V := eBall z (16 * r)
  have hVo := isOpen_eBall z (16 * r)
  have hμVU : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono hV le_rfl
  obtain ⟨h, w, hsplit, hhom, hwStart, hhStart⟩ :=
    exists_local_dirichlet_with_energy hd hU hZ hr hV (nearIdentityOn_subset ha hV)
      (fun i => (hF i).mono_measure hμVU) (hz.filter_mono (ae_mono hμVU)) u hu
      ENNReal.ofReal_ne_top hγ hγ₁ huStart hM
  rw [ENNReal.toReal_ofReal hlam.le] at hhStart
  rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hγ)] at hwStart
  let f := vecIndicator Z h.grad
  have hf := vecIndicator_memVectorL2 hZ h.gradMemL2
  have hw := vecIndicator_memVectorL2 hZ w.toH1Function.gradMemL2
  have hκ₀ := zero_lt_one.trans_le hκ
  have heta : 1 / κ ≤ etaExt d := by
    rw [one_div] at hκη ⊢
    exact inv_le_of_inv_le₀ (etaExt_pos hd) hκη
  have hcompare (x : Vec d) (hx : x ∈ eBall z r) (s η : ℝ)
      (hs : 0 < s) (hsr : s ≤ r) (hη : 0 ≤ η) (hηext : η ≤ etaExt d)
      (hradius : ∀ B ∈ I, (B.ball ∩ eBall x (2 * s)).Nonempty → B.radius ≤ η * s) :
      ∃ L : Vec d → Vec d,
        AEStronglyMeasurable L (volume.restrict (eBall x (6 * s / 5))) ∧
        (∀ y ∈ eBall x (6 * s / 5), vecEuclideanNorm (L y) ≤
          Cₕ * Real.sqrt (ballEnergy f x (4 * s)).toReal) ∧
        IntegrableOn (fun y => vecNormSq (f y - L y)) (eBall x (6 * s / 5)) ∧
        Real.sqrt (ballEnergy (fun y => f y - L y) x (6 * s / 5)).toReal ≤
          Cᵦ * (D.cEff + η ^ (1 / 4 : ℝ) + ρ⁻¹ ^ (1 / 4 : ℝ) + v ^ (1 / (4 * d) : ℝ)) *
            Real.sqrt (ballEnergy f x (4 * s)).toReal := by
    let P := eBall x (4 * s)
    have hPo := isOpen_eBall x (4 * s)
    have hx' : vecEuclideanNorm (x - z) < r := hx
    have hPV : P ⊆ V := eBall_subset_of_norm_add_le (by linarith only [hx', hsr, hr])
    have hPU := hPV.trans hV
    have hbP : eBall x (6 * s / 5) ⊆ P := fun y hy =>
      (show vecEuclideanNorm (y - x) < 6 * s / 5 from hy).trans_le (by linarith only [hs])
    let I' := I.filter (fun B => (B.ball ∩ eBall x (2 * s)).Nonempty)
    have hI'I : (↑I' : Set (LBall d)) ⊆ ↑I :=
      fun B hB => (Finset.mem_filter.mp hB).1
    have hres : IsRescaledList H (cRad d * cAttach d) (↑I' : Set (LBall d)) :=
      ⟨hI.1.mono hI'I, fun B hB => hI.2 B (hI'I hB)⟩
    have hL : (↑I' : Set (LBall d)) = ballsMeeting (eBall x (2 * s)) (↑I : Set (LBall d)) := by
      ext B
      exact Finset.mem_filter
    have happ := hcomp' S hS n H hH K Z a x s η ρ v hK hZ hs hη hηext hρ hv hsum htail
      (nearIdentityOn_subset ha hPU) (fun _ hy => hsamp ⟨hPU hy.1, hy.2⟩)
      (hz.filter_mono (ae_mono (Measure.restrict_mono hPU le_rfl))) I' hres
      (fun B hB => ⟨hradius B (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2,
        (Finset.mem_filter.mp hB).2⟩)
      (fun B hB C hC => hsame B (hI'I hB) C (hI'I hC))
      (fun ω hω hω₁ hvol =>
        hharm x hx s hs hsr (fun B hB hm =>
          (hradius B hB hm).trans (mul_le_mul_of_nonneg_right hηext hs.le))
          ω hω hω₁ (by simpa only [← hL, Finset.mem_coe] using hvol))
      (h.restrict hPo hPV) (homogeneous_restrict hVo hPo hPV a h hhom)
    obtain ⟨g, Dg, _, _, _, hmeas, hsup, herr⟩ := happ
    let L := vecIndicator Kᶜ Dg
    have hfP : MemVectorL2On P f := fun i => (hf i).mono_measure (Measure.restrict_mono hPV le_rfl)
    have he := sqrt_energy_eq_avgLpNorm (by positivity : 0 < 4 * s) hfP
    have hsup' : ∀ y ∈ eBall x (6 * s / 5), vecEuclideanNorm (L y) ≤
        Cₕ * Real.sqrt (ballEnergy f x (4 * s)).toReal := by
      rw [he]
      exact hsup
    obtain ⟨hint, hE⟩ := comparison_error_ballEnergy (by positivity : 0 < 6 * s / 5)
      (fun i => (hfP i).mono_measure (Measure.restrict_mono hbP le_rfl)) hmeas hsup'
    refine ⟨L, hmeas, hsup', hint, ?_⟩
    rw [hE, he]
    refine herr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
      ENNReal.toReal_nonneg)
    have hρ₀ : 0 ≤ ρ := by linarith only [hρ]
    exact add_nonneg (add_nonneg (add_nonneg D.cEff_pos.le (Real.rpow_nonneg hη _))
      (Real.rpow_nonneg (inv_nonneg.mpr hρ₀) _)) (Real.rpow_nonneg hv _)
  apply local_distribution_of_harmonic_fields hd I LBall.center LBall.radius
    (fun B => B.label.generation) z hr hψ hψ₁ hε hε₁ hκ hgap₀ hρκ hρε hcut hcross hsame
    hCₕ hCᵦ.le hAstar hlam _ f _ hf hw (fun x _ => hsplit x) hhStart hwStart
    hgap hgap' hψcost hA₁ hA₂ hbudget hforce hlong
  · intro x hx s hs hsr hsmall
    obtain ⟨L, hm, hb, _, he⟩ := hcompare x hx s (1 / κ) hs hsr (div_nonneg zero_le_one hκ₀.le) heta
      (fun B hB hm => (hsmall B hB hm).trans_eq (by ring))
    refine ⟨L, hm, hb, he.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
    exact hΦ₁
  · intro x hx s hs hsr hsmall
    obtain ⟨L, _, hb, hi, he⟩ := hcompare x hx s ε hs hsr hε.le (hεκ.trans heta) hsmall
    exact ⟨L, hb, hi, he.trans (mul_le_mul_of_nonneg_right hΦ₂ (Real.sqrt_nonneg _))⟩

end IsotropicDrift.Foundations.GradientCore

end
