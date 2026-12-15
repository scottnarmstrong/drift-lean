/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.GradientCore.GradientMoment
import IsotropicDrift.Foundations.GradientCore.RetainedGeometry

/-! # The maximal moment for the retained balls of a fixed obstacle -/

public section

open PDE MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

private theorem cAttachment_one_le (d : ℕ) : 1 ≤ cRad d * cAttach d := by
  apply one_le_mul_of_one_le_of_one_le
  · unfold cRad
    linarith only [show (0 : ℝ) ≤ 12 ^ d by positivity]
  · unfold cAttach mAttach
    exact one_le_pow₀ (by linarith only [Real.sqrt_nonneg (2 * ((d : ℝ) + 1))])

/-- The integrated maximal estimate on a fixed obstacle, in the parent
normalization of Section 8. The retained family is reduced
to the finitely many balls meeting the double ball. The open geometric
premise is the rescaled-list clause of p.fixed (Section 7).
The harmonic premise is p.harmonic (Section 8). -/
theorem fixed_gradient_moment (hd : 3 ≤ d) (Cₕ : ℝ) (hCₕ : 0 ≤ Cₕ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∃ cStar ρStar gStar vStar : ℝ, 0 < cStar ∧ 4 ≤ ρStar ∧ 0 < gStar ∧ 0 < vStar ∧
      6 * (cRad d * cAttach d) + 2 ≤ ρStar ∧
      ∀ {D : DimensionalConstants d} {α : ℝ},
      ρStar ≤ D.rSep / (2 * cRad d * cAttach d) - 1 → 1 < α →
      ∃ N : ℕ, ∀ (S : ScaleParameters D α), N ≤ S.mBase →
        D.cEff ≤ cStar → gHole S ≤ gStar →
        Summable (fun j : ℕ => S.r j ^ (-((d : ℝ) * D.tau α / 8))) →
        (∑' j : ℕ, S.r j ^ (-((d : ℝ) * D.tau α / 8))) ≤ vStar →
        ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
        ∀ (L : Set (LBall d)) (t : ℝ),
          IsRescaledList H (cRad d * cAttach d) (obstacleBalls t L) →
          let K := closure (fixedObstacle t L)
          ∀ (y : Vec d) (R : ℝ), 0 < R →
          let U := eBall y (2 * R)
          ∀ (Z : Set (Vec d)) (a : Vec d → Mat d) (F : Vec d → Vec d),
            MeasurableSet Z → U \ K ⊆ Z → Z ⊆ U →
            IsNearIdentityOff D.cEff U K a → VecMemLp 2 U F →
            (∀ᵐ y ∂volume.restrict U, y ∈ Z → ∀ ξ,
              (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a y)) ξ)) →
            (∀ x : Vec d, ∀ s : ℝ, 0 < s → eBall x (4 * s) ⊆ U →
              (∀ A ∈ obstacleBalls t L, (A.ball ∩ eBall x (2 * s)).Nonempty →
                A.radius ≤ etaExt d * s) →
              ∀ ω : ℝ, 0 ≤ ω → ω ≤ 1 →
                volume (eBall x (1.6 * s) ∩
                    ⋃ A ∈ ballsMeeting (eBall x (2 * s)) (obstacleBalls t L), eBall A.center (1.5 * A.radius)) ≤
                  ENNReal.ofReal ω * volume (eBall x (1.6 * s)) →
                ∀ h : H1Function (eBall x (4 * s)),
                  (∀ φ : H10Function (eBall x (4 * s)), ∫ w in eBall x (4 * s),
                    vecDot (matVecMul (a w) (h.grad w)) (φ.grad w) = 0) →
                  ∃ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
                    let W := eBall x (1.55 * s)
                    let Nₕ := (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator Kᶜ h.grad)).toReal
                    ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
                    (∀ w ∈ W, euclideanCoordLaplacian g w = 0) ∧
                    (∀ w ∈ W, Dg w = fun i => euclideanCoordDeriv i g w) ∧
                    AEStronglyMeasurable Dg (volume.restrict W) ∧
                    (∀ w ∈ eBall x (1.51 * s), vecEuclideanNorm (Dg w) ≤ Cₕ * Nₕ) ∧
                    Real.sqrt (integralAverage (eBall x (1.45 * s)) (fun w =>
                      Kᶜ.indicator (fun z => vecNormSq (h.grad z - Dg z)) w +
                      K.indicator (fun z => vecDot (h.grad z)
                        (matVecMul (symmPart (a z)) (h.grad z))) w)) ≤
                      Cₕ * (2 * D.cEff + ω ^ min (1 / 4 : ℝ) (1 / d)) * Nₕ) →
            ∀ u : H1Function U,
              (∀ φ : H10Function U, ∫ w in U,
                vecDot (matVecMul (a w) (u.grad w) + F w) (φ.grad w) = 0) →
              ∃ I : Finset (LBall d), (↑I : Set (LBall d)) = ballsMeeting U (obstacleBalls t L) ∧
                let f := vecIndicator Z u.grad
                let l := obstacleCutoff I LBall.center LBall.radius
                let G := sourceSize a F
                ∀ m ∈ ({d, 2 * d} : Set ℕ), MemLp G (2 * (m : ℝ≥0∞)) (volume.restrict U) →
                  (∫⁻ w in eBall y (1.5 * R), (truncatedBallMaximal f l w) ^ m) ≤
                    ENNReal.ofReal C * (volume (eBall y R) * (ballEnergy f y (2 * R)) ^ m +
                      ∫⁻ w in U, ENNReal.ofReal (G w ^ (2 * m))) := by
  classical
  obtain ⟨M, hM₁, hMt, cStar, ρStar, gStar, vStar, hc, hρ, hg, hv, hρc, hmoment⟩ :=
    gradient_moment_core hd Cₕ hCₕ
  let P : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ d)
  let C := (P * M).toReal
  have hP : 1 ≤ P := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
  have hPMt : P * M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMt
  have hC : 1 ≤ C := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hPMt (one_le_mul_of_one_le_of_one_le hP hM₁)
  refine ⟨C, hC, cStar, ρStar, gStar, vStar, hc, hρ, hg, hv, hρc, ?_⟩
  intro D α hsep hα
  have hD : 0 ≤ D.rSep := (by unfold cRad; positivity : 0 ≤ 24 * cRad d).trans D.rSep_ge
  obtain ⟨N₀, hm⟩ := hmoment hD hα
  obtain ⟨N₁, hgeo⟩ := gradient_geometry (α := α) hd ((by norm_num : (0 : ℝ) ≤ 4).trans hρ) hsep
  refine ⟨max N₀ N₁, ?_⟩
  intro S hS hContrast hgap hsum htail n H hH L t hL
  dsimp only
  intro y R hR Z a F hZ hcover hZU ha hF hσ hharm u hu
  let U := eBall y (2 * R)
  let A := cRad d * cAttach d
  have hA := cAttachment_one_le d
  have hA₂ : A ≤ 2 * cRad d * cAttach d := by
    have he : 2 * cRad d * cAttach d = 2 * A := by dsimp [A]; ring
    rw [he]
    linarith only [hA]
  obtain ⟨hcross, hsame⟩ := hgeo S ((le_max_right _ _).trans hS) n H hH A gStar hA hA₂ hgap
    (obstacleBalls t L) hL
  have hFin := finite_rescaled_ballsMeeting hH (zero_le_one.trans hA) hL y (by positivity : 0 < 2 * R)
  let I := hFin.toFinset
  have hI : (↑I : Set (LBall d)) = ballsMeeting U (obstacleBalls t L) := Set.Finite.coe_toFinset hFin
  have hIl : (↑I : Set (LBall d)) ⊆ obstacleBalls t L := by
    rw [hI]
    exact fun a ha => ha.1
  have hIR : IsRescaledList H A (↑I : Set (LBall d)) :=
    ⟨hL.1.mono hIl, fun B hB => hL.2 B (hIl hB)⟩
  refine ⟨I, hI, ?_⟩
  intro m hm' hSource
  have hHarmI (x : Vec d) (s : ℝ) (hs : 0 < s) (hsub : eBall x (4 * s) ⊆ U) :
      ballsMeeting (eBall x (2 * s)) (↑I : Set (LBall d)) =
        ballsMeeting (eBall x (2 * s)) (obstacleBalls t L) := by
    have hsmall : eBall x (2 * s) ⊆ U := by
      intro z hz
      apply hsub
      exact (show vecEuclideanNorm (z - x) < 2 * s from hz).trans_le
        (show 2 * s ≤ 4 * s by linarith only [hs])
    ext B
    change (B ∈ (↑I : Set (LBall d)) ∧ (B.ball ∩ eBall x (2 * s)).Nonempty) ↔
      (B ∈ obstacleBalls t L ∧ (B.ball ∩ eBall x (2 * s)).Nonempty)
    rw [hI]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.mono (inter_subset_inter_right _ hsmall)⟩, h.2⟩⟩
  have hbound := hm S ((le_max_left _ _).trans hS) hContrast hsum htail n H hH y R hR
    (closure (fixedObstacle t L)) Z I a F isClosed_closure.measurableSet hZ hcover hZU ha hF hσ hIR
    (fun a ha b hb => hcross a (hIl ha) b (hIl hb))
    (fun a ha b hb => hsame a (hIl ha) b (hIl hb))
    (fun x s hs hsub hsmall ω hω hω₁ hvol =>
      hharm x s hs hsub
        (fun B hB hb => hsmall B (by
          have hmem : B ∈ ballsMeeting (eBall x (2 * s)) (obstacleBalls t L) := ⟨hB, hb⟩
          rw [← hHarmI x s hs hsub] at hmem
          exact hmem.1) hb)
        ω hω hω₁ (by rwa [hHarmI x s hs hsub] at hvol))
    u hu m hm' hSource
  rw [show (1.5 : ℝ) = 3 / 2 by norm_num]
  refine hbound.trans ?_
  rw [ENNReal.ofReal_toReal hPMt]
  have hV : volume U = P * volume (eBall y R) :=
    volume_eBall_dilate y y hR (by norm_num)
  let k := ballEnergy (vecIndicator Z u.grad) y (2 * R) ^ m
  let J := ∫⁻ w in U, ENNReal.ofReal (sourceSize a F w ^ (2 * m))
  change M * (volume U * k + J) ≤ P * M * (volume (eBall y R) * k + J)
  rw [hV, mul_add, mul_add]
  have hmain : M * (P * volume (eBall y R) * k) = P * M * (volume (eBall y R) * k) := by ac_rfl
  rw [hmain]
  apply add_le_add_right
  calc
    _ ≤ M * (P * J) := mul_le_mul_right (by simpa only [one_mul] using mul_le_mul_left hP J) M
    _ = _ := by ac_rfl

end IsotropicDrift.Foundations.GradientCore

end
