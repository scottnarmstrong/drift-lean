/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.ClassicalLaplacian
public import PDEFoundation.Sobolev.Mean
public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.GeometryInterface
import IsotropicDrift.Proofs.FixedObstacle.Decision
public import IsotropicDrift.Proofs.FixedObstacle.RetainedLabels

/-! # The translation of harmonic approximation to the gradient proof -/

public section

open PDE MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem toLabel_union {I : Set (LBall d)} {f : ℝ → ℝ} :
    (⋃ β ∈ LBall.toLabel '' I, eBall β.center (f β.radius)) =
      ⋃ B ∈ I, eBall B.center (f B.radius) := by
  simp only [biUnion_image, LBall.toLabel]

private theorem labelsMeeting_toLabel (W : Set (Vec d)) (I : Set (LBall d)) :
    labelsMeeting W (LBall.toLabel '' I) = LBall.toLabel '' ballsMeeting W I := by
  ext β
  constructor
  · rintro ⟨⟨B, hB, rfl⟩, hmeet⟩
    exact ⟨B, ⟨hB, hmeet⟩, rfl⟩
  · rintro ⟨B, ⟨hB, hmeet⟩, rfl⟩
    exact ⟨⟨B, hB, rfl⟩, hmeet⟩

private theorem meets_of_closure_meets {E W : Set (Vec d)} (hW : IsOpen W)
    (h : (closure E ∩ W).Nonempty) : (E ∩ W).Nonempty := by
  obtain ⟨z, hzE, hzW⟩ := h
  obtain ⟨w, hwW, hwE⟩ := mem_closure_iff.mp hzE W hW hzW
  exact ⟨w, hwE, hwW⟩

/-- The statement harmonic approximation gives the harmonic input of
`gradient_core` with the same constant and at contrast `2 * p.K.cEff`. -/
theorem harmonic_for_gradient
    {κ : KitConstants d}
    (hHarm : ∀ p : ConstructionParams d, κ.Standing p → ∀ (n : ℕ) (Bs : Set (Label d)),
      IsFixedObstacleBalls p n Bs → ∀ (x : PDE.Vec d) (s kap ωfrac : ℝ) (a : PDE.Vec d → PDE.Mat d),
        0 < s → 0 < kap → kap ≤ 2 * p.K.cEff → 0 ≤ ωfrac → ωfrac ≤ 1 →
        NearIdentityOff p (eBall x (4 * s)) (obstacleSet Bs) a →
        (∀ᵐ y ∂volume.restrict (eBall x (4 * s) \ obstacleSet Bs), OpNormLe (a y - 1) kap) →
        (∀ β ∈ Bs, (closure (eBall β.center β.radius) ∩ eBall x (2 * s)).Nonempty →
          β.radius ≤ etaExt d * s) →
        volume (eBall x (1.6 * s) ∩ ⋃ β ∈ labelsMeeting (eBall x (2 * s)) Bs,
            eBall β.center (1.5 * β.radius)) ≤ ENNReal.ofReal ωfrac * volume (eBall x (1.6 * s)) →
        ∀ h : PDE.H1Function (eBall x (4 * s)),
          (∀ ψ : PDE.H10Function (eBall x (4 * s)),
            ∫ y in eBall x (4 * s), PDE.vecDot (PDE.matVecMul (a y) (h.grad y)) (ψ.grad y) = 0) →
        ∃ (g : PDE.Vec d → ℝ) (Dg : PDE.Vec d → PDE.Vec d),
          let W := eBall x (1.55 * s)
          let N := (vecAvgLpNorm 2 (eBall x (4 * s)) (vecIndicator (obstacleSet Bs)ᶜ h.grad)).toReal
          ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
          (∀ y ∈ W, PDE.euclideanCoordLaplacian g y = 0) ∧
          (∀ y ∈ W, Dg y = fun i => PDE.euclideanCoordDeriv i g y) ∧
          AEStronglyMeasurable Dg (volume.restrict W) ∧ LocallyIntegrableOn Dg W volume ∧
          PDE.HasWeakGradientOn W g Dg ∧
          (∀ y ∈ eBall x (1.51 * s), PDE.vecEuclideanNorm (Dg y) ≤ κ.C * N) ∧
          (∀ y ∈ eBall x s,
            OpNormLe (fun i j => PDE.euclideanCoordSecondDeriv i j g y) (κ.C * s⁻¹ * N)) ∧
          Real.sqrt (⨍ y in eBall x (1.45 * s),
              ((obstacleSet Bs)ᶜ.indicator (fun y => PDE.vecNormSq (h.grad y - Dg y)) y +
                (obstacleSet Bs).indicator (fun y => PDE.vecDot (h.grad y)
                  (PDE.matVecMul (PDE.symmPart (a y)) (h.grad y))) y)) ≤
            κ.C * (kap + ωfrac ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) * N)
    (p : ConstructionParams d) (hp : κ.Standing p) :
    ∀ n (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (A : ℝ) (L : Set (LBall d)), 1 ≤ A → A ≤ 2 * cAttach d → IsRescaledList H A L →
        ∀ t : ℝ, 1.05 ≤ t → t ≤ 2.50 →
        let K := closure (fixedObstacle t L)
        ∀ (a : Vec d → Mat d) (x : Vec d) (s : ℝ), 0 < s →
          IsNearIdentityOff p.K.cEff (eBall x (4 * s)) K a →
          (∀ B ∈ obstacleBalls t L, (B.ball ∩ eBall x (2 * s)).Nonempty →
            B.radius ≤ etaExt d * s) →
          ∀ ω : ℝ, 0 ≤ ω → ω ≤ 1 →
            volume (eBall x (1.6 * s) ∩
                ⋃ B ∈ ballsMeeting (eBall x (2 * s)) (obstacleBalls t L), eBall B.center (1.5 * B.radius)) ≤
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
                (∀ w ∈ eBall x (1.51 * s), vecEuclideanNorm (Dg w) ≤ κ.C * Nₕ) ∧
                Real.sqrt (integralAverage (eBall x (1.45 * s)) (fun w =>
                  Kᶜ.indicator (fun z => vecNormSq (h.grad z - Dg z)) w +
                  K.indicator (fun z => vecDot (h.grad z)
                    (matVecMul (symmPart (a z)) (h.grad z))) w)) ≤
                  κ.C * (2 * p.K.cEff + ω ^ min (1 / 4 : ℝ) (1 / d)) * Nₕ := by
  intro n H hH A L hA hA' hL t ht ht'
  dsimp only
  intro a x s hs ha hRadius ω hω hω' hVol h hsol
  have hFixed : IsFixedObstacleBalls p n (retainedLabels t L) :=
    ⟨H, hH, A, t, L, hA', hA, hL, ht, ht', rfl⟩
  have hNear : NearIdentityOff p (eBall x (4 * s)) (obstacleSet (retainedLabels t L)) a := by
    rw [obstacleSet_retainedLabels]
    exact ha
  have hContrast : 0 < 2 * p.K.cEff := mul_pos (by norm_num) p.K.cEff_pos
  obtain ⟨g, Dg, hSmooth, hLap, hGrad, hMeas, _, _, hSup, _, hErr⟩ :=
    hHarm p hp n (retainedLabels t L) hFixed x s (2 * p.K.cEff) ω a hs hContrast le_rfl hω hω'
      hNear hNear.2.2.2
      (by
        rintro β ⟨B, hB, rfl⟩ hmeet
        exact hRadius B hB (meets_of_closure_meets (isOpen_eBall x (2 * s)) hmeet))
      (by
        rw [retainedLabels, labelsMeeting_toLabel, toLabel_union]
        exact hVol)
      h hsol
  refine ⟨g, Dg, hSmooth, hLap, hGrad, hMeas, ?_, ?_⟩
  · rwa [obstacleSet_retainedLabels] at hSup
  · simpa only [obstacleSet_retainedLabels, setAverage_eq, Measure.real, smul_eq_mul,
      integralAverage] using hErr

end IsotropicDrift.Construction

end
