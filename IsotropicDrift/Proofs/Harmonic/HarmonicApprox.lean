/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.ClassicalLaplacian
import IsotropicDrift.Proofs.Harmonic.Analytic
import IsotropicDrift.Proofs.Harmonic.Extension
import IsotropicDrift.Proofs.Harmonic.Geometry
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# Proposition `p.harmonic`

The harmonic approximation (Section 8), conditional on `p.extension`. The kit constants of
the witness are those of the extension, with the thresholds of Section 7 imposed on the base
scale through `mThr`: the paid-length bound for the dilated balls needs
`m_{-2}` large, the contrast `c_eff` and the hole size `g` small, and `R_sep` large.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Proposition `p.harmonic`** (Section 8). `kap` is the contrast `κ ≤ 2 c_eff` of the statement;
`ωfrac` bounds the fraction of `B_{1.6 s}(x)` covered by the `1.5`-dilates of the nonsubsumed
balls meeting `B_{2s}(x)`; `N = ‖1_{ℝ^d∖K}∇h‖_{L̲²(B_{4s}(x))}`; `g` is smooth and harmonic on `B_{1.55 s}(x)`. The Hessian bound is the one used at Section 10.
This is conditional on the statement of `p.extension`, whose constants and extension operator it
uses (Section 8). -/
theorem harmonic_of_extension (hd : 3 ≤ d)
    (hext : ∃ κ : KitConstants d, ∃ ext : Set (Label d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ,
      ∀ p, ExtSpec κ p ext) :
    ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (n : ℕ) (Bs : Set (Label d)),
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
            κ.C * (kap + ωfrac ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) * N := by
  classical
  obtain ⟨κe, ext, hExt⟩ := hext
  obtain ⟨C₀, hC₀, hana⟩ := harmonic_analytic.{0} hd (Cx := κe.C) κe.one_le_C
  have hL : 0 < 2 * cRad d * cAttach d :=
    mul_pos (mul_pos (by norm_num) (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
  have hg0 : 0 < (1000000 * ((d : ℝ) + 1))⁻¹ := by positivity
  let Mf : DimensionalConstants d → ℝ → ℕ := fun K α =>
    if h : 1 < α ∧ 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep then
      Classical.choose (exists_harmonicSampling_threshold hd h.1 h.2) else 0
  let κ : KitConstants d :=
    { κe with
      C := max κe.C C₀
      one_le_C := κe.one_le_C.trans (le_max_left _ _)
      cStar := min κe.cStar (1 / 4)
      cStar_pos := lt_min κe.cStar_pos (by norm_num)
      RStar := max κe.RStar 90001
      RStar_pos := lt_max_of_lt_right (by norm_num)
      gStar := min κe.gStar (1000000 * ((d : ℝ) + 1))⁻¹
      gStar_pos := lt_min κe.gStar_pos hg0
      mThr := fun K α => max (κe.mThr K α) (Mf K α) }
  refine ⟨κ, ?_⟩
  intro p hp n Bs hBs x s kap ωfrac a hs hkap0 hkap hω0 hω1 hnearOff hnear hrad hω h hweak
  obtain ⟨hd3, hc, hR, hg, hsum, hsum2, hm⟩ := hp
  have hpe : κe.Standing p := ⟨hd3, hc.trans (min_le_left _ _), (le_max_left _ _).trans hR,
    hg.trans (min_le_left _ _), hsum, hsum2, (le_max_left _ _).trans hm⟩
  have hkap' : kap ≤ 1 / 2 := by
    have : p.K.cEff ≤ 1 / 4 := hc.trans (min_le_right _ _)
    linarith only [hkap, this]
  have hα : 1 < p.α := p.S.one_lt_alpha
  have hSep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ p.K.rSep := by
    have h1 : (90001 : ℝ) ≤ p.K.rSep / (2 * cRad d * cAttach d) - 1 := (le_max_right _ _).trans hR
    have h2 : 90002 ≤ p.K.rSep / (2 * cRad d * cAttach d) := by linarith only [h1]
    rw [le_div_iff₀ hL] at h2
    linarith only [h2]
  have hgpos : 0 < gHole p.S := mul_pos hL (gammaStar_pos p.S)
  have hgs : 1000000 * ((d : ℝ) + 1) * gHole p.S ≤ 1 := by
    have h1 : gHole p.S ≤ (1000000 * ((d : ℝ) + 1))⁻¹ := hg.trans (min_le_right _ _)
    calc _ ≤ 1000000 * ((d : ℝ) + 1) * (1000000 * ((d : ℝ) + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hMf : Mf p.K p.α = Classical.choose (exists_harmonicSampling_threshold hd hα hSep) :=
    by simp [Mf, hα, hSep]
  have hM : Classical.choose (exists_harmonicSampling_threshold hd hα hSep) ≤ p.S.mBase :=
    hMf ▸ (le_max_right _ _).trans hm
  have hspec := @Classical.choose_spec ℕ _ (exists_harmonicSampling_threshold hd hα hSep)
  obtain ⟨ι, hι, A, hcore, hVsub, hrad'⟩ := hspec (p := p) rfl rfl hM hgpos hgs hBs x hs hrad
  obtain ⟨H, hHeq, hHn⟩ := exists_harmonic_local_extension (hExt p) hpe hBs x hs hrad h
  obtain ⟨hmeas, ⟨Ma, hMa⟩, ⟨c, hc0, hell⟩, -⟩ := hnearOff
  have hpos : ∀ᵐ y ∂volume.restrict (eBall x (4 * s)), ∀ ξ : PDE.Vec d,
      0 ≤ PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (a y)) ξ) := by
    filter_upwards [hell] with y hy ξ
    exact (mul_nonneg hc0.le (PDE.vecNormSq_nonneg ξ)).trans (hy ξ)
  have hVω : volume (⋃ i, A.ball i) ≤ ENNReal.ofReal ωfrac * volume (eBall x (1.6 * s)) :=
    (measure_mono hVsub).trans hω
  obtain ⟨g, hg1, hg2, hmeasg, hlocg, hweakg, hgrad, hhess, havg⟩ :=
    hana x hs (K := obstacleSet Bs) isClosed_closure A hcore hrad' hkap0 hkap' hω0 hω1 hVω a
      hmeas ⟨Ma, hMa⟩ hpos hnear h hweak H hHeq hHn
  refine ⟨g, PDE.classicalGradient g, ?_⟩
  intro W N
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hCκ : C₀ ≤ κ.C := le_max_right _ _
  refine ⟨hg1, hg2, fun y _ => rfl, hmeasg, hlocg, hweakg, ?_, ?_, ?_⟩
  · intro y hy
    exact (hgrad y hy).trans (mul_le_mul_of_nonneg_right hCκ hN0)
  · intro y hy ξ
    refine (hhess y hy ξ).trans (mul_le_mul_of_nonneg_right ?_ (PDE.vecEuclideanNorm_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCκ (inv_nonneg.mpr hs.le)) hN0
  · refine havg.trans (mul_le_mul_of_nonneg_right ?_ hN0)
    exact mul_le_mul_of_nonneg_right hCκ (by positivity)

end IsotropicDrift.Construction

end
