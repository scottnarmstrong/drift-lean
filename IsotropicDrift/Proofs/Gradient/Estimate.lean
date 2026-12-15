/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.ClassicalLaplacian
import IsotropicDrift.Foundations.GradientCore.Core
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Gradient.EnlargementGeometry
import IsotropicDrift.Proofs.Gradient.FixedGeometry
import IsotropicDrift.Proofs.Gradient.Harmonic
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Proofs.Hierarchy.Scales

/-! # Gradient estimates off fixed and increasing holes -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem choose_base_threshold {P : DimensionalConstants d → Prop}
    {Q : DimensionalConstants d → ℝ → ℕ → Prop}
    (h : ∀ {K α}, P K → 1 < α → ∃ N, Q K α N) :
    ∃ T : DimensionalConstants d → ℝ → ℕ, ∀ {K α}, P K → 1 < α → Q K α (T K α) := by
  classical
  refine ⟨fun K α => if hp : P K ∧ 1 < α then (h hp.1 hp.2).choose else 0, ?_⟩
  intro K α hK hα
  dsimp only
  rw [dite_eq_left (And.intro hK hα)]
  exact (h hK hα).choose_spec

private theorem fixed_subset_of_buffer {t₁ t₂ : ℝ} {L : Set (LBall d)}
    (hpos : ∀ B ∈ obstacleBalls t₁ L, 0 < B.radius)
    (hbuf : ∀ B ∈ obstacleBalls t₁ L, eBall B.center (1.02 * B.radius) ⊆ fixedObstacle t₂ L) :
    closure (fixedObstacle t₁ L) ⊆ closure (fixedObstacle t₂ L) := by
  apply closure_mono
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
  exact hbuf B hB ((show PDE.vecEuclideanNorm (x - B.center) < B.radius from hxB).trans_le
    (le_mul_of_one_le_left (hpos B hB).le (by norm_num)))

/-- **Theorem `t.gradient`** (Section 8), (i) and (ii); `‖1_S f‖` is the volume-normalized norm of the
restriction (Section 8). `B = B_R(y)`, `u ∈ H¹(2B)` solves `∇·(a ∇u + F) = 0` weakly in `2B`. -/
theorem gradient_of_harmonic (hd : 3 ≤ d)
    (hHarmonic :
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
              κ.C * (kap + ωfrac ^ min (1 / 4 : ℝ) (1 / (d : ℝ))) * N) :
    ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (y : PDE.Vec d) (R : ℝ),
      0 < R → ∀ (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d)
        (u : PDE.H1Function (eBall y (2 * R))),
        (∀ ψ : PDE.H10Function (eBall y (2 * R)),
          ∫ x in eBall y (2 * R), PDE.vecDot (PDE.matVecMul (a x) (u.grad x) + F x) (ψ.grad x) = 0) →
        (∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
          NearIdentityOff p (eBall y (2 * R)) (obstacleSet Bs₁) a →
          ∀ q ∈ ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
            VecMemLp q (eBall y (2 * R)) F →
            VecMemLp q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
            vecAvgLpNorm q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
              ENNReal.ofReal κ.C *
                (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (obstacleSet Bs₁)ᶜ u.grad) +
                  avgLpNorm q (eBall y (2 * R)) (sourceSize a F))) ∧
        (∀ (n : ℕ) (Us Vs : Set (Label d)), IsIncreasingPairBalls p n Us Vs →
          NearIdentityOff p (eBall y (2 * R)) (ballsSet Us) a →
          VecMemLp (2 * d : ℕ) (eBall y (2 * R)) F →
          VecMemLp (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ∧
          vecAvgLpNorm (2 * d : ℕ) (eBall y R) (vecIndicator (ballsSet Vs)ᶜ u.grad) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (κ.C * ((n : ℝ) + 10) ^ 2)) *
              (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (ballsSet Us)ᶜ u.grad) +
                avgLpNorm (2 * d : ℕ) (eBall y (2 * R)) (sourceSize a F))) := by
  obtain ⟨κₕ, hHarm⟩ := hHarmonic
  obtain ⟨C, _, cStar, ρStar, gStar, vStar, hc, _, hg, hv, hCore⟩ :=
    Foundations.GradientCore.gradient_core hd κₕ.C (zero_le_one.trans κₕ.one_le_C)
  obtain ⟨T, hT⟩ := choose_base_threshold
    (fun {K α} hK hα => hCore (D := K) (α := α) hK hα)
  let Asep := 2 * cRad d * cAttach d
  let sep : DimensionalConstants d → Prop := fun K => 100000002 * Asep ≤ K.rSep
  have hEnlarge := fun {K : DimensionalConstants d} {α : ℝ} (hK : sep K) (hα : 1 < α) =>
    gradient_enlargement_geometry hd hK hα
  obtain ⟨T', hT'⟩ := choose_base_threshold
    (fun {K α} hK hα => hEnlarge (K := K) (α := α) hK hα)
  let G := 1000000 * ((d : ℝ) + 1)
  have hG : 0 < G := by dsimp [G]; positivity
  let κ : KitConstants d :=
    { κₕ with
      C := max κₕ.C C
      one_le_C := κₕ.one_le_C.trans (le_max_left _ _)
      cStar := min κₕ.cStar cStar
      cStar_pos := lt_min κₕ.cStar_pos hc
      RStar := max (max κₕ.RStar ρStar) 100000002
      RStar_pos := κₕ.RStar_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
      gStar := min (min κₕ.gStar gStar) G⁻¹
      gStar_pos := lt_min (lt_min κₕ.gStar_pos hg) (inv_pos.mpr hG)
      vStar := min κₕ.vStar vStar
      vStar_pos := lt_min κₕ.vStar_pos hv
      mThr := fun K α => max (max (T K α) (T' K α)) (max (κₕ.mThr K α) ⌈100 / K.tau α⌉₊) }
  refine ⟨κ, ?_⟩
  intro p hp
  obtain ⟨hd', hc', hsep, hg', hsum, hv', hm⟩ := hp
  have hCoreSep : ρStar ≤ p.K.rSep / Asep - 1 :=
    ((le_max_right κₕ.RStar _).trans (le_max_left _ _)).trans hsep
  have hκₕ : κₕ.Standing p := ⟨hd', hc'.trans (min_le_left _ _),
    ((le_max_left _ ρStar).trans (le_max_left _ _)).trans hsep,
    hg'.trans ((min_le_left _ _).trans (min_le_left _ _)), hsum, hv'.trans (min_le_left _ _),
    ((le_max_left _ ⌈100 / p.K.tau p.α⌉₊).trans (le_max_right _ _)).trans hm⟩
  have hAsep : 0 < Asep := mul_pos (mul_pos (by norm_num) (cRad_pos d))
    (zero_lt_one.trans_le (one_le_cAttach d))
  have hsepQ : 100000002 ≤ p.K.rSep / Asep :=
    ((le_max_right _ _).trans hsep).trans (sub_le_self _ zero_le_one)
  have hEnlargeSep : sep p.K := (le_div_iff₀ hAsep).mp hsepQ
  have hFixedSep : 100 * (cRad d * cAttach d) ≤ p.K.rSep := by
    have h := (le_div_iff₀ hAsep).mp (show (50 : ℝ) ≤ p.K.rSep / Asep from
      (by norm_num : (50 : ℝ) ≤ 100000002).trans hsepQ)
    unfold Asep at h
    linarith only [h]
  have hBaseFixed : 100 ≤ p.K.tau p.α * p.S.mBase := by
    have hNat : ⌈100 / p.K.tau p.α⌉₊ ≤ p.S.mBase :=
      ((le_max_right (κₕ.mThr p.K p.α) _).trans (le_max_right _ _)).trans hm
    have hτ := hierarchy_tau_pos (K := p.K) p.S.one_lt_alpha
    have h : 100 / p.K.tau p.α ≤ (p.S.mBase : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hNat)
    rw [mul_comm]
    exact (div_le_iff₀ hτ).mp h
  have hGapPos : 0 < gHole p.S := mul_pos hAsep (gammaStar_pos p.S)
  have hGapSmall : G * gHole p.S ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hg'.trans (min_le_right _ G⁻¹)) hG.le
    exact h.trans_eq (mul_inv_cancel₀ hG.ne')
  have hBaseEnlarge : T' p.K p.α ≤ p.S.mBase :=
    ((le_max_right (T p.K p.α) _).trans (le_max_left _ _)).trans hm
  have hGeom := hT' (K := p.K) (α := p.α) hEnlargeSep p.S.one_lt_alpha p.S hBaseEnlarge
  have hBase : T p.K p.α ≤ p.S.mBase :=
    ((le_max_left _ (T' p.K p.α)).trans (le_max_left _ _)).trans hm
  have hEstimate := hT (K := p.K) (α := p.α) hCoreSep p.S.one_lt_alpha p.S hBase
    (hc'.trans (min_le_right _ cStar)) (hg'.trans ((min_le_left _ _).trans (min_le_right _ gStar)))
    hsum (hv'.trans (min_le_right _ vStar))
    (fun n H hH A L _ hA hL t ht ht' =>
      gradient_fixed_radii hd hH hL hA ht ht' hFixedSep hBaseFixed hGapPos hGapSmall)
    (fun n H hH A L _ hA hL t ht ht' =>
      listUnion_subset_fixedObstacle hd hH hL hA ht ht' hFixedSep hBaseFixed hGapPos hGapSmall)
    (fun n H hH A L _ hA hL t₁ t₂ ht₁ ht₁₂ ht₂ hδ =>
      gradient_fixed_buffer hd hH hL hA ht₁ ht₁₂ ht₂ hδ hFixedSep hBaseFixed hGapPos hGapSmall)
    (fun n H hH => (hGeom n H hH).1)
    (fun n H hH i j hij => ((hGeom n H hH).2 i j hij).2)
    (harmonic_for_gradient hHarm p hκₕ)
  intro y R hR a F u hsol
  obtain ⟨hFixed, hIncreasing⟩ := hEstimate y R hR a F u hsol
  have hCκ : C ≤ κ.C := le_max_right _ _
  constructor
  · intro n Bs₁ Bs₂ hPair ha q hq hF
    obtain ⟨H, hH, A, t₁, t₂, L, hA', hA, hL, ht₁, ht₁₂, ht₂, hδ, rfl, rfl⟩ := hPair
    rw [obstacleSet_retainedLabels] at ha
    rw [obstacleSet_retainedLabels, obstacleSet_retainedLabels]
    have hδ' : t₁ / 25 ≤ t₂ - t₁ := by
      have h := (le_div_iff₀ (show 0 < 2 * t₁ by linarith only [ht₁])).mp hδ
      linarith only [h]
    have hSub := fixed_subset_of_buffer
      (fun B hB => retained_member_pos hd hH hL ht₁ (ht₁₂.le.trans ht₂) hB)
      (gradient_fixed_buffer hd hH hL hA' ht₁ ht₁₂ ht₂ hδ' hFixedSep hBaseFixed hGapPos hGapSmall)
    have hBounds m hm := hFixed n H hH A L hA hA' hL t₁ t₂ ht₁ ht₁₂ ht₂ hδ hSub ha m hm
    rcases (show q = ((2 * d : ℕ) : ℝ≥0∞) ∨ q = ((4 * d : ℕ) : ℝ≥0∞) from hq) with rfl | rfl
    · simp only [Nat.cast_mul, Nat.cast_ofNat] at hF ⊢
      obtain ⟨hMem, hNorm⟩ := hBounds d (mem_insert _ _) hF
      exact ⟨hMem, hNorm.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCκ) _)⟩
    · have hq' : ((4 * d : ℕ) : ℝ≥0∞) = 2 * ((2 * d : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (show 4 * d = 2 * (2 * d) by omega)
      rw [hq'] at hF ⊢
      obtain ⟨hMem, hNorm⟩ := hBounds (2 * d) (mem_insert_of_mem _ (mem_singleton _)) hF
      exact ⟨hMem, hNorm.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCκ) _)⟩
  · intro n Us Vs hPair ha hF
    obtain ⟨hn, H, hH, j, _, i, hij, rfl, rfl⟩ := hPair
    rw [show ballsSet (dilatedBalls p n H i) = ballsUnion (wBalls n H i) from dilatedSet_eq_wSet p n H i] at ha
    rw [show ballsSet (dilatedBalls p n H i) = ballsUnion (wBalls n H i) from dilatedSet_eq_wSet p n H i,
      show ballsSet (dilatedBalls p n H j) = ballsUnion (wBalls n H j) from dilatedSet_eq_wSet p n H j]
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hF ⊢
    obtain ⟨hMem, hNorm⟩ := hIncreasing n hn H hH i j hij ((hGeom n H hH).2 i j hij).1 ha hF
    have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_right hCκ (sq_nonneg ((n : ℝ) + 10)))
    exact ⟨hMem, hNorm.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hPow) _)⟩

end IsotropicDrift.Construction
