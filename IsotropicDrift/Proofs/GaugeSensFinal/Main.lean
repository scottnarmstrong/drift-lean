/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensFinal.Core
public import IsotropicDrift.Proofs.GaugeSensClose.StandingPrefix
public import IsotropicDrift.Proofs.GaugeSensClose.FillMeasConcrete
public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.Run
import IsotropicDrift.Proofs.Fill.FillKit
import IsotropicDrift.Construction.KitNonVacuity
import IsotropicDrift.Proofs.KitMisc.Partition
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic

/-!
# Lemma `l.S`: gauge sensitivity of the cube energy

The paper, Section 12. The kit constants `κ` of `p.fill` are chosen first
(their constants are dimensional), then the base `c₀` of the core estimate, which depends only on
`d` and `κ`; the depth base `C_d = Λ_n^{1/(n+1)}` is taken at least `c₀` (the last of the
dimensional constants), and the base exponent beyond the thresholds of the standing assumptions
of Section 8 and of the fills.
-/

public section

open MeasureTheory Filter Set PDE Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The concrete fills satisfy `p.fill` for one choice of kit constants (the choice of
`p_fill`, with the operators `fillL`, `fillLs` kept explicit). -/
theorem exists_concrete_fill_kit (hd : 3 ≤ d) :
    ∃ κ : KitConstants d, ∀ P : ConstructionParams d,
      FillISpec κ P fillPhi (fillL hd) (fillLs hd) := by
  obtain ⟨C, R, hC, hR, M, h⟩ := fillSpec_of_thresholds hd
  obtain ⟨Φ, hΦ⟩ := exists_mollifier d
  obtain ⟨π, hπ⟩ := IsotropicDrift.Proofs.KitMisc.exists_partitionProfile d
  let κ : KitConstants d :=
    { mollifier := Φ
      mollifier_spec := hΦ
      partition := π
      partition_spec := hπ
      C := C
      one_le_C := hC
      cStar := 1
      cStar_pos := one_pos
      RStar := R
      RStar_pos := one_pos.trans_le hR
      gStar := 1
      gStar_pos := one_pos
      vStar := 1
      vStar_pos := one_pos
      mThr := M }
  exact ⟨κ, fun P => (h κ le_rfl le_rfl (fun _ _ => le_rfl) P).1⟩

/-- A statement under the fill quantifier holds under the standing quantifier of the
hierarchy. -/
theorem forHierarchyScales_of_forFillScales
    {Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ForFillScales d Ψ) : ForHierarchyScales d Ψ := by
  obtain ⟨R, hR⟩ := h
  unfold ForHierarchyScales EventuallyDim
  refine Eventually.of_forall fun γA => Eventually.of_forall fun cEff => ?_
  filter_upwards [eventually_ge_atTop R] with rSep hrSep
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => ?_
  intro K _ _ hr _ _ E _ _ _ α hα _
  obtain ⟨N, hN⟩ := hR K (hr ▸ hrSep) α hα
  unfold EventuallyScales
  filter_upwards [eventually_ge_atTop N] with m hm
  exact Eventually.of_forall fun η S hS => hN S (hS ▸ hm)

/-- The depth base is eventually at least any given constant. -/
theorem eventuallyDim_le_cDepth (c : ℝ) : EventuallyDim d fun _ E => c ≤ E.cDepth := by
  unfold EventuallyDim
  refine Eventually.of_forall fun γA => Eventually.of_forall fun cEff =>
    Eventually.of_forall fun rSep => Eventually.of_forall fun cShell =>
    Eventually.of_forall fun cB => Eventually.of_forall fun cCap => ?_
  filter_upwards [eventually_ge_atTop c] with cDep hc
  refine Eventually.of_forall fun c0 => ?_
  intro K _ _ _ _ _ E _ _ hE
  exact hE ▸ hc

theorem loadEnergy_nonneg {σ : ℝ} (hσ : 0 < σ) (p q : Vec d) : 0 ≤ loadEnergy σ p q := by
  change 0 ≤ Sum.elim p q ⬝ᵥ (Foundations.bSigma σ *ᵥ Sum.elim p q)
  rw [Foundations.dotProduct_bSigma_mulVec]
  exact add_nonneg (mul_nonneg hσ.le (vecNormSq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hσ.le) (vecNormSq_nonneg _))

/-- **Lemma `l.S`**, gauge sensitivity of the cube energy (Section 12), with
`Λ_n = C_d^{n+1}`, `Q = x₀ + R□₀`, `D₀ = Q \ F` and `E_± = Q \ K_±`. The norms of `G` and `G/χ`
are the unnormalized `L^d(D₀)` norms; the other norms are normalized by `|Q|`. -/
theorem gauge_sensitivity (hd : 3 ≤ d) :
    EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    EventuallyScales (K := K) (α := α) fun S _ =>
    ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
    ∀ (x₀ : PDE.Vec d) (R σ : ℝ), 0 < R → 0 < σ →
    ∀ F : Set (PDE.Vec d), IsClosed F → F ⊆ closure (cube x₀ R) →
    ∀ aplus aminus : PDE.Vec d → PDE.Mat d,
      IsCGData (cube x₀ R) aplus → IsCGData (cube x₀ R) aminus →
    ∀ Im Iu : Finset (Label d), (Im : Set (Label d)) ⊆ H → (Iu : Set (Label d)) ⊆ H →
    -- (S1)
    (∀ β ∈ Im, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ F ∩ cube x₀ R) →
    (∀ β ∈ Iu, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ cube x₀ R \ F) →
    -- (S2)
    ∀ (M : ℝ) (Kplus Kminus : Set (PDE.Vec d)), 1 ≤ M → IsClosed Kplus → IsClosed Kminus →
      Kplus ⊆ (⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
        closedEBall β.center (6 * (cRad d * β.radius))) →
      Kminus ⊆ (⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
        closedEBall β.center (6 * (cRad d * β.radius))) →
    ∀ Aplus Aminus : Mat2 d, IsCoarseGrainedMatrix (cube x₀ R) aplus Aplus →
      IsCoarseGrainedMatrix (cube x₀ R) aminus Aminus →
      LoewnerLE Aplus (M • bSigma σ) → LoewnerLE Aminus (M • bSigma σ) →
      (∀ᵐ x ∂volume.restrict (cube x₀ R \ Kplus), matOpNorm (aplus x) ≤ 2) →
      (∀ᵐ x ∂volume.restrict (cube x₀ R \ Kminus), matOpNorm (aminus x) ≤ 2) →
      (∀ (c : PDE.Vec d → PDE.Mat d) (Kc : Set (PDE.Vec d)),
        (c = aplus ∧ Kc = Kplus) ∨ (c = aminus ∧ Kc = Kminus) →
        ∀ (p q : PDE.Vec d) (u v : PDE.H1Function (cube x₀ R)),
          IsCGPotentials (cube x₀ R) c p q u v →
          avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) (cube x₀ R) ((cube x₀ R \ Kc).indicator fun x =>
              Real.sqrt (PDE.vecNormSq (u.grad x) + PDE.vecNormSq (v.grad x) +
                PDE.vecNormSq (u.grad x + v.grad x) +
                PDE.vecNormSq (PDE.matVecMul (c x) (u.grad x) -
                  PDE.matVecMul (c x).transpose (v.grad x)))) ≤
            ENNReal.ofReal (M * Real.sqrt (loadEnergy σ p q))) →
    -- (S3)
    ∀ lamStar : ℝ, 0 < lamStar → lamStar ≤ 1 →
      (∀ᵐ x ∂volume.restrict (cube x₀ R \ F), ∀ ξ : PDE.Vec d,
        lamStar * PDE.vecNormSq ξ ≤
            PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (aplus x)) ξ) ∧
          lamStar * PDE.vecNormSq ξ ≤
            PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (aminus x)) ξ)) →
    ∀ (χ : PDE.Vec d → ℝ) (Dχ : PDE.Vec d → PDE.Vec d) (j : PDE.Vec d → PDE.Mat d)
      (Dj : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
      IsW1pLocOn (cube x₀ R \ F) (2 * d : ℕ) χ Dχ →
      (∀ i k, IsW1pLocOn (cube x₀ R \ F) (2 * d : ℕ) (fun x => j x i k) (Dj i k)) →
      (∀ᵐ x ∂volume.restrict (cube x₀ R \ F),
        0 < χ x ∧ (j x).transpose = -j x ∧ aplus x = χ x • aminus x - j x) →
    ∀ G : PDE.Vec d → PDE.Vec d,
      (G = fun x k => PDE.matVecMul (aminus x).transpose (Dχ x) k - ∑ i, Dj i k x i) →
      MemLp (fun x => PDE.vecEuclideanNorm (G x)) (d : ℕ) (volume.restrict (cube x₀ R \ F)) →
      MemLp (fun x => PDE.vecEuclideanNorm (G x) / χ x) (d : ℕ)
        (volume.restrict (cube x₀ R \ F)) →
    -- conclusion `e.lemmaS`
    ∀ p q : PDE.Vec d,
      ENNReal.ofReal |dotProduct (vec2 p q) (Matrix.mulVec (Aplus - Aminus) (vec2 p q))| ≤
        ENNReal.ofReal (E.cDepth ^ (n + 1) * M ^ 2 * loadEnergy σ p q) *
          (ENNReal.ofReal
              (((volume F).toReal / (volume (cube x₀ R)).toReal) ^ (1 - 1 / (2 * (d : ℝ)))) +
            avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) (cube x₀ R)
              (((cube x₀ R \ F) \ ⋃ β ∈ Iu,
                  closedEBall β.center (6 * (cRad d * β.radius))).indicator
                fun x => matOpNorm (aplus x - aminus x)) +
            ENNReal.ofReal lamStar⁻¹ *
              (eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (d : ℕ)
                  (volume.restrict (cube x₀ R \ F)) +
                eLpNorm (fun x => PDE.vecEuclideanNorm (G x) / χ x) (d : ℕ)
                  (volume.restrict (cube x₀ R \ F)))) := by
  obtain ⟨κ, hκ⟩ := exists_concrete_fill_kit hd
  obtain ⟨c₀, hc₀, hcore⟩ := gauge_core hd κ
  have hall := eventuallyDim_and
    (eventuallyDim_and (eventually_standing hd κ)
      (forHierarchyScales_of_forFillScales (fillMeas_concrete hd))) (eventuallyDim_le_cDepth c₀)
  refine eventuallyDim_mono (fun K E hKE α hα hαd => ?_) hall
  obtain ⟨⟨hs, hm⟩, hc⟩ := hKE
  refine eventuallyScales_mono (fun S η hSη => ?_)
    (eventuallyScales_and (hs α hα hαd) (hm α hα hαd))
  obtain ⟨hSt, hMs⟩ := hSη
  intro n H hH x₀ R σ hR hσ F hF hFQ aplus aminus hap ham Im Iu hIm hIu hS1m hS1u M Kplus Kminus hM
    hKp hKm hKpS hKmS Aplus Aminus hAp hAm hLp hLm hbp hbm hpot lamStar hlam hlam1 hell χ Dχ j Dj hχ
    hj hrel G hG hGd hGdχ p q
  refine (hcore (P := ⟨K, E, α, S, η, 0⟩) (hκ _) (hSt 0)
    (fun n I Ω hI => hMs E η 0 n I Ω hI) n H hH x₀ R σ hR hσ F hF hFQ aplus aminus hap ham Im Iu
    hIm hIu hS1m hS1u M Kplus Kminus hM hKp hKm hKpS hKmS Aplus Aminus hAp hAm hLp hLm hbp hbm hpot
    lamStar hlam hlam1 hell χ Dχ j Dj hχ hj hrel G hG hGd hGdχ p q).trans ?_
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have hM0 : 0 ≤ M ^ 2 * loadEnergy σ p q :=
    mul_nonneg (sq_nonneg M) (loadEnergy_nonneg hσ p q)
  have hpow : c₀ ^ (n + 1) ≤ E.cDepth ^ (n + 1) := pow_le_pow_left₀ (zero_le_one.trans hc₀) hc _
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hpow hM0

end IsotropicDrift.Construction

end
