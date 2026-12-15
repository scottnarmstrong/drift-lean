/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Foundations.ContractionClaim.ChildGrid
public import IsotropicDrift.Foundations.LABlocks.Deficits
public import IsotropicDrift.Foundations.LABlocks.SigmaStar
import IsotropicDrift.Proofs.ContrMean.Step3
import IsotropicDrift.Proofs.ContrMean.Scales
import IsotropicDrift.Proofs.ContrMean.StopProbability
import IsotropicDrift.Proofs.ContrMean.Step4Tail
import IsotropicDrift.Proofs.Contraction.Iteration
import IsotropicDrift.Proofs.ContractionStep.Deviation
import IsotropicDrift.Proofs.ContractionStep2.Absorb
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.ContractionStep2.GluingEstimate
import IsotropicDrift.Proofs.ContractionStep2.Realization
import IsotropicDrift.Proofs.CloseHarmonic.CubeEnergy
import IsotropicDrift.Proofs.CloseHarmonic.Faces
import IsotropicDrift.Proofs.ContrLocality.Main
import IsotropicDrift.Proofs.Faces.Energy
import IsotropicDrift.Proofs.GaugeSens.MarkedClosure
import IsotropicDrift.Proofs.Probability.Separated
import IsotropicDrift.Foundations.Params.Exponents

/-! # `p.contraction.step`, Steps 3 and 4: the contraction of the mean and the tail of the test

Section 10. The only external input besides the one-level contraction inequality
is the gauge-sensitivity lemma `l.S`, as an explicit hypothesis in the text of its statement:

* `contrTest_mean_step`: the one-level inequality `d_{K R} ≤ (1 - 2ν) d_R + 4 r_n^{-1.6τ}`
  (Section 10) from the Claim's inequality `e.contr.ineq` for the glued coefficient;
* `contrTest_mean_cube`: Step 3, `E A(V) ≤ (1 + ε_{n+1}/64) B_{σ_{n+1}}` for the cubes of
  side `H` (Section 10);
* `contrTest_tail`: `e.contr.tail` (Section 10, Step 4);
* `contraction_test_of_step`: the three clauses of the contraction test. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.ContractionClaim

variable {d : ℕ}

/-- The comparison `e.glue` at every realization, with the library faces estimates and marked
closure; only `l.S` is assumed. -/
private theorem contrB_stage_gluing (hd : 3 ≤ d)
    (hSens : EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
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
                  (volume.restrict (cube x₀ R \ F))))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω, InRealizationSpace p.Lam ω →
      ∀ (y : PDE.Vec d) (L R : ℝ), 0 < L → p.S.r n ≤ R →
        ∀ {ι : Type} [Fintype ι] [Nonempty ι] (z : ι → PDE.Vec d),
          (∀ i, cube (z i) R ⊆ cube y L) →
          Pairwise (Function.onFun Disjoint (fun i => cube (z i) R)) →
          volume (cube y L \ ⋃ i, cube (z i) R) = 0 →
          ∃ (c : PDE.Vec d → PDE.Mat d) (A B : Mat2 d),
            (∀ i, Set.EqOn (ContrMean.stageCoeff p run n (z i) R ω) c (cube (z i) R)) ∧
            IsCGData (cube y L) (ContrMean.stageCoeff p run n y L ω) ∧
            IsCGData (cube y L) c ∧
            IsCoarseGrainedMatrix (cube y L) (ContrMean.stageCoeff p run n y L ω) A ∧
            IsCoarseGrainedMatrix (cube y L) c B ∧
            ∀ v : Vec2 d, |dotProduct v (Matrix.mulVec (A - B) v)| ≤
              p.S.r n ^ (-(1.6 * p.K.tau p.α)) *
                dotProduct v (Matrix.mulVec (bSigma (run.sigma n)) v) :=
  gluing_comparison_of_inputs hd (faces_energy hd) (faces_gradient hd) hSens
    (marked_closure_props hd)

/-- `γ_A ≤ γ` for all constants chosen in the order of `d.parameters`. -/
private theorem contrB_gammaA_le {γ : ℝ} (hγ : 0 < γ) :
    ForHierarchyScales d fun K _ _ => K.gammaA ≤ γ := by
  unfold ForHierarchyScales EventuallyDim EventuallyScales
  have h : ∀ᶠ γA in 𝓝[>] (0 : ℝ), γA ≤ γ :=
    (eventually_le_nhds hγ).filter_mono nhdsWithin_le_nhds
  filter_upwards [h] with γA hγA
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => fun K hK _ _ _ _ E _ _ _ α _ _ => ?_
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ => hK ▸ hγA

/-- The facts about the stage which Steps 2 and 3 use, for a large base scale: tile
measurability, the faces energy bound with constant `B` and the error inequalities. -/
private theorem contrB_stage_facts (hd : 3 ≤ d) (ν : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ForHierarchyScales d fun K α S =>
      K.gammaA ≤ γ ∧
      (∀ (E : ExtraConstants d) (η Lam : ℝ), 1 ≤ Lam →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Realization d)
          (kit : Kit d) (run : Run d) (n : ℕ),
        let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
        IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
        ∀ hData : (∀ ω : RealSpace d Lam, IsCGData (cube x R)
          (ContrMean.stageCoeff p run n x R ω.val)),
        Measurable[realSigmaOn Lam (S.m n) (thicken (15 * S.r n) (cube x R))]
          (fun ω : RealSpace d Lam => coarseGrainedMatrix (cube x R)
            (ContrMean.stageCoeff p run n x R ω.val) (hData ω))) ∧
      (∀ (E : ExtraConstants d) (η Lam : ℝ), 1 ≤ Lam → Lam ≤ 1 + K.c0 →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Realization d)
          (kit : Kit d) (run : Run d) (n : ℕ),
        let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
        IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        ∀ ω, InRealizationSpace Lam ω → ∀ (x : PDE.Vec d) (R : ℝ), 0 < R →
          ∀ A : Mat2 d, IsCoarseGrainedMatrix (cube x R)
            (ContrMean.stageCoeff p run n x R ω) A →
          LoewnerLE A (B • bSigma (run.sigma n))) ∧
      ∀ n : ℕ, B * Real.exp (-(S.m n : ℝ) ^ 2) ≤ S.eps n / 10 ∧
        S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps n / 10 ∧
        156 * S.eps n * S.bigL n ^ (-(3 * K.tau α)) ≤ S.eps (n + 1) / 128 ∧
        (4 / ν + 2) * S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps (n + 1) / 128 := by
  obtain ⟨B, hB0, hB⟩ := stage_cube_energy_bound_closed hd
  have h1 := ForHierarchyScales.of_eventually_mBase (d := d)
    (fun K α S => ∀ n, B * Real.exp (-(S.m n : ℝ) ^ 2) ≤ S.eps n / 10 ∧
      S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps n / 10)
    (fun K α hα => eventually_stage_errors hd K hα B hB0)
  have h2 := ForHierarchyScales.of_eventually_mBase (d := d)
    (fun K α S => ∀ n, 156 * S.eps n * S.bigL n ^ (-(3 * K.tau α)) ≤ S.eps (n + 1) / 128 ∧
      (4 / ν + 2) * S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps (n + 1) / 128)
    (fun K α hα => ContrMean.eventually_step3 K hα ν)
  have h := ForHierarchyScales.and (contrB_gammaA_le (d := d) hγ)
    (ForHierarchyScales.and (ContrMean.stage_tile_measurable hd)
      (ForHierarchyScales.and hB (ForHierarchyScales.and h1 h2)))
  refine ⟨B, hB0, ForHierarchyScales.mono h fun K α S h => ?_⟩
  obtain ⟨hg, hm, hE, he, hs⟩ := h
  exact ⟨hg, hm, hE, fun n => ⟨(he n).1, (he n).2, (hs n).1, (hs n).2⟩⟩

/-- The one-level inequality of Step 3 (Section 10), `d_{K R} ≤ (1 - 2ν) d_R + 4 r_n^{-1.6τ}` for
`R = r_n 3^i`, `K = 3^k`, `K R ≤ H`, from the Claim's inequality `e.contr.ineq` for the glued
coefficient. -/
theorem contrTest_mean_step (hd : 3 ≤ d)
    (hSens : EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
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
                  (volume.restrict (cube x₀ R \ F)))))
    (hClaim : ∃ (k m : ℕ) (ν : ℝ), (3 : ℕ) ^ k = 2 * m + 1 ∧ 0 < k ∧ 0 < ν ∧ ν ≤ 1 / 4 ∧
      ForConstructionsK (d := d) fun p kit Ω _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        IsStepReferenceScalar p P X run n →
        ∀ i : ℕ, i + k ≤ contrExp p n → ∀ ι : ℝ, ι = 1 ∨ ι = -1 →
        ∃ (c' : Ω → PDE.Vec d → PDE.Mat d) (w₀ : Fin d → ℤ) (aW bW mW aR bR mR : ℝ),
          (∀ᵐ ω ∂P, ∀ j : Fin d → Fin (2 * m + 1),
            Set.EqOn (c' ω) (cubeCoeff p.K (holes p (run.state n (X ω)).labels)
                (run.state n (X ω)) (X ω) (run.sigma n)
                (cube (childCenter 0 (p.S.r n * 3 ^ i) m j) (p.S.r n * 3 ^ i)))
              (cube (childCenter 0 (p.S.r n * 3 ^ i) m j) (p.S.r n * 3 ^ i))) ∧
          IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ (i + k))) c' (scalarBlocks aW bW mW) ∧
          IsMeanCoarseGrained P (cube (latticePoint w₀) (p.S.r n * 3 ^ i))
            (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω))
              (X ω) (run.sigma n) (cube (latticePoint w₀) (p.S.r n * 3 ^ i)))
            (scalarBlocks aR bR mR) ∧
          deficit aW bW mW (run.sigma (n + 1)) ι ≤
            (1 - 2 * ν) * deficit aR bR mR (run.sigma (n + 1)) ι +
              2 * (deficitT aR bR (run.sigma (n + 1)) -
                deficit aR bR mR (run.sigma (n + 1)) ι) ^ 2) :
    ∃ (k : ℕ) (ν : ℝ), 0 < k ∧ 0 < ν ∧ ν ≤ 1 / 4 ∧
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        IsStepReferenceScalar p P X run n →
        ∀ i : ℕ, i + k ≤ contrExp p n → ∀ ι : ℝ, ι = 1 ∨ ι = -1 →
        ∀ a₀ b₀ μ₀ a₁ b₁ μ₁ : ℝ,
          IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ i))
            (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω))
              (X ω) (run.sigma n) (cube 0 (p.S.r n * 3 ^ i)))
            (scalarBlocks a₀ b₀ μ₀) →
          IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ (i + k)))
            (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω))
              (X ω) (run.sigma n) (cube 0 (p.S.r n * 3 ^ (i + k))))
            (scalarBlocks a₁ b₁ μ₁) →
          deficit a₁ b₁ μ₁ (run.sigma (n + 1)) ι ≤
            (1 - 2 * ν) * deficit a₀ b₀ μ₀ (run.sigma (n + 1)) ι +
              4 * p.S.r n ^ (-(1.6 * p.K.tau p.α)) := by
  obtain ⟨k, m, ν, hodd, hk, hν, hν4, hC⟩ := hClaim
  refine ⟨k, ν, hk, hν, hν4, ?_⟩
  obtain ⟨B, hB0, hfacts⟩ := contrB_stage_facts hd ν (γ := 1) one_pos
  refine ForConstructionsK.of_env ((contrB_stage_gluing hd hSens).and hC) _ hfacts ?_
  intro κ p kit Ω _ P _ a bs _ _ hη hη' hL1 hL2 hEnv hSt hEll hSc hSy _ hΦ hg run n hRun
    hInd href i hi ι hι a₀ b₀ μ₀ a₁ b₁ μ₁ h₀ h₁
  obtain ⟨hglue, hclaim⟩ := hg
  obtain ⟨-, hmeas, hE, herr⟩ := hΦ
  have hReal := ae_realize_mem_of_pos (by omega : 0 < d) hη.le hEnv hEll hSc
  have hL : p.Lam ≤ 1 + p.K.c0 := hL2.trans (add_le_add_right hη'.le _)
  obtain ⟨c', w₀, aW, bW, mW, aR, bR, mR, hEq, hW, hR, hineq⟩ :=
    hclaim run n hRun hInd href i hi ι hι
  have hh : contrExp p n ≤ p.S.m (n + 1) - p.S.m n := by unfold contrExp; omega
  have hι2 : ι ^ 2 = 1 := by rcases hι with rfl | rfl <;> norm_num
  exact ContrMean.mean_step_of_claim hd hRun hInd href hL1 hEnv hSt hSy
    (hmeas p.E p.η p.Lam hL1 P (realize a bs) kit run n hRun hInd) hReal hB0
    (hE p.E p.η p.Lam hL1 hL P (realize a bs) kit run n hRun hInd)
    (hglue run n hRun hInd) (herr n).1 (herr n).2.1 hodd (hi.trans hh) hι2 hEq hW hR hineq h₀ h₁

/-- Step 3 (Section 10): from the one-level inequality, `E A(V) ≤ (1 + ε_{n+1}/64) B_{σ_{n+1}}`
for every integer-centred cube `V` of side `H`. -/
theorem contrTest_mean_cube (hd : 3 ≤ d)
    (hSens : EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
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
                  (volume.restrict (cube x₀ R \ F)))))
    (hStep : ∃ (k : ℕ) (ν : ℝ), 0 < k ∧ 0 < ν ∧ ν ≤ 1 / 4 ∧
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        IsStepReferenceScalar p P X run n →
        ∀ i : ℕ, i + k ≤ contrExp p n → ∀ ι : ℝ, ι = 1 ∨ ι = -1 →
        ∀ a₀ b₀ μ₀ a₁ b₁ μ₁ : ℝ,
          IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ i))
            (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω))
              (X ω) (run.sigma n) (cube 0 (p.S.r n * 3 ^ i)))
            (scalarBlocks a₀ b₀ μ₀) →
          IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ (i + k)))
            (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω))
              (X ω) (run.sigma n) (cube 0 (p.S.r n * 3 ^ (i + k))))
            (scalarBlocks a₁ b₁ μ₁) →
          deficit a₁ b₁ μ₁ (run.sigma (n + 1)) ι ≤
            (1 - 2 * ν) * deficit a₀ b₀ μ₀ (run.sigma (n + 1)) ι +
              4 * p.S.r n ^ (-(1.6 * p.K.tau p.α))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      ∀ (w : Fin d → ℤ) (Y : Mat2 d),
        IsMeanCoarseGrained P (cube (latticePoint w) (contrSide p n))
          (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω))
            (X ω) (run.sigma n) (cube (latticePoint w) (contrSide p n))) Y →
        LoewnerLE Y ((1 + p.S.eps (n + 1) / 64) • bSigma (run.sigma (n + 1))) := by
  obtain ⟨k, ν, hk, hν, hν4, hS⟩ := hStep
  obtain ⟨γ, hγ, -, hdecay⟩ := ContrMean.exists_additive_decay_rate k hk hν hν4
  obtain ⟨B, hB0, hfacts⟩ := contrB_stage_facts hd ν hγ
  refine ForConstructionsK.of_env ((contrB_stage_gluing hd hSens).and hS) _ hfacts ?_
  intro κ p kit Ω _ P _ a bs _ _ hη hη' hL1 hL2 hEnv hSt hEll hSc hSy _ hΦ hg run n hRun
    hInd href w Y hY
  obtain ⟨hglue, hstep⟩ := hg
  obtain ⟨hγA, hmeas, hE, herr⟩ := hΦ
  have hReal := ae_realize_mem_of_pos (by omega : 0 < d) hη.le hEnv hEll hSc
  have hL : p.Lam ≤ 1 + p.K.c0 := hL2.trans (add_le_add_right hη'.le _)
  have h4τ : 4 * p.K.tau p.α ≤ γ := by
    have h : p.K.tau p.α ≤ p.K.gammaA / 4 :=
      (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h, hγA]
  exact ContrMean.mean_H_of_step hd hRun hInd href hL1 hEnv hSt hSy
    (hmeas p.E p.η p.Lam hL1 P (realize a bs) kit run n hRun hInd) hReal hB0
    (hE p.E p.η p.Lam hL1 hL P (realize a bs) kit run n hRun hInd)
    (hglue run n hRun hInd) (herr n).1 (herr n).2.1 hdecay (hstep run n hRun hInd href)
    (ContrMean.contr_rate_le p.S n h4τ) (herr n).2.2.1 (herr n).2.2.2 w hY

/-- `e.contr.tail` (Section 10; third clause of the contraction test), from the one-level
inequality (Section 10) and `l.S`. -/
theorem contrTest_tail (hd : 3 ≤ d)
    (hSens : EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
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
                  (volume.restrict (cube x₀ R \ F)))))
    (hStep : ∃ (k : ℕ) (ν : ℝ), 0 < k ∧ 0 < ν ∧ ν ≤ 1 / 4 ∧
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        IsStepReferenceScalar p P X run n →
        ∀ i : ℕ, i + k ≤ contrExp p n → ∀ ι : ℝ, ι = 1 ∨ ι = -1 →
        ∀ a₀ b₀ μ₀ a₁ b₁ μ₁ : ℝ,
          IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ i))
            (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω))
              (X ω) (run.sigma n) (cube 0 (p.S.r n * 3 ^ i)))
            (scalarBlocks a₀ b₀ μ₀) →
          IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ (i + k)))
            (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω))
              (X ω) (run.sigma n) (cube 0 (p.S.r n * 3 ^ (i + k))))
            (scalarBlocks a₁ b₁ μ₁) →
          deficit a₁ b₁ μ₁ (run.sigma (n + 1)) ι ≤
            (1 - 2 * ν) * deficit a₀ b₀ μ₀ (run.sigma (n + 1)) ι +
              4 * p.S.r n ^ (-(1.6 * p.K.tau p.α))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      ∀ z, P {ω | ¬ contrTest p run n (good p kit run n) z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (2 * p.K.delta1 p.α) / 2))) := by
  have hmeanH := contrTest_mean_cube hd hSens hStep
  obtain ⟨B, hB0, hfacts⟩ := contrB_stage_facts hd 1 (γ := 1) one_pos
  obtain ⟨C, hsep⟩ := separated_failures hd
  have h1 := ForHierarchyScales.of_eventually_mBase (d := d)
    (fun K α S => ∀ n,
      B * ((261 ^ d * S.capN (n + 8) : ℕ) : ℝ) *
          (S.r n / (S.r n * 3 ^ (3 * (S.m (n + 1) - S.m n) / 4))) ^ d +
        S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps n)
    (fun K α hα => ContrMean.eventually_realization hd K hα B hB0)
  have h2 := ForHierarchyScales.of_eventually_mBase (d := d)
    (fun K α S => ∀ n,
      S.r n ^ (-(7 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ≤ S.eps (n + 1) / 10 ^ 3 ∧
      S.r n ^ (-(7 * (K.upsilon α : ℝ) * K.delta1 α / 8)) ≤ 1)
    (fun K α hα => ContrMean.eventually_stop hd K hα)
  have h3 := ForHierarchyScales.of_eventually_mBase (d := d)
    (fun K α S => ∀ n,
      (4 * S.r (n + 1)) ^ d * ((4 : ℝ) ^ d * (2 * d) ^ 2 *
          (2 * Real.exp (-(((S.bigL n ^ (1 / 4 : ℝ) / 5) ^ d) *
            (S.eps (n + 1) / (400 * d)) ^ 2) / (2 * (14 * S.eps n) ^ 2)))) ≤
        Real.exp (-(S.r n ^ (2 * K.delta1 α) / 2)))
    (fun K α hα => ContrMean.eventually_tail hd K hα)
  have h4 := ForHierarchyScales.of_eventually_mBase (d := d)
    (fun K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
      20 ≤ S.r (n + 1) / contrSide p n ∧ S.r n < 2 * contrSide p n - 60 * S.r n)
    (fun K α hα => by
      obtain ⟨M, hM⟩ := eventually_contr_window_margins K hα
      exact ⟨M, fun S hS E η Lam n =>
        ⟨(hM ⟨K, E, α, S, η, Lam⟩ rfl rfl hS n).2.1,
          (hM ⟨K, E, α, S, η, Lam⟩ rfl rfl hS n).2.2.2⟩⟩)
  have hscales := ForHierarchyScales.and hfacts (ForHierarchyScales.and h1
    (ForHierarchyScales.and h2 (ForHierarchyScales.and h3 h4)))
  refine ForConstructionsK.of_env
    ((contrB_stage_gluing hd hSens).and (hsep.and hmeanH)) _ hscales ?_
  intro κ p kit Ω _ P _ a bs _ _ hη hη' hL1 hL2 hEnv hSt hEll hSc hSy _ hΦ hg run n hRun
    hInd href z
  obtain ⟨hglue, hfail, hmean⟩ := hg
  obtain ⟨⟨-, hmeas, hE, herr⟩, hreal, hstopS, htail, hwin⟩ := hΦ
  have hd0 : 0 < d := by omega
  have hReal := ae_realize_mem_of_pos hd0 hη.le hEnv hEll hSc
  have hL : p.Lam ≤ 1 + p.K.c0 := hL2.trans (add_le_add_right hη'.le _)
  have hmeas' := hmeas p.E p.η p.Lam hL1 P (realize a bs) kit run n hRun hInd
  have hB := hE p.E p.η p.Lam hL1 hL P (realize a bs) kit run n hRun hInd
  obtain ⟨hσ, hσ', hr12, hr21, hx0, hx2, hx100, -⟩ := ContrMean.step2_mean_bounds hd hRun
    hInd href hL1 hEnv hSt hSy hmeas' hReal hB0 hB (hglue run n hRun hInd) (herr n).1
    (herr n).2.1
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hε : 0 < p.S.eps n := by unfold ScaleParameters.eps; positivity
  have hε1 : p.S.eps n ≤ 1 / 100 := by
    have hr1 : 1 ≤ p.S.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
    have h : p.S.r n ^ (-p.K.tau p.α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1
        (neg_nonpos.mpr (p.K.tau_pos p.S.one_lt_alpha).le)
    exact (div_le_div_of_nonneg_right h (by norm_num)).trans (by norm_num)
  have hε' : 0 ≤ p.S.eps (n + 1) := by
    unfold ScaleParameters.eps ScaleParameters.r; positivity
  have h12 : run.sigma n ≤ (1 + 2 * p.S.eps n) * run.sigma (n + 1) :=
    ((div_le_iff₀ hσ').mp hr21).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hx2]) hσ'.le)
  have h21 : run.sigma (n + 1) ≤ (1 + 2 * p.S.eps n) * run.sigma n :=
    ((div_le_iff₀ hσ).mp hr12).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hx2]) hσ.le)
  have h2σ : run.sigma n ≤ 2 * run.sigma (n + 1) :=
    h12.trans (mul_le_mul_of_nonneg_right (by linarith only [hε1]) hσ'.le)
  have h2σ' : run.sigma (n + 1) ≤ 2 * run.sigma n :=
    h21.trans (mul_le_mul_of_nonneg_right (by linarith only [hε1]) hσ.le)
  -- the stopping probability
  have hsepn := hfail run n hRun hInd.h1_state hInd.h1_events hInd.h5 hInd.h6
  have hstop (w : Fin d → ℤ) :
      P {ω | IsStopped p run n (good p kit run n) (latticePoint w) (realize a bs ω)} ≤
        ENNReal.ofReal (p.S.eps (n + 1) / 10 ^ 3) := by
    have hH : contrSide p n ≤ p.S.r (n + 1) := by
      have hq := (hwin p.E p.η p.Lam n).1
      have hH : 0 < contrSide p n := by unfold contrSide ScaleParameters.r; positivity
      have h := (le_div_iff₀ hH).mp hq
      change 20 * contrSide p n ≤ p.S.r (n + 1) at h
      linarith only [h, hH]
    have hTpos : 0 ≤ p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
    refine (ContrMean.stopped_probability_le hd hEnv hReal (C := C)
      (fun w => (hsepn.1 w).1) hsepn.2.1
      (q := p.S.r n ^ (-(7 * (p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 8)))
      (Real.rpow_nonneg hr.le _) (hstopS n).2
      (fun A z hA => hsepn.2.2 (n + 1) (by omega) (by omega) (by omega) A z hA)
      (by linarith only [hH, hTpos]) w).trans (ENNReal.ofReal_le_ofReal (hstopS n).1)
  exact ContrMean.tail_of_mean_bound hRun hInd hL1 hEnv hSc hmeas' hReal hB0 hB
    (hglue run n hRun hInd) hσ hσ' hε hε1 hε' h12 h21 h2σ h2σ' (hreal n)
    (fun w Y hY => hmean run n hRun hInd href w Y hY) hstop (hwin p.E p.η p.Lam n).2
    (hwin p.E p.η p.Lam n).1 (ContrMean.contr_quarter_le_ratio p.S n) (htail n) hd0 z

/-- The contraction test (Section 10): locality, covariance and the tail `e.contr.tail`, from
the one-level inequality (Section 10) and `l.S`. -/
theorem contraction_test_of_step (hd : 3 ≤ d)
    (hSens : EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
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
                  (volume.restrict (cube x₀ R \ F)))))
    (hStep : ∃ (k : ℕ) (ν : ℝ), 0 < k ∧ 0 < ν ∧ ν ≤ 1 / 4 ∧
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        IsStepReferenceScalar p P X run n →
        ∀ i : ℕ, i + k ≤ contrExp p n → ∀ ι : ℝ, ι = 1 ∨ ι = -1 →
        ∀ a₀ b₀ μ₀ a₁ b₁ μ₁ : ℝ,
          IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ i))
            (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω))
              (X ω) (run.sigma n) (cube 0 (p.S.r n * 3 ^ i)))
            (scalarBlocks a₀ b₀ μ₀) →
          IsMeanCoarseGrained P (cube 0 (p.S.r n * 3 ^ (i + k)))
            (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω))
              (X ω) (run.sigma n) (cube 0 (p.S.r n * 3 ^ (i + k))))
            (scalarBlocks a₁ b₁ μ₁) →
          deficit a₁ b₁ μ₁ (run.sigma (n + 1)) ι ≤
            (1 - 2 * ν) * deficit a₀ b₀ μ₀ (run.sigma (n + 1)) ι +
              4 * p.S.r n ^ (-(1.6 * p.K.tau p.α))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      (∀ z, MeasurableSet[realSigmaOn p.Lam (p.S.m n)
            (cube (latticePoint z) (5 * p.S.r (n + 1)))]
          {ω : RealSpace d p.Lam | contrTest p run n (good p kit run n) z ω.1}) ∧
      IsCovariantEvents (fun z => contrTest p run n (good p kit run n) z) ∧
      ∀ z, P {ω | ¬ contrTest p run n (good p kit run n) z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (2 * p.K.delta1 p.α) / 2))) := by
  refine ForConstructionsK.mono
    ((contrTest_measurable_covariant hd).and (contrTest_tail hd hSens hStep))
    fun p kit _ _ P X h run n hRun hInd href => ?_
  obtain ⟨hloc, htail⟩ := h
  have h1 := hloc run n hRun hInd href
  exact ⟨h1.1, h1.2, htail run n hRun hInd href⟩

end IsotropicDrift.Construction

end
