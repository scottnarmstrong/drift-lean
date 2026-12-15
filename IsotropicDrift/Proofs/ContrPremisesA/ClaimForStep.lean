/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.ContrPremisesA.Main
public import IsotropicDrift.Proofs.ContrMean.Targets
import IsotropicDrift.Proofs.ContrMean.TileData
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.ContractionStep2.StepSigma
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.ContractionStep2.GluingEstimate
import IsotropicDrift.Proofs.ContractionStep2.Realization
import IsotropicDrift.Proofs.CloseHarmonic.CubeEnergy
import IsotropicDrift.Proofs.CloseHarmonic.Faces
import IsotropicDrift.Proofs.Faces.Energy
import IsotropicDrift.Proofs.GaugeSens.MarkedClosure

/-!
# The one-level contraction of the mean (Step 3 of `p.contraction.step`, Section 10)

`contr_claim_hyp` is the hypothesis `hClaim` of `contrTest_mean_step`: from the glued-claim step
(`glued_claim_step`: premises (a), (b), (c) and the Claim of Section 10) and the library stage
facts it produces, for every stage, the glued coefficient with its means and the contraction
inequality `e.contr.ineq` at `σ_{n+1}`. `contr_hStep` composes with `contrTest_mean_step` and
delivers `hStep` of `contrTest_mean_cube`. The gauge sensitivity `l.S` is the hypothesis `hSens`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations Foundations.ContractionClaim

variable {d : ℕ}

private theorem sigma_succ_mem_Icc {σ σ' ε : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (h1 : |σ - 1| ≤ 1 / 8) (hε1 : ε ≤ 1 / 10 ^ 4)
    (hlog : |Real.log (σ' / σ)| ≤ 2 * ε) : σ' ∈ Icc (1 / 2 : ℝ) 2 := by
  have hy := abs_le.mp hlog
  have hσl := (abs_le.mp h1).1
  have hσu := (abs_le.mp h1).2
  have hexp : Real.exp (Real.log (σ' / σ)) = σ' / σ := Real.exp_log (div_pos hσ' hσ)
  have hexp' : Real.exp (-Real.log (σ' / σ)) = σ / σ' := by
    rw [Real.exp_neg, hexp, inv_div]
  have h2 := Real.add_one_le_exp (Real.log (σ' / σ))
  have h3 := Real.add_one_le_exp (-Real.log (σ' / σ))
  rw [hexp] at h2
  rw [hexp'] at h3
  have h4 : (Real.log (σ' / σ) + 1) * σ ≤ σ' := by
    have := (le_div_iff₀ hσ).mp h2
    linarith only [this]
  have h5 : (-Real.log (σ' / σ) + 1) * σ' ≤ σ := by
    have := (le_div_iff₀ hσ').mp h3
    linarith only [this]
  have h6 : (1 - 2 * ε) * σ ≤ (Real.log (σ' / σ) + 1) * σ :=
    mul_le_mul_of_nonneg_right (by linarith only [hy.1]) hσ.le
  have h7 : (1 - 2 * ε) * σ' ≤ (-Real.log (σ' / σ) + 1) * σ' :=
    mul_le_mul_of_nonneg_right (by linarith only [hy.2]) hσ'.le
  constructor
  · nlinarith only [h4, h6, hσl, hε1, hσ]
  · nlinarith only [h5, h7, hσu, hε1, hσ']

/-- **The Claim at one level (Section 10)**: the hypothesis `hClaim` of `contrTest_mean_step`. -/
theorem contr_claim_hyp (hd : 3 ≤ d)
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
    :
    ∃ (k m : ℕ) (ν : ℝ), (3 : ℕ) ^ k = 2 * m + 1 ∧ 0 < k ∧ 0 < ν ∧ ν ≤ 1 / 4 ∧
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
                deficit aR bR mR (run.sigma (n + 1)) ι) ^ 2 := by
  classical
  obtain ⟨C₁, k, m, hodd, hC₁, hscale, H⟩ := glued_claim_step hd
  have hC : 0 < C₁ := zero_lt_one.trans_le hC₁
  have hk : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, pow_zero] at hscale
    have hs : 1 ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 0 < d))
    linarith only [hscale, hs]
  have hν4 : 1 / (4 * C₁) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hC₁])
  refine ⟨k, m, 1 / (4 * C₁), hodd, hk, by positivity, hν4, ?_⟩
  obtain ⟨B, hB0, hBfacts⟩ := stage_cube_energy_bound_closed hd
  have hl := stage_log_ratio_of_inputs hd (faces_energy hd) (faces_gradient hd) hSens
    (marked_closure_props hd)
  have hg := gluing_comparison_of_inputs hd (faces_energy hd) (faces_gradient hd) hSens
    (marked_closure_props hd)
  refine ForConstructionsK.of_env ((hg.and hl).and H) _ hBfacts ?_
  intro κ p kit Ω _ P _ a bs hα hαd hη hη' hL1 hL2 hEnv hSt hEll hSc hSy hk' hΦ ⟨⟨hglue, hlog⟩, hH⟩
    run n hRun hInd href i _ ι hι
  have hReal := ae_realize_mem_of_pos (by omega : 0 < d) hη.le hEnv hEll hSc
  have hL : p.Lam ≤ 1 + p.K.c0 := hL2.trans (add_le_add_right hη'.le _)
  obtain ⟨hσ, hσ', hlg⟩ := hlog run n hRun hInd href
  have hr1 : 1 ≤ p.S.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hε0 : 0 ≤ p.S.eps n := by unfold ScaleParameters.eps ScaleParameters.r; positivity
  have hε1 : p.S.eps n ≤ 1 / 10 ^ 4 := by
    unfold ScaleParameters.eps
    have h : p.S.r n ^ (-p.K.tau p.α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1 (neg_nonpos.mpr (p.K.tau_pos p.S.one_lt_alpha).le)
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hσr := sigma_succ_mem_Icc hσ hσ' (hInd.h3_sigma.trans (by linarith only [p.K.cEff_le])) hε1 hlg
  exact hH ‹_› run n hRun hInd hReal hB0
    (hΦ p.E p.η p.Lam hL1 hL P (realize a bs) kit run n hRun hInd) (hglue run n hRun hInd) i hσr ι hι

/-- **`hStep` of `contrTest_mean_cube`** (Section 10): the one-level mean contraction
`d_{K R} ≤ (1 - 2ν) d_R + 4 r_n^{-1.6τ}`, from the Claim for the glued coefficient; the gauge
sensitivity `l.S` is the hypothesis `hSens`. -/
theorem contr_hStep (hd : 3 ≤ d)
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
    :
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
              4 * p.S.r n ^ (-(1.6 * p.K.tau p.α)) :=
  contrTest_mean_step hd hSens (contr_claim_hyp hd hSens)

end IsotropicDrift.Construction

end
