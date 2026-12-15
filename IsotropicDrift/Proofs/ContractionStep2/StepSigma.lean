/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.HarnackFaces
import IsotropicDrift.Proofs.ContractionStep.Scalar
import IsotropicDrift.Proofs.ContractionStep2.InitialScalar
import IsotropicDrift.Foundations.Params.BaseRows
import IsotropicDrift.Foundations.Params.Joint
import IsotropicDrift.Proofs.ContractionStep2.Absorb
import IsotropicDrift.Proofs.ContractionStep2.Coefficient
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.ContractionStep2.FacesEnergy
import IsotropicDrift.Proofs.ContractionStep2.GluingEstimate
import IsotropicDrift.Proofs.ContractionStep2.MeanBounds
import IsotropicDrift.Proofs.ContractionStep2.MeanUpper
import IsotropicDrift.Proofs.ContractionStep2.RTiles
import IsotropicDrift.Proofs.ContractionStep2.Realization
import IsotropicDrift.Proofs.ContractionStep2.TileGlue
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic

/-! # `p.contraction.step`(a): the logarithmic increment of the reference scalar (Section 10)

Conditional on the faces estimates, the gauge-sensitivity lemma and the marked-closure
properties. -/

public section

open PDE Filter Set MeasureTheory Matrix
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations.ContractionClaim

variable {d : ℕ}

/-- Each stage increment of the reference scalar is at most `2 ε_n` in the logarithm. -/
theorem stage_log_ratio_of_inputs (hd : 3 ≤ d)
    (hFacesE : ∃ C : ℝ, ForFacePairs d fun _ _ _ Q _ _ _ a => ∀ (p q : PDE.Vec d) (A : Mat2 d),
      IsCoarseGrainedMatrix Q a A →
      dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) ≤
        C * (PDE.vecNormSq p + PDE.vecNormSq q))
    (hFacesG : ∃ C : ℝ, ForFacePairs d fun _ _ S Q IQ _ K₂ a => LabelCountFive S IQ →
        ∀ (p q : PDE.Vec d) (A : Mat2 d), IsCoarseGrainedMatrix Q a A →
        ∀ (φ : PDE.H10Function Q) (g : PDE.Vec d → PDE.Vec d), IsSolZero Q g →
        cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) =
          1 / 2 * dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) →
        ∀ u v : PDE.H1Function Q,
        (∀ᵐ x ∂volume.restrict Q, p + φ.grad x = u.grad x + v.grad x) →
        (∀ᵐ x ∂volume.restrict Q, q + g x =
          PDE.matVecMul (a x) (u.grad x) - PDE.matVecMul (a x).transpose (v.grad x)) →
        VecMemLp (4 * d : ℕ) (Q \ K₂) u.grad ∧
        VecMemLp (4 * d : ℕ) (Q \ K₂) v.grad ∧
        avgLpNorm (4 * d : ℕ) Q ((Q \ K₂).indicator fun x =>
            Real.sqrt (PDE.vecNormSq (u.grad x) + PDE.vecNormSq (v.grad x))) ≤
          ENNReal.ofReal (C * Real.sqrt (PDE.vecNormSq p + PDE.vecNormSq q)))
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
    (hMark : ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ seed : Set (PDE.Vec d), IsClosed seed →
      let F := markedClosure H n seed
      let M := markedLabels H n seed
      IsClosed F ∧ seed ⊆ F ∧
      (∀ x ∈ F, eucInfDist x seed ≤ ENNReal.ofReal (36 * ∑ k ∈ Finset.Icc 9 n, markedMaxRadius H k)) ∧
      (∀ β ∈ H \ M, ENNReal.ofReal (23 * (cRad d * β.radius)) < eucInfDist β.center F) ∧
      (∀ β ∈ M, closedEBall β.center (12 * (cRad d * β.radius)) ⊆ F) ∧
      ∀ (x : PDE.Vec d) (R : ℝ), 0 < R → ∀ I : Finset (Label d), (I : Set (Label d)) ⊆ H →
        let W := cube x R
        (∀ β ∈ I, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W) →
        (∀ β ∈ (I : Set (Label d)) ∩ M,
          closedEBall β.center (9 * (cRad d * β.radius)) ⊆ (F ∩ closure W) ∩ W) ∧
        (∀ β ∈ (I : Set (Label d)) \ M,
          closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W \ (F ∩ closure W))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      0 < run.sigma n ∧ 0 < run.sigma (n + 1) ∧
        |Real.log (run.sigma (n + 1) / run.sigma n)| ≤ 2 * p.S.eps n := by
  obtain ⟨Bf, hBf, hE⟩ := stage_cube_energy_bound hd hFacesE
  have hglue := gluing_comparison_of_inputs hd hFacesE hFacesG hSens hMark
  have hS := ForHierarchyScales.of_eventually_mBase (d := d)
    (fun K α S => ∀ n, Bf * Real.exp (-(S.m n : ℝ) ^ 2) ≤ S.eps n / 10 ∧
      S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps n / 10)
    (fun K α hα => eventually_stage_errors hd K hα Bf hBf)
  refine ForConstructionsK.of_env hglue _ (hE.and hS) ?_
  intro κ p kit Ω _ P _ a bs hα hαd hη hη' hL1 hL2 hEnv hSt hEll hSc hSy hk hΦ hg run n hRun hInd href
  obtain ⟨hbound, herr⟩ := hΦ
  have hσ : 0 < run.sigma n := by
    have hh := (abs_le.mp hInd.h3_sigma).1
    linarith only [hh, p.K.cEff_le]
  have hReal := ae_realize_mem_of_pos (by omega : 0 < d) hη.le hEnv hEll hSc
  have hL : p.Lam ≤ 1 + p.K.c0 := hL2.trans (add_le_add_right hη'.le _)
  have hdata := hReal.mono fun ω hw => isCGData_cubeCoeff_of_induction
    hRun hInd hL1 hw 0 (p.S.r (n + 1))
  have hR : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hT : 0 < p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
  obtain ⟨q, zt, hq, hzt⟩ := exists_rTiles p n
  obtain ⟨hsub, hdisj, hfull⟩ := child_grid_tiles (0 : Vec d) hR q
  simp only [hzt, hq] at hsub hdisj hfull
  let V : (Fin d → Fin (2 * q + 1)) → Set (Vec d) := fun i => cube (latticePoint (zt i)) (p.S.r n)
  have hVo : ∀ i, IsOpen (V i) := fun i => Foundations.PoincareForms.isOpen_cube _ _
  have hWb : Bornology.IsBounded (cube (0 : Vec d) (p.S.r (n + 1))) :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube _ _).isBoundedDomain.isBounded
  let wt : (Fin d → Fin (2 * q + 1)) → ℝ := fun i =>
    volume.real (V i) / volume.real (cube (0 : Vec d) (p.S.r (n + 1)))
  have hw0 : ∀ i, 0 ≤ wt i := fun i => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hw1 : ∑ i, wt i ≤ 1 := tile_weights_le_one hVo hsub hdisj hWb
  have hδ := (herr n).2
  have hεn : 0 ≤ p.S.eps n := by unfold ScaleParameters.eps ScaleParameters.r; positivity
  have hmean : ∀ Y : Mat2 d, IsMeanCoarseGrained P (cube 0 (p.S.r (n + 1)))
      (fun ω => cubeCoeff p.K (holes p (run.state n (realize a bs ω)).labels)
        (run.state n (realize a bs ω)) (realize a bs ω) (run.sigma n)
        (cube 0 (p.S.r (n + 1)))) Y →
      LoewnerLE Y ((1 + (p.S.eps n + Bf * Real.exp (-(p.S.m n : ℝ) ^ 2) +
        p.S.r n ^ (-(1.6 * p.K.tau p.α)))) • bSigma (run.sigma n)) := by
    intro Y hY
    obtain ⟨A, hA, hInt, rfl⟩ := hY
    have h := mean_upper_of_tiles hEnv hInd hReal (fun i => zt i) wt hw0 hw1
      (Bf := Bf) (δ := p.S.r n ^ (-(1.6 * p.K.tau p.α))) hBf
      (fun ω hω i => isCGData_cubeCoeff_of_induction hRun hInd hL1 hω (latticePoint (zt i)) (p.S.r n))
      (fun ω hω i A hA => hbound p.E p.η p.Lam hL1 hL P (realize a bs) kit run n hRun hInd ω hω
        (latticePoint (zt i)) (p.S.r n) hR A hA)
      hA hInt ?_
    · have he : (1 : ℝ) + (p.S.eps n + Bf * Real.exp (-(p.S.m n : ℝ) ^ 2) +
          p.S.r n ^ (-(1.6 * p.K.tau p.α))) =
        1 + p.S.eps n + Bf * Real.exp (-(p.S.m n : ℝ) ^ 2) + p.S.r n ^ (-(1.6 * p.K.tau p.α)) := by
        ring
      rw [he]
      exact h
    · intro ω hω A' As hA' hAs v
      obtain ⟨c, A'', B', hmatch, _, hcc, hA'', hB', hcmp⟩ := hg run n hRun hInd ω hω 0
        (p.S.r (n + 1)) (p.S.r n) hT le_rfl (fun i => latticePoint (zt i)) hsub hdisj hfull
      exact parent_le_weighted_tiles hVo hsub hdisj hfull hmatch hcc hA' hA'' hB' hAs hcmp v
  obtain ⟨hσ', hr1, hr2⟩ := step_reference_ratios_of_mean_upper (by omega) href hσ hdata hmean
  refine ⟨hσ, hσ', ?_⟩
  have hlog := abs_log_div_le_of_ratios hσ hσ' hr1 hr2
  have he := (herr n).1
  linarith only [hlog, he, hδ, hεn]

private theorem IsRunUpTo.mono' {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {N M : ℕ}
    (h : IsRunUpTo p kit P X run N) (hM : M ≤ N) : IsRunUpTo p kit P X run M where
  state_zero := h.state_zero
  sigma_zero := h.sigma_zero
  sigma_succ := fun i hi => h.sigma_succ i (hi.trans_le hM)
  step := fun i hi => h.step i (hi.trans_le hM)
  off := fun i hi => h.off i (hi.trans_le hM)
  state_representative := fun i hi => h.state_representative i (hi.trans hM)
  upd_representative := fun i hi => h.upd_representative i (hi.trans_le hM)

/-- Proposition `p.contraction.step`(a) (Section 4), conditional on the faces
estimates, the gauge-sensitivity lemma and the marked-closure properties. -/
theorem contraction_step_sigma_of_inputs (hd : 3 ≤ d)
    (hFacesE : ∃ C : ℝ, ForFacePairs d fun _ _ _ Q _ _ _ a => ∀ (p q : PDE.Vec d) (A : Mat2 d),
      IsCoarseGrainedMatrix Q a A →
      dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) ≤
        C * (PDE.vecNormSq p + PDE.vecNormSq q))
    (hFacesG : ∃ C : ℝ, ForFacePairs d fun _ _ S Q IQ _ K₂ a => LabelCountFive S IQ →
        ∀ (p q : PDE.Vec d) (A : Mat2 d), IsCoarseGrainedMatrix Q a A →
        ∀ (φ : PDE.H10Function Q) (g : PDE.Vec d → PDE.Vec d), IsSolZero Q g →
        cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) =
          1 / 2 * dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) →
        ∀ u v : PDE.H1Function Q,
        (∀ᵐ x ∂volume.restrict Q, p + φ.grad x = u.grad x + v.grad x) →
        (∀ᵐ x ∂volume.restrict Q, q + g x =
          PDE.matVecMul (a x) (u.grad x) - PDE.matVecMul (a x).transpose (v.grad x)) →
        VecMemLp (4 * d : ℕ) (Q \ K₂) u.grad ∧
        VecMemLp (4 * d : ℕ) (Q \ K₂) v.grad ∧
        avgLpNorm (4 * d : ℕ) Q ((Q \ K₂).indicator fun x =>
            Real.sqrt (PDE.vecNormSq (u.grad x) + PDE.vecNormSq (v.grad x))) ≤
          ENNReal.ofReal (C * Real.sqrt (PDE.vecNormSq p + PDE.vecNormSq q)))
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
    (hMark : ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ seed : Set (PDE.Vec d), IsClosed seed →
      let F := markedClosure H n seed
      let M := markedLabels H n seed
      IsClosed F ∧ seed ⊆ F ∧
      (∀ x ∈ F, eucInfDist x seed ≤ ENNReal.ofReal (36 * ∑ k ∈ Finset.Icc 9 n, markedMaxRadius H k)) ∧
      (∀ β ∈ H \ M, ENNReal.ofReal (23 * (cRad d * β.radius)) < eucInfDist β.center F) ∧
      (∀ β ∈ M, closedEBall β.center (12 * (cRad d * β.radius)) ⊆ F) ∧
      ∀ (x : PDE.Vec d) (R : ℝ), 0 < R → ∀ I : Finset (Label d), (I : Set (Label d)) ⊆ H →
        let W := cube x R
        (∀ β ∈ I, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W) →
        (∀ β ∈ (I : Set (Label d)) ∩ M,
          closedEBall β.center (9 * (cRad d * β.radius)) ⊆ (F ∩ closure W) ∩ W) ∧
        (∀ β ∈ (I : Set (Label d)) \ M,
          closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W \ (F ∩ closure W))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n →
      InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      |Real.log (run.sigma (n + 1) / run.sigma n)| ≤ 4 * p.S.eps n ∧
        ((∀ i ≤ n, InductionHypothesis p kit P X run i) →
          |run.sigma (n + 1) - 1| ≤ 2 * p.K.cEff) := by
  have hlog := stage_log_ratio_of_inputs hd hFacesE hFacesG hSens hMark
  have hS := ForHierarchyScales.of_eventually_mBase (d := d)
    (fun K α S => ∀ n, S.eps (n + 1) ≤ S.eps n / 4 ∧ S.eps 0 ≤ K.cEff / 8)
    (fun K α hα => by
      obtain ⟨M₁, H₁⟩ := ScaleParameters.eventually_eps_quarter K hα
      obtain ⟨M₂, H₂⟩ := ScaleParameters.eventually_contraction_scale K hα
      exact ⟨max M₁ M₂, fun S hS n =>
        ⟨(H₁ S ((le_max_left _ _).trans hS) n).2.2, (H₂ S ((le_max_right _ _).trans hS) n).2⟩⟩)
  refine ForConstructionsK.of_env hlog _ hS ?_
  intro κ p kit Ω _ P _ a bs hα hαd hη hη' hL1 hL2 hEnv hSt hEll hSc hSy hk hΦ hl run n hRun hInd
    href
  have hεn (j : ℕ) : 0 ≤ p.S.eps j := by unfold ScaleParameters.eps ScaleParameters.r; positivity
  have hL : p.Lam ≤ 1 + p.K.c0 := hL2.trans (add_le_add_right hη'.le _)
  obtain ⟨_, hσ1, hlg⟩ := hl run n hRun hInd href
  refine ⟨hlg.trans (by linarith only [hεn n]), fun hIH => ?_⟩
  have hlogs : ∀ j ≤ n, 0 < run.sigma j ∧ 0 < run.sigma (j + 1) ∧
      |Real.log (run.sigma (j + 1) / run.sigma j)| ≤ 2 * p.S.eps j := by
    intro j hj
    refine hl run j (hRun.mono' hj) (hIH j hj) ?_
    rcases hj.eq_or_lt with rfl | hlt
    · exact href
    · exact hRun.sigma_succ j hlt
  have hzero := initial_reference_scalar_bounds P p.K (by omega : 0 < d) hL1 hL hEnv.1 hEll
    (p.S.m 0) hRun.sigma_zero
  have hdev := scalar_deviation_of_log_steps (σ := run.sigma) (ε := p.S.eps) (c₀ := p.K.c0)
    (cEff := p.K.cEff) n
    (fun j hj => by
      rcases Nat.lt_or_ge j (n + 1) with h | h
      · exact (hlogs j (by omega)).1
      · have : j = n + 1 := by omega
        subst this
        exact (hlogs n le_rfl).2.1)
    hzero (fun j hj => (hlogs j hj).2.2)
    (fun j _ => ⟨(hΦ j).1, hεn (j + 1)⟩) (hΦ 0).2 p.K.c0_le_cEff p.K.cEff_pos p.K.cEff_le
  linarith only [hdev, p.K.cEff_pos]

end IsotropicDrift.Construction
