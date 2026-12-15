/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.HarnackFaces
import IsotropicDrift.Proofs.ContractionStep.Tiles
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.ContractionStep2.ExcessRatio
import IsotropicDrift.Proofs.ContractionStep2.GluingEstimate
import IsotropicDrift.Proofs.ContractionStep2.RatioBound
import IsotropicDrift.Proofs.ContractionStep2.StripScales

/-! # `p.contraction.step`(b): the excess at the next stage (Section 10, Step 5)

Conditional on the faces estimates, the gauge-sensitivity lemma and the marked closure. -/

public section

open PDE Filter Set MeasureTheory Matrix Metric
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem IsRunUpTo.of_succ {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (h : IsRunUpTo p kit P X run (n + 1)) : IsRunUpTo p kit P X run n where
  state_zero := h.state_zero
  sigma_zero := h.sigma_zero
  sigma_succ := fun i hi => h.sigma_succ i (hi.trans (Nat.lt_succ_self n))
  step := fun i hi => h.step i (hi.trans (Nat.lt_succ_self n))
  off := fun i hi => h.off i (hi.trans (Nat.lt_succ_self n))
  state_representative := fun i hi => h.state_representative i (hi.trans (Nat.le_succ n))
  upd_representative := fun i hi => h.upd_representative i (hi.trans (Nat.lt_succ_self n))

private theorem zero_mem_contrTiles (p : ConstructionParams d) (n : ℕ) :
    (0 : Fin d → ℤ) ∈ contrTiles p n := by
  unfold contrTiles
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  exact ⟨by simp only [Pi.zero_apply, neg_nonpos]; exact_mod_cast Nat.zero_le _,
    by simp only [Pi.zero_apply]; exact_mod_cast Nat.zero_le _⟩

private theorem r_le_contrSide (p : ConstructionParams d) (n : ℕ) :
    p.S.r n ≤ contrSide p n := by
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  exact le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))

/-- Proposition `p.contraction.step`(b) (Section 4), conditional on the
faces estimates, the gauge-sensitivity lemma and the marked-closure properties. -/
theorem contraction_step_excess_of_inputs (hd : 3 ≤ d)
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
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      InductionHypothesis p kit P X run n →
      ∀ ω, InRealizationSpace p.Lam ω → ∀ z, good p kit run (n + 1) z ω →
      ∀ y : Fin d → ℤ,
        cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)) →
        ExcessAtMost (cube (latticePoint y) (p.S.r (n + 1)))
          (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
            (cube (latticePoint y) (p.S.r (n + 1))))
          (run.sigma (n + 1)) (p.S.eps (n + 1) / 8) := by
  obtain ⟨B, hB1, hratio⟩ := stage_reference_ratio_bound hd hFacesE
  have hglue := gluing_comparison_of_inputs hd hFacesE hFacesG hSens hMark
  have h := (hglue.and hratio).and_scales
    (fun K α S => ∀ n, B * S.r n ^ (-(1.6 * K.tau α)) ≤ S.eps (n + 1) / 10)
    (fun K α hα => eventually_scaled_gluing_error K hα B (by linarith only [hB1]))
  refine h.mono ?_
  intro p kit Ω _ P X ⟨hΘ, hg, hr⟩ run n hRun hInd ω hω z hgood y hy
  have hRun' := hRun.of_succ
  obtain ⟨hσ, hσ', hr1, hr2⟩ := hr run n hRun' hInd (hRun.sigma_succ n (Nat.lt_succ_self n))
  have hT : 0 < p.S.r (n + 1) := by unfold ScaleParameters.r; positivity
  have hpart := contrTiles_partition p n (latticePoint y)
  have : Nonempty (contrTiles p n) := ⟨⟨0, zero_mem_contrTiles p n⟩⟩
  obtain ⟨c, A, B', hmatch, hAdata, hdata, hA, hB, hcmp⟩ := hg run n hRun' hInd ω hω
    (latticePoint y) (p.S.r (n + 1)) (contrSide p n) hT (r_le_contrSide p n)
    (fun j : contrTiles p n => latticePoint y + contrSide p n • latticePoint j.val)
    (fun j => hpart.1 j.val j.property)
    (fun i j hij => hpart.2.1 i.property j.property (fun h => hij (Subtype.ext h)))
    (by simpa only [Finset.set_biUnion_coe] using
      (by simpa only [iUnion_subtype] using hpart.2.2))
  exact excess_of_good_succ_of_tiled_comparison_of_ratio hgood hy hσ hσ' ⟨hr1, hr2⟩
    (Real.rpow_nonneg (by unfold ScaleParameters.r; positivity) _) (hΘ n) c B' hdata hB
    (fun j hj => hmatch ⟨j, hj⟩) _ hAdata hA hcmp

end IsotropicDrift.Construction
