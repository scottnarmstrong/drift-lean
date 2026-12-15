/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Foundations.Deficit.SignedField
public import IsotropicDrift.Foundations.LABlocks.OpNorm
public import IsotropicDrift.Proofs.Contraction.EmptyHarmonic
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.FixedObstacle.Steps

/-! # Empty fixed obstacle and the signed harmonic input -/

public section

open PDE MeasureTheory Matrix Set
open scoped ContDiff

namespace IsotropicDrift.Proofs.Contraction

open Construction Foundations

variable {d : ℕ}

private theorem isFixedObstacleBalls_empty (p : ConstructionParams d) :
    IsFixedObstacleBalls p 0 ∅ := by
  refine ⟨∅, ?_, 1, 1.05, ∅, ?_, le_rfl, ?_, le_rfl, by norm_num, ?_⟩
  · refine ⟨⟨by simp, ?_⟩, by simp, by simp, ?_⟩
    · simp
    · simp
  · linarith only [IsotropicDrift.Construction.one_le_cAttach d]
  · simp [IsRescaledList, Set.InjOn]
  · symm
    suffices retained (d := d) 1.05 ∅ = ∅ by
      simp [retainedLabels, obstacleBalls, this]
    apply eq_empty_iff_forall_notMem.mpr
    intro Q hQ
    obtain ⟨c, hc, _⟩ := (IsotropicDrift.Construction.mem_retained_iff 1.05 ∅ 0
      (by simp) Q).mp hQ
    exact hc

/-- The empty obstacle requires only the existence of one admissible choice of
the parameter types in the fixed-obstacle interface. -/
theorem exists_isFixedObstacleBalls_empty (d : ℕ) :
    ∃ (p : ConstructionParams d) (n : ℕ), IsFixedObstacleBalls p n ∅ := by
  let K : DimensionalConstants d :=
    ⟨1 / 32, by norm_num, le_rfl, 1 / 16, by norm_num, le_rfl,
      24 * cRad d, le_rfl, 2, le_rfl, 1 / 10 ^ 10, by norm_num, le_rfl, by norm_num⟩
  let E : ExtraConstants d := ⟨1, one_pos, 1, one_pos, 1, le_rfl⟩
  let p : ConstructionParams d := ⟨K, E, 2, ⟨by norm_num, 1, le_rfl⟩, 1, 1⟩
  exact ⟨p, 0, isFixedObstacleBalls_empty p⟩

/-- The geometric obstacle set for the empty label family is empty. -/
theorem obstacleSet_empty (d : ℕ) : obstacleSet (∅ : Set (Label d)) = ∅ := by
  simp [obstacleSet, ballsSet]

private theorem matOpNormLE_transpose {A : Mat d} {κ : ℝ}
    (hκ : 0 ≤ κ) (hA : MatOpNormLE A κ) : MatOpNormLE Aᵀ κ := by
  intro v
  let u := Aᵀ *ᵥ v
  change vecEuclideanNorm u ≤ κ * vecEuclideanNorm v
  rcases (vecEuclideanNorm_nonneg u).eq_or_lt with hu | hu
  · rw [← hu]
    exact mul_nonneg hκ (vecEuclideanNorm_nonneg _)
  · have hdot : vecDot u u = vecDot (A *ᵥ u) v := by
      change u ⬝ᵥ (Aᵀ *ᵥ v) = (A *ᵥ u) ⬝ᵥ v
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    have hbound : vecEuclideanNorm u * vecEuclideanNorm u ≤
        (κ * vecEuclideanNorm v) * vecEuclideanNorm u := calc
      _ = vecDot u u := by rw [← sq, vecEuclideanNorm_sq, vecNormSq]
      _ = vecDot (A *ᵥ u) v := hdot
      _ ≤ vecEuclideanNorm (A *ᵥ u) * vecEuclideanNorm v :=
        (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)
      _ ≤ (κ * vecEuclideanNorm u) * vecEuclideanNorm v :=
        mul_le_mul_of_nonneg_right (hA u) (vecEuclideanNorm_nonneg _)
      _ = _ := by ring
    exact le_of_mul_le_mul_right hbound hu

/-- With empty obstacles the harmonic comparison is uniform in the choice of
the primal or transposed equation in the Claim. -/
theorem exists_empty_obstacle_harmonic (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Vec d) {ℓ κ : ℝ}, 0 < ℓ → 0 ≤ κ →
      ∀ (t : Bool) (c : Vec d → Mat d), Measurable c →
      (∀ᵐ x ∂volume.restrict (cube w ℓ), MatOpNormLE (c x - 1) κ) →
      ∀ (v : H1Function (cube w ℓ)),
        (∀ ψ : H10Function (cube w ℓ),
          ∫ x in cube w ℓ, vecDot ((deficitCoefficient t c x)ᵀ *ᵥ v.grad x) (ψ.grad x) = 0) →
        let s := ℓ / 16
        let N := Real.sqrt (integralAverage (euclideanBall w (4 * s))
          (fun x => vecEuclideanNorm (v.grad x) ^ 2))
        ∃ g : Vec d → ℝ,
          ContDiffOn ℝ (⊤ : ℕ∞) g (euclideanBall w (1.55 * s)) ∧
          (∀ x ∈ euclideanBall w (1.55 * s), euclideanCoordLaplacian g x = 0) ∧
          (∀ x ∈ euclideanBall w (1.51 * s), vecEuclideanNorm (classicalGradient g x) ≤ C * N) ∧
          (∀ x ∈ euclideanBall w s, ∀ v₀ : Vec d,
            vecEuclideanNorm (fderiv ℝ (classicalGradient g) x v₀) ≤
              C * s⁻¹ * N * vecEuclideanNorm v₀) ∧
          Real.sqrt (integralAverage (euclideanBall w (1.45 * s))
            (fun x => vecEuclideanNorm (v.grad x - classicalGradient g x) ^ 2)) ≤ C * κ * N := by
  obtain ⟨C, hC, hcmp⟩ := exists_empty_harmonic_comparison hd
  refine ⟨C, hC, ?_⟩
  intro w ℓ κ hℓ hκ t c hmc hc v hv
  have hb : ∀ i j, AEMeasurable
      (fun x => (deficitCoefficient t c x)ᵀ i j) (volumeOn (cube w ℓ)) := by
    intro i j
    cases t
    · exact (hmc.eval_matrix (i := j) (j := i)).aemeasurable
    · exact (hmc.eval_matrix (i := i) (j := j)).aemeasurable
  have hp : ∀ᵐ x ∂volumeOn (cube w ℓ),
      IsMatrixPerturbationLE κ (deficitCoefficient t c x)ᵀ 1 := by
    filter_upwards [hc] with x hx
    cases t
    · have ht := matOpNormLE_transpose hκ hx
      rw [transpose_sub, transpose_one] at ht
      exact ht
    · exact hx
  generalize hs : ℓ / 16 = s
  have hEq : ℓ = 16 * s := by linarith only [hs]
  subst ℓ
  exact hcmp w (by linarith only [hℓ]) hκ _ hb hp v hv

end IsotropicDrift.Proofs.Contraction

end
