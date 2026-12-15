/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
import IsotropicDrift.Proofs.Faces.Trial
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.FacesCore.Energy
import IsotropicDrift.Foundations.FacesCore.Obstacles
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-! # The coarse-grained energy bound from the flattened trial -/

public section

open MeasureTheory Filter Set PDE

namespace IsotropicDrift.Construction

open Foundations Foundations.FacesCore

variable {d : ℕ}

/-- **`p.faces`(ii)**, first bound (Section 8): `P·A(Q; a)P ≤ C|P|²`. -/
theorem faces_energy (hd : 3 ≤ d) :
    ∃ C : ℝ, ForFacePairs d fun _ _ _ Q _ _ _ a => ∀ (p q : PDE.Vec d) (A : Mat2 d),
      IsCoarseGrainedMatrix Q a A →
      dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) ≤
        C * (PDE.vecNormSq p + PDE.vecNormSq q) := by
  obtain ⟨T, hTrial⟩ := p_faces_trial hd
  refine ⟨(1 + (d : ℝ) ^ 2 * 2 ^ 2) * 5 * T ^ 2, ?_⟩
  unfold ForFacePairs at hTrial
  apply hTrial.mono
  intro K α S htrial n H hH y h hh IQ hIH hdet ρ hρ t₁ t₂ ht₁ ht₁₂ ht₂ hgap a ha p q A hA
  obtain ⟨I, _, F, _, hK, htrial⟩ :=
    htrial n H hH y h hh IQ hIH hdet ρ hρ t₁ t₂ ht₁ ht₁₂ ht₂ hgap a ha
  dsimp only at htrial
  obtain ⟨w, φ, D, _, hgrad, _, hsol, _, hnorm, _, _, _, _, hzero⟩ := htrial p q
  let Q := cube y h
  let K₁ := closure (fixedObstacle t₁ (faceObstacleList IQ ρ))
  let Y := colDiv D
  let g : Vec d → Vec d := fun x => Y x - q
  have hg (x : Vec d) : q + g x = Y x := by dsimp [g]; abel
  have hzeroQ : ∀ᵐ x ∂volume.restrict Q, x ∈ K₁ → w.grad x = 0 ∧ Y x = 0 := by
    apply (ae_restrict_iff' isClosed_closure.measurableSet).mp
    rw [Measure.restrict_restrict isClosed_closure.measurableSet]
    exact ae_mono (Measure.restrict_mono (inter_subset_left.trans hK) le_rfl) hzero
  have hzero' : ∀ᵐ x ∂volume.restrict Q, x ∈ K₁ → p + φ.grad x = 0 ∧ q + g x = 0 := by
    filter_upwards [hzeroQ, hgrad] with x hz hx hk
    rw [← hx, hg]
    exact hz hk
  have hnorm' : ∀ᵐ x ∂volume.restrict Q,
      vecEuclideanNorm (p + φ.grad x) + vecEuclideanNorm (q + g x) ≤
        T * Real.sqrt (vecNormSq p + vecNormSq q) := by
    filter_upwards [hnorm, hgrad] with x hb hx
    rw [← hx, hg]
    exact hb
  have hb : Bornology.IsBounded Q := by
    change Bornology.IsBounded (cube y h)
    rw [PoincareForms.cube_eq_metric_ball y hh]
    exact Metric.isBounded_ball
  have hne : Q.Nonempty := ⟨y, by
    rw [show Q = Metric.ball y (h / 2) from PoincareForms.cube_eq_metric_ball y hh]
    exact Metric.mem_ball_self (half_pos hh)⟩
  exact coarseGrained_bound_of_trial (PoincareForms.isOpen_cube y h) hb hne
    isClosed_closure.measurableSet (by linarith only [K.cEff_le]) ha
    ((isCoarseGrainedMatrix_iff_isCoarseGrained A).mp hA)
    p q φ ((isSolZero_iff_isSolenoidalZero g).mp hsol) hzero' hnorm'

end IsotropicDrift.Construction

end
