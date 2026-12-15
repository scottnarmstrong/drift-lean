/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GoodLambda.VitaliReduction
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-! # The ball of the local distribution estimate -/

public section

open PDE MeasureTheory Set
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda

variable {d : ℕ}

/-- Construction of the comparison ball and the low point in
Section 8. Here r is five times the distance to the
complement of the lower superlevel, as used in e.grad.local. -/
theorem gradient_local_ball (f : Vec d → Vec d) (l : Vec d → ℝ≥0)
    (hf : Integrable (fun x => vecNormSq (f x)) volume)
    (hl : ∀ x y, |(l x : ℝ) - l y| ≤ vecEuclideanNorm (x - y) / 8)
    {y z : Vec d} {R σ σ' : ℝ} (hR : 0 < R) (hs : σ < σ')
    (hfzero : f =ᵐ[volume.restrict (eBall y (2 * R))ᶜ] 0)
    (A lam : ℝ≥0) (hA : ENNReal.ofReal ((3 : ℝ) ^ d) < A)
    (hlam : gradientLevel d σ σ' (ballEnergy f y (2 * R)) ≤ (lam : ℝ≥0∞))
    (hz : z ∈ eBall y (σ * R)) (hhigh : (A : ℝ≥0∞) * lam < truncatedBallMaximal f l z) :
    let N := truncatedBallMaximal f l
    let r := 5 * roundInfDist z {x | N x ≤ (lam : ℝ≥0∞)}
    0 < r ∧ eBall z (16 * r) ⊆ eBall y (σ' * R) ∧
    (∃ z' : Vec d, vecEuclideanNorm (z - z') = r / 5 ∧ N z' ≤ lam) ∧
    (l z : ℝ) < r ∧ ballEnergy f z (16 * r) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * lam ∧
    ∀ x ∈ eBall z r, ∀ t : ℝ, (l x : ℝ) < t → r ≤ t →
      ballEnergy f x t ≤ ENNReal.ofReal ((3 : ℝ) ^ d) * lam := by
  dsimp only
  let N := truncatedBallMaximal f l
  let V := {x | (lam : ℝ≥0∞) < N x}
  let D := {x | N x ≤ (lam : ℝ≥0∞)}
  let L := (σ' - σ) * R / 100
  let r := 5 * roundInfDist z D
  have hDV : D = Vᶜ := by
    ext w
    change N w ≤ (lam : ℝ≥0∞) ↔ ¬ (lam : ℝ≥0∞) < N w
    exact not_lt.symm
  have hV : IsOpen V := isOpen_truncatedBallMaximal_gt f l hl lam
  have hD : IsClosed D := hDV ▸ hV.isClosed_compl
  have hnosub : ¬ eBall z L ⊆ V :=
    not_subset_truncatedBallMaximal_gt f l hf hR hfzero hs lam hlam z
  obtain ⟨w, hw, hwV⟩ := not_subset.mp hnosub
  have hwD : w ∈ D := by
    change N w ≤ (lam : ℝ≥0∞)
    exact not_lt.mp hwV
  have hDc : (Internal.toHilbert '' D).Nonempty := ⟨_, mem_image_of_mem _ hwD⟩
  have hDc' : IsClosed (Internal.toHilbert '' D) :=
    Internal.toHilbert.toHomeomorph.isClosedMap _ hD
  obtain ⟨p, hp, he⟩ := hDc'.exists_infDist_eq_dist hDc (Internal.toHilbert z)
  obtain ⟨z', hz'D, rfl⟩ := hp
  have hdist : roundInfDist z D = vecEuclideanNorm (z - z') :=
    he.trans (dist_toHilbert_eq z z')
  have hA₁ : (1 : ℝ≥0∞) ≤ A := by
    refine le_trans ?_ hA.le
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
  have hzV : z ∈ V := by
    calc
      (lam : ℝ≥0∞) = 1 * (lam : ℝ≥0∞) := (one_mul _).symm
      _ ≤ (A : ℝ≥0∞) * lam := mul_le_mul_left hA₁ _
      _ < N z := hhigh
  have hr : 0 < r := by
    have ht : 0 < roundInfDist z D :=
      (hDc'.notMem_iff_infDist_pos hDc).mp (by
        rintro ⟨v, hv, heq⟩
        have hh : N z ≤ (lam : ℝ≥0∞) := (Internal.toHilbert.injective heq) ▸ hv
        exact (not_le_of_gt (show (lam : ℝ≥0∞) < N z from hzV)) hh)
    exact mul_pos (by norm_num) ht
  have hrmax : r ≤ 5 * L := by
    have hdist' : roundInfDist z D ≤ vecEuclideanNorm (w - z) := by
      rw [vecEuclideanNorm_sub_comm w z, ← dist_toHilbert_eq]
      exact Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hwD)
    exact mul_le_mul_of_nonneg_left (hdist'.trans (show vecEuclideanNorm (w - z) < L from hw).le)
      (by norm_num)
  have hsub : eBall z (16 * r) ⊆ eBall y (σ' * R) := by
    have hz' : vecEuclideanNorm (z - y) < σ * R := hz
    have hR' : 0 ≤ (σ' - σ) * R := mul_nonneg (sub_nonneg.mpr hs.le) hR.le
    apply eBall_subset_of_norm_add_le
    dsimp only [L] at hrmax
    linarith only [hrmax, hz', hR', sub_mul σ' σ R]
  have hclose : vecEuclideanNorm (z - z') = r / 5 := by
    dsimp only [r]
    rw [hdist]
    ring
  exact ⟨hr, hsub, ⟨z', hclose, hz'D⟩,
    allowed_ball_comparisons f l hl hr hclose hA hhigh hz'D⟩

end IsotropicDrift.Foundations.GradientCore

end
