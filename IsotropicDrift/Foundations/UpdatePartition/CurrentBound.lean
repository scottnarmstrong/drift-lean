/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Foundations.UpdatePartition.LatticeCurrent
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.Support
import IsotropicDrift.Foundations.UpdatePartition.TrialNorm
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights
import IsotropicDrift.Foundations.UpdatePartition.WeightedBounds
import IsotropicDrift.Foundations.UpdatePartition.Weights
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The local normalized bound for the full update current

Only the trial current and the values of the partition weights enter
the first estimate of Section 11. This version uses neither
the partition gradients nor the weak divergence.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The current estimate of Section 11 with the trial regularity
of the paper and continuous representatives of the trials. -/
theorem jNu_scaled_avgLpNorm_le (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ → ℝ, (∀ a > 0, 0 ≤ C a) ∧
      ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
        (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (ν : Fin (nSub d)),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν.val + 1)
      let M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      (∀ z : Fin d → ℤ,
        let B := eBall (latticePoint z) (6 * S)
        ContinuousOn (dat.phi ν z) B ∧
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) ∧
        IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z)) →
      (∀ x, VecMemLp (2 * d : ℕ) (eBall x S) (jNu p kit dat n σ Pm st ω ν)) →
      ∀ x, ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall x S) (jNu p kit dat n σ Pm st ω ν) ≤
        ENNReal.ofReal (C E.cCap * (1 + (n : ℝ)) * M) := by
  obtain ⟨A, hA, hweight⟩ := etaPart_value_gradient_bounds hd
  obtain ⟨D, hD, htrialNorm⟩ := trial_jQ_scaled_avgLpNorm_le hd κ
  let e : ℝ≥0∞ := (2 * d : ℕ)
  let W := (11 : ℝ) ^ d * A * (2 : ℝ) ^ (d * (1 / e).toReal)
  have hW : 0 ≤ W := mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)
  let C (c : ℝ) := W * D c
  refine ⟨C, fun c hc => mul_nonneg hW (hD c hc), ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and htrialNorm
    (ForHierarchyScales.and hweight (ForHierarchyScales.and (update_partition_scale_margins hd)
      (etaPart_tsupport_subset hd))))
  intro K α T ⟨htrialNorm, hweight, hscale, hsupp⟩ E η Λ kit dat n σ Pm st ω ν
  dsimp only
  intro hKit hstand hH hDlam htrial hJ x
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  let S := substepScale p n (ν.val + 1)
  let M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))
  let J := jNu p kit dat n σ Pm st ω ν
  let Q := jQ p kit dat n σ Pm st ω ν
  let ηz := etaPart st S
  let b := D E.cCap * (1 + (n : ℝ)) * M
  obtain ⟨hs, hr, hR, _⟩ := hscale E η Λ n st hH ν
  have hS : 0 < S := zero_lt_one.trans_le hs
  have hQ (z : Fin d → ℤ) := (htrialNorm E η Λ kit dat n σ Pm st ω ν z hKit hstand
    hH hDlam (htrial z).1 (htrial z).2.1 (htrial z).2.2).2
  have hv : ∀ᵐ y ∂volume, ∀ z, |ηz z y| ≤ A / S ^ d ∧
      (y ∉ eBall (latticePoint z) (1.02 * S) → ηz z y = 0) := by
    refine Eventually.of_forall fun y z => ⟨?_, ?_⟩
    · rw [abs_of_nonneg (etaPart_nonneg st S z y)]
      exact (le_add_of_nonneg_right (mul_nonneg hS.le (vecEuclideanNorm_nonneg _))).trans
        ((hweight n st S hH hr hR y).1 z)
    · exact fun hy => image_eq_zero_of_notMem_tsupport
        (fun hz => hy (hsupp n st S hH hr hR z hz))
  have hJm := continuous_vecEuclideanNorm.comp_aestronglyMeasurable
    (AEMeasurable.of_eval (fun j => (hJ x j).aemeasurable)).aestronglyMeasurable
  have hdom : ∀ᵐ y ∂volume.restrict (eBall x S), |vecEuclideanNorm (J y)| ≤
      ∑ᶠ z, |ηz z y| * vecEuclideanNorm (Q z y) := by
    refine Eventually.of_forall fun y => ?_
    rw [abs_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact (vecEuclideanNorm_finsum_le (fun z => ηz z y • Q z y)).trans_eq (by
      congr 1
      funext z
      exact vecEuclideanNorm_smul _ _)
  have hb : W * b = C E.cCap * (1 + (n : ℝ)) * M := by unfold b C; ring
  exact (normalized_weighted_update_sum_le hd hs x hA.le ηz Q _ hv hQ hJm hdom).trans_eq
    (congrArg ENNReal.ofReal hb)

end IsotropicDrift.Construction

end
