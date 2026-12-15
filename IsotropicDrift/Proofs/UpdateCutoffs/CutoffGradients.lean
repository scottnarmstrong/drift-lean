/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import PDEFoundation.Sobolev.Ch4.LipschitzWeak
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.PartitionLipschitz
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Foundations.UpdatePartition.WeakWeights

/-!
# Weak gradients of the cutoffs of `d.update`

The clauses "weak gradients of the cutoffs" of `IsUpdateData` (Section 11): for an
admissible hierarchy, `λ_i` (`lamAnn`, `i` a root of the old obstacle) and `η_z` (`etaPart`,
`S = s_{ν+1}`) are Lipschitz, so their coordinate Fréchet derivatives are bounded measurable
weak gradients on `ℝ^d`.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE PDE.Ch4Infra

variable {d : ℕ}

private theorem fderivGrad_norm_le {L : ℝ} {f : Vec d → ℝ} (hL : 0 ≤ L) (hf : EucLip L f)
    (x : Vec d) : vecEuclideanNorm (fun i => fderiv ℝ f x (basisVec i)) ≤ L := by
  by_cases hx : DifferentiableAt ℝ f x
  · exact hf.vecEuclideanNorm_classicalGradient_le hL hx
  · rw [fderiv_zero_of_not_differentiableAt hx]
    change vecEuclideanNorm (0 : Vec d) ≤ L
    rw [vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hL

/-- A Lipschitz function has a bounded measurable weak gradient on `ℝ^d`: its coordinate Fréchet
derivative. -/
theorem eucLip_vecMemLp_and_weakGradient {L : ℝ} {f : Vec d → ℝ} (hL : 0 ≤ L)
    (hf : EucLip L f) :
    VecMemLp ⊤ univ (fun x i => fderiv ℝ f x (basisVec i)) ∧
      HasWeakGradientOn univ f (fun x i => fderiv ℝ f x (basisVec i)) := by
  refine ⟨fun i => ?_, fun i => EucLip.hasWeakPartialDerivOn_univ hf hL i⟩
  refine memLp_top_of_bound (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable L
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_apply_le_vecEuclideanNorm _ i).trans (fderivGrad_norm_le hL hf x)

/-- **Weak gradients of the cutoffs** (Section 11, Section 7): for every admissible hierarchy
there are bounded measurable `dlam`, `deta` that are weak gradients of `λ_i`, `i` a root of the
old obstacle, and of `η_z` at every substep scale `s_{ν+1}`. -/
theorem exists_update_cutoff_gradients (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n : ℕ)
      (st : State d),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      IsAdmissibleHierarchy T n st.labels →
      ∃ (dlam : Label d → Vec d → Vec d) (deta : ℕ → (Fin d → ℤ) → Vec d → Vec d),
        (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dlam i) ∧
          HasWeakGradientOn univ (lamAnn p st i) (dlam i)) ∧
        ∀ ν : ℕ, ∀ z : Fin d → ℤ, VecMemLp ⊤ univ (deta ν z) ∧
          HasWeakGradientOn univ (etaPart st (substepScale p n (ν + 1)) z) (deta ν z) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (update_partition_scale_margins hd)
    (ForHierarchyScales.and (annularRamp_tsupport_subset hd) (etaPart_eucLip hd)))
  intro K α T ⟨hmarg, hramp, hLip⟩ E η Λ n st
  dsimp only
  intro hH
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  refine ⟨fun i x j => fderiv ℝ (lamAnn p st i) x (basisVec j),
    fun ν z x j => fderiv ℝ (etaPart st (substepScale p n (ν + 1)) z) x (basisVec j), ?_, ?_⟩
  · intro i hi
    obtain ⟨hr0, _⟩ := (hmarg E η Λ n st hH 0).2.2.2 i hi
    have hL := (lamAnn_eucLip_of_ramp_support p st hi hr0 (hramp n st hH p i hi)).1
    exact eucLip_vecMemLp_and_weakGradient (by positivity) hL
  · intro ν z
    obtain ⟨h1, h2, h3, _⟩ := hmarg E η Λ n st hH ν
    obtain ⟨L, hL0, hL⟩ := hLip n st _ hH h1 h2 h3
    exact eucLip_vecMemLp_and_weakGradient hL0 (hL z)

end IsotropicDrift.Construction

end
