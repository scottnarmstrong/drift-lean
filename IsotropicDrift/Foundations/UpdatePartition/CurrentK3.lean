/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Foundations.UpdatePartition.CurrentEstimate
import IsotropicDrift.Foundations.UpdatePartition.TrialCoefficientSupport
import IsotropicDrift.Proofs.Holes.EnlargementConsequences
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# K3 for a substep of the update

The three estimates of Section 11 use the H3 bounds from
Section 3 and the removed-set containment of
Section 7. The cap test is part of the definitions of the
capped trials. The norm on the scale ball is volume-normalized, and the
gradient bound is almost everywhere for the weak representatives.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The K3 estimate at Section 11. At each substep,
the trial and weak-gradient data are from Section 11, with continuous trial values. -/
theorem update_current_skew_gradient_bounds (hd : 3 ≤ d) (κ : KitConstants d)
    :
    ∃ C : ℝ → ℝ, (∀ a > 0, 0 ≤ C a) ∧
      ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ)
        (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
        (ν : Fin (nSub d)),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν.val + 1)
      let M := T.bigL n ^ (1 / ((nSub d) : ℝ)) * T.eps n * T.bigL n ^ (-(5 / 4 : ℝ))
      let J := jNu p kit dat n σ Pm st ω ν
      let b := C E.cCap * (1 + (n : ℝ)) * M
      kit.mollifier = κ.mollifier →
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      1 ≤ Λ → Λ ≤ 1 + K.c0 → InRealizationSpace Λ ω →
      |σ - 1| ≤ 2 * K.cEff →
      (∀ x, 0 < st.fields.rho x) →
      (∀ᵐ x ∂volume, x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) * vecEuclideanNorm ξ) →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      (∀ z : Fin d → ℤ, VecMemLp ⊤ univ (dat.deta ν z) ∧
        HasWeakGradientOn univ (etaPart st S z) (dat.deta ν z)) →
      (∀ z : Fin d → ℤ,
        let B := eBall (latticePoint z) (6 * S)
        ContinuousOn (dat.phi ν z) B ∧
        VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * S)) (trialQ p dat n σ Pm st ω ν z) ∧
        IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z)) →
      IsWeakDivergence J (dat.divJ ν) →
      (∀ x, ENNReal.ofReal S * vecAvgLpNorm (2 * d : ℕ) (eBall x S) J ≤ ENNReal.ofReal b) ∧
      (∀ x, matOpNorm (jjNu p kit dat n σ Pm st ω ν x) ≤ b) ∧
      (∀ᵐ x ∂volume, S * vecEuclideanNorm (gNu p kit dat n σ Pm st ω ν x) ≤ b) := by
  have hRemoved := removed_subset_holes hd
  obtain ⟨C, hC, hBounds⟩ := update_current_skew_gradient_bounds_of_coeff_bound hd κ
  refine ⟨C, hC, ?_⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and hBounds
    (ForHierarchyScales.and (trialCoeff_opNorm_le_on_partition_gradients hd) hRemoved))
  intro K α T ⟨hBounds, hCoeff, hRemoved⟩ E η Λ kit dat n σ Pm st ω ν
  dsimp only
  intro hMoll hLift hStanding hH hΛ₁ hΛ hω hσ hρ hh hdlam hdeta hTrial hWeak
  obtain ⟨hUJ, hJD⟩ := hRemoved n st.labels hH
  have hCoeffOn := hCoeff E η Λ dat n σ Pm st ω ν hH (hUJ.trans hJD) hΛ₁ hΛ hω hσ hρ hh hdeta
  obtain ⟨hJ, hjj, hg⟩ := hBounds E η Λ kit dat n σ Pm st ω ν hMoll hLift hStanding hH
    hdlam hdeta hTrial hWeak
  exact ⟨hJ, hjj, hg hCoeffOn⟩

end IsotropicDrift.Construction

end
