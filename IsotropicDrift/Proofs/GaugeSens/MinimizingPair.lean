/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrained.BlockAlgebra
import IsotropicDrift.Foundations.CoarseGrainedMore.CubePotentials
import IsotropicDrift.Foundations.GaugeSens.CrossTesting
import IsotropicDrift.Foundations.GaugeSens.BlockIdentities

/-!
# Coarse-grained minimizers and the mixed cross identity

Read the two potentials of each minimizer and compute the cross test
when each minimizer can be used without a fill.
-/

public section

open PDE Matrix MeasureTheory Set

namespace IsotropicDrift.Construction

open Foundations Foundations.GaugeSens

variable {d : ℕ} {x₀ : Vec d} {R : ℝ} {a : Vec d → Mat d} {A : Mat2 d}

private theorem exists_minimizingPair (hR : 0 < R)
    (ha : IsCGData (cube x₀ R) a) (hA : IsCoarseGrainedMatrix (cube x₀ R) a A)
    (p q : Vec d) :
    let Q := cube x₀ R
    ∃ (φ : H10Function Q) (g : Vec d → Vec d) (u v : H1Function Q),
      IsSolZero Q g ∧
      cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) =
        (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) ∧
      IsCGPotentials Q a p q u v ∧
      (∀ᵐ x ∂volume.restrict Q, p + φ.grad x = u.grad x + v.grad x ∧
        q + g x = matVecMul (a x) (u.grad x) - matVecMul (a x).transpose (v.grad x)) := by
  intro Q
  obtain ⟨_, _, _, _, he⟩ := isCGData_iff_exists_ellipticOn.mp ha
  obtain ⟨φ, g, hg, hv, u, v, hu, hv', _, _, _⟩ :=
    coarseGrained_minimizer_potentials_cube x₀ hR he
      ((isCoarseGrainedMatrix_iff_isCoarseGrained A).mp hA) p q
  have hg' := (isSolZero_iff_isSolenoidalZero g).mpr hg
  have hh : cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) =
      (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) :=
    (cgEnergy_eq_setAverage_blockMatrix _ _).trans hv.symm
  have hp : ∀ᵐ x ∂volume.restrict Q, p + φ.grad x = u.grad x + v.grad x ∧
      q + g x = matVecMul (a x) (u.grad x) - matVecMul (a x).transpose (v.grad x) :=
    hu.and hv'
  refine ⟨φ, g, u, v, hg', hh, ⟨φ, g, hg', ?_, hp⟩, hp⟩
  intro ψ k hk
  rw [hh]
  exact (hA.2 p q).2 ⟨ψ, k, hk, rfl⟩

/-- Cross-test the two minimizing fields on a cube and express the difference
as the average of the two mixed primal–adjoint terms. -/
theorem exists_potential_cross_difference (hR : 0 < R)
    {ap am : Vec d → Mat d} {Ap Am : Mat2 d}
    (hap : IsCGData (cube x₀ R) ap) (ham : IsCGData (cube x₀ R) am)
    (hAp : IsCoarseGrainedMatrix (cube x₀ R) ap Ap) (hAm : IsCoarseGrainedMatrix (cube x₀ R) am Am)
    (p q : Vec d) :
    let Q := cube x₀ R
    ∃ up vp um vm : H1Function Q,
      IsCGPotentials Q ap p q up vp ∧ IsCGPotentials Q am p q um vm ∧
      vec2 p q ⬝ᵥ ((Ap - Am) *ᵥ vec2 p q) =
        ⨍ x in Q, 2 * (vecDot (vm.grad x) (matVecMul (ap x - am x) (up.grad x)) +
          vecDot (vp.grad x) (matVecMul (ap x - am x) (um.grad x))) := by
  intro Q
  obtain ⟨φp, gp, up, vp, hgp, hEp, hpp, hzp⟩ := exists_minimizingPair hR hap hAp p q
  obtain ⟨φm, gm, um, vm, hgm, hEm, hpm, hzm⟩ := exists_minimizingPair hR ham hAm p q
  obtain ⟨_, _, _, _, hep⟩ := isCGData_iff_exists_ellipticOn.mp hap
  obtain ⟨_, _, _, _, hem⟩ := isCGData_iff_exists_ellipticOn.mp ham
  refine ⟨up, vp, um, vm, hpp, hpm, ?_⟩
  rw [coarse_grained_cross_test_sub hap ham hAp hAm p q φp φm φp φm hgp hgm hgp hgm hEp hEm]
  simp only [setAverage_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards [hzp, hzm, hep.elliptic, hem.elliptic] with x hp hm hpE hmE
  rw [hp.1, hp.2, hm.1, hm.2]
  exact cgBlock_cross_sub (ap x) (am x)
    (isUnit_det_symmPart hep.pos hpE) (isUnit_det_symmPart hem.pos hmE) _ _ _ _

end IsotropicDrift.Construction

end
