/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.GaugeSensClose.FilledPair
import IsotropicDrift.Foundations.CoarseGrainedMore.CubePotentials
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.GaugeSens.CrossTesting
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# Potentials of the minimizers with their equations, and the filled cross identity

The paper, Section 12. The potentials named by `IsCGPotentials`
carry no equation of their own; the minimizer produces `u` with `∇·c∇u = 0` in `Q`
(`l.cg`(a), Section 6), which the gauge identities of Section 12 use. This file
returns the potentials together with that equation, and then repeats the filled cross
identity of `exists_filled_cross` with the potentials chosen so.
-/

public section

open MeasureTheory Set Filter PDE Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {Φ : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ}
  {L Ls : Set (Label d) → Set (Vec d) → (Vec d → Vec d) → Vec d → Vec d}

/-- The minimizer of `(Q, c)` at the load `(p, q)` has potentials `(u, v)` with `∇·c∇u = 0`. -/
theorem exists_potentials_with_equation {x₀ : Vec d} {R : ℝ} (hR : 0 < R) {c : Vec d → Mat d}
    {A : Mat2 d} (hc : IsCGData (cube x₀ R) c) (hA : IsCoarseGrainedMatrix (cube x₀ R) c A)
    (p q : Vec d) :
    ∃ u v : H1Function (cube x₀ R), IsCGPotentials (cube x₀ R) c p q u v ∧
      ∀ ψ : H10Function (cube x₀ R),
        (∫ x in cube x₀ R, vecDot (matVecMul (c x) (u.grad x)) (ψ.grad x)) = 0 := by
  obtain ⟨_, _, _, _, he⟩ := Foundations.isCGData_iff_exists_ellipticOn.mp hc
  obtain ⟨φ, g, hg, hv, u, v, hu, hv', heq, -, -⟩ :=
    Foundations.coarseGrained_minimizer_potentials_cube x₀ hR he
      ((Foundations.isCoarseGrainedMatrix_iff_isCoarseGrained A).mp hA) p q
  have hg' := (Foundations.isSolZero_iff_isSolenoidalZero g).mpr hg
  have hh : cgEnergy (cube x₀ R) c (fun x => p + φ.grad x) (fun x => q + g x) =
      (1 / 2 : ℝ) * (vec2 p q ⬝ᵥ (A *ᵥ vec2 p q)) :=
    (Foundations.cgEnergy_eq_setAverage_blockMatrix _ _).trans hv.symm
  refine ⟨u, v, ⟨φ, g, hg', ?_, hu.and hv'⟩, heq⟩
  intro ψ k hk
  rw [hh]
  exact (hA.2 p q).2 ⟨ψ, k, hk, rfl⟩

/-- The filled cross identity (Section 12), with the potentials chosen together with
their equations `∇·a_±∇u_± = 0` in `Q`. -/
theorem exists_filled_cross_eqs (hd : 3 ≤ d) (hspec : FillISpec κ p Φ L Ls) (hst : κ.Standing p)
    {n : ℕ} {I : Set (Label d)} {x₀ : Vec d} {R : ℝ} (hR : 0 < R)
    (hI : FillHypI p n I (cube x₀ R)) (hmeas : FillMeas L Ls I (cube x₀ R))
    {ap am : Vec d → Mat d} {Ap Am : Mat2 d}
    (hap : IsCGData (cube x₀ R) ap) (ham : IsCGData (cube x₀ R) am)
    (hAp : IsCoarseGrainedMatrix (cube x₀ R) ap Ap)
    (hAm : IsCoarseGrainedMatrix (cube x₀ R) am Am) (p₀ q₀ : Vec d) :
    let Q := cube x₀ R
    ∃ (up vp um vm : H1Function Q) (φp φm ψp ψm : H10Function Q) (gp gm kp km : Vec d → Vec d),
      IsCGPotentials Q ap p₀ q₀ up vp ∧ IsCGPotentials Q am p₀ q₀ um vm ∧
      (∀ ψ : H10Function Q, (∫ x in Q, vecDot (matVecMul (ap x) (up.grad x)) (ψ.grad x)) = 0) ∧
      (∀ ψ : H10Function Q, (∫ x in Q, vecDot (matVecMul (am x) (um.grad x)) (ψ.grad x)) = 0) ∧
      IsSolZero Q gp ∧ IsSolZero Q gm ∧ IsSolZero Q kp ∧ IsSolZero Q km ∧
      (∀ᵐ x ∂volume.restrict Q, p₀ + φp.grad x = up.grad x + vp.grad x ∧
        q₀ + gp x = matVecMul (ap x) (up.grad x) - matVecMul (ap x).transpose (vp.grad x)) ∧
      (∀ᵐ x ∂volume.restrict Q, p₀ + φm.grad x = um.grad x + vm.grad x ∧
        q₀ + gm x = matVecMul (am x) (um.grad x) - matVecMul (am x).transpose (vm.grad x)) ∧
      (∀ᵐ x ∂volume.restrict Q, p₀ + ψp.grad x = L I Q (up + vp).grad x) ∧
      (∀ᵐ x ∂volume.restrict Q, p₀ + ψm.grad x = L I Q (um + vm).grad x) ∧
      (∀ x, q₀ + kp x = Ls I Q (fun y => q₀ + gp y) x) ∧
      (∀ x, q₀ + km x = Ls I Q (fun y => q₀ + gm y) x) ∧
      vec2 p₀ q₀ ⬝ᵥ ((Ap - Am) *ᵥ vec2 p₀ q₀) =
        ⨍ x in Q,
          (cgBlock (ap x) *ᵥ vec2 (p₀ + φp.grad x) (q₀ + gp x)) ⬝ᵥ
              vec2 (p₀ + ψm.grad x) (q₀ + km x) -
            (cgBlock (am x) *ᵥ vec2 (p₀ + φm.grad x) (q₀ + gm x)) ⬝ᵥ
              vec2 (p₀ + ψp.grad x) (q₀ + kp x) := by
  intro Q
  have hfin : volume Q ≠ ⊤ := (Foundations.PoincareForms.volume_cube_lt_top x₀ hR).ne
  obtain ⟨up, vp, hp, hep⟩ := exists_potentials_with_equation hR hap hAp p₀ q₀
  obtain ⟨um, vm, hm, hem⟩ := exists_potentials_with_equation hR ham hAm p₀ q₀
  obtain ⟨φp, gp, ψp, kp, hgp, hkp, hEp, hrp, hfp, hkp'⟩ :=
    exists_filled_pair hd hspec hst hI hfin hmeas hAp p₀ q₀ hp
  obtain ⟨φm, gm, ψm, km, hgm, hkm, hEm, hrm, hfm, hkm'⟩ :=
    exists_filled_pair hd hspec hst hI hfin hmeas hAm p₀ q₀ hm
  refine ⟨up, vp, um, vm, φp, φm, ψp, ψm, gp, gm, kp, km, hp, hm, hep, hem, hgp, hgm, hkp, hkm,
    hrp, hrm, hfp, hfm, hkp', hkm', ?_⟩
  exact Foundations.GaugeSens.coarse_grained_cross_test_sub hap ham hAp hAm p₀ q₀ φp φm ψp ψm
    hgp hgm hkp hkm hEp hEm

end IsotropicDrift.Construction

end
