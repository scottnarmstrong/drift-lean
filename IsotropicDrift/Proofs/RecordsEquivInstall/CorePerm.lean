/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivInstall.Install
public import IsotropicDrift.Proofs.RecordsEquivInstall.InstPerm
public import IsotropicDrift.Proofs.RecordsEquivInstall.Representative
public import IsotropicDrift.Proofs.RunUnique.Install
import IsotropicDrift.Construction.InstallEarly

/-!
# Installations at permuted realizations (`p.records`(v), Section 13)

As for translations: for an installation `next` of `c` and an installation `next'` of the permuted
history `cR`, the values of `next'` are the permuted values of `next`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal Matrix
open IsotropicDrift.UpdateCovariance

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Before output stage nine: both installations are the updated pair. -/
theorem installRel_perm_lt_eight (hd : 3 ≤ d) {c cR : RepairCtx d} {kit : Kit d} {n : ℕ}
    (hn : n < 8) (R : Mat d) (hup : (c.upd n).IsRepresentative)
    (hupR : (cR.upd n).IsRepresentative)
    (hρ : (cR.upd n).rho = ((c.upd n).perm R).rho)
    (hh : (cR.upd n).h = ((c.upd n).perm R).h) {next next' : FieldPair d}
    (h : c.InstallRel kit n next) (h' : cR.InstallRel kit n next') :
    next'.rho =ᵐ[volume] (next.perm R).rho ∧ next'.h =ᵐ[volume] (next.perm R).h := by
  have e1 := c.installRel_aeEq_of_lt_eight kit hd hn h (c.installRel_of_lt_eight kit hn hup)
  have e2 := cR.installRel_aeEq_of_lt_eight kit hd hn h' (cR.installRel_of_lt_eight kit hn hupR)
  refine ⟨Filter.EventuallyEq.of_eq ?_, Filter.EventuallyEq.of_eq ?_⟩
  · rw [e2.rho, hρ]
    simp only [FieldPair.perm, e1.rho]
  · rw [e2.h, hh]
    simp only [FieldPair.perm, e1.h]

/-- From output stage nine: the permutation of an installation of `c` is an installation of `cR`,
and installations of `cR` are unique. -/
theorem installRel_perm_ge_eight (hd : 3 ≤ d) {c cR : RepairCtx d} {n : ℕ} {R : Mat d}
    (hR : Homogenization.IsSignedPermutationMatrix R)
    (hm : c.InstMoved (permMo R hR) (Motion.perm R hR) cR n) {κ : KitConstants d} {kit : Kit d}
    (hstand : κ.Standing c.p) (hkit : SweepSpec κ c.p kit.sweepQ kit.sweepTheta)
    (hpair : IsIncreasingPairBalls c.p n (c.instUs n) (c.instVs n))
    (hpair' : IsIncreasingPairBalls cR.p n (cR.instUs n) (cR.instVs n))
    (hS : ∀ γ ∈ c.admitted n, ∀ w, c.IsWitness n γ w →
      SweepInput (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius))
        (activeUnion (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
          (SweepDomain.inward (1.8 * γ.radius)) (c.current n γ w)) (c.current n γ w))
    (hS' : ∀ γ ∈ cR.admitted n, ∀ w, cR.IsWitness n γ w →
      SweepInput (cR.instUs n) (cR.instVs n) γ.center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius))
        (activeUnion (cR.instUs n) (cR.instVs n) γ.center (1.50 * γ.radius)
          (SweepDomain.inward (1.8 * γ.radius)) (cR.current n γ w)) (cR.current n γ w))
    (huniq : ∀ f f' : FieldPair d, cR.InstallRel kit n f → cR.InstallRel kit n f' →
      f.rho = f'.rho ∧ f.h = f'.h)
    {next next' : FieldPair d} (h : c.InstallRel kit n next) (h' : cR.InstallRel kit n next') :
    next'.rho =ᵐ[volume] (next.perm R).rho ∧ next'.h =ᵐ[volume] (next.perm R).h := by
  have hd1 : 1 ≤ d := by omega
  have hrep : next.IsRepresentative := h.1
  have hRy (y : Vec d) : matVecMul R (matVecMul R.transpose y) = y :=
    matVecMul_transpose_self hR y
  have hmove : cR.InstallRel kit n (next.perm R) :=
    hm.installRel_move hd1 kit hstand hkit hpair hpair' hS hS' (hrep.perm hd1 hR)
      (fun y => by
        rw [permMo_T]
        change next.rho (matVecMul R (matVecMul R.transpose y)) = _
        rw [hRy])
      (fun y => by
        rw [permMo_T]
        change R.transpose * next.h (matVecMul R (matVecMul R.transpose y)) * R = _
        rw [hRy]
        change _ = R.transpose * next.h y * R.transpose.transpose
        rw [Matrix.transpose_transpose]) h
  obtain ⟨e1, e2⟩ := huniq _ _ h' hmove
  exact ⟨Filter.EventuallyEq.of_eq e1, Filter.EventuallyEq.of_eq e2⟩

end IsotropicDrift.Construction

end
