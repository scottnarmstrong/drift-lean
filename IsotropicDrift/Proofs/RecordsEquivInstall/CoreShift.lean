/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsEquivInstall.Install
public import IsotropicDrift.Proofs.RecordsEquivInstall.InstShift
public import IsotropicDrift.Proofs.RecordsEquivInstall.Representative
public import IsotropicDrift.Proofs.RunUnique.Install
import IsotropicDrift.Construction.InstallEarly

/-!
# Installations at translated realizations (`p.records`(v), Section 13)

For an installation `next` of `c` and an installation `next'` of the translated history `cz`, the
values of `next'` are the translated values of `next`. Before output stage nine this is the
uniqueness of the installation (it is the updated pair); from stage nine on, the translate of
`next` is an installation of `cz`, and installations of `cz` are unique.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.UpdateCovariance

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Before output stage nine: both installations are the updated pair. -/
theorem installRel_shift_lt_eight (hd : 3 ≤ d) {c cz : RepairCtx d} {kit : Kit d} {n : ℕ}
    (hn : n < 8) (z : Fin d → ℤ) (hup : (c.upd n).IsRepresentative)
    (hupz : (cz.upd n).IsRepresentative)
    (hρ : (cz.upd n).rho = shiftField z (c.upd n).rho)
    (hh : (cz.upd n).h = shiftField z (c.upd n).h) {next next' : FieldPair d}
    (h : c.InstallRel kit n next) (h' : cz.InstallRel kit n next') :
    next'.rho =ᵐ[volume] (next.shift z).rho ∧ next'.h =ᵐ[volume] (next.shift z).h := by
  have e1 := c.installRel_aeEq_of_lt_eight kit hd hn h (c.installRel_of_lt_eight kit hn hup)
  have e2 := cz.installRel_aeEq_of_lt_eight kit hd hn h' (cz.installRel_of_lt_eight kit hn hupz)
  refine ⟨Filter.EventuallyEq.of_eq ?_, Filter.EventuallyEq.of_eq ?_⟩
  · rw [e2.rho, hρ, ← e1.rho]
    rfl
  · rw [e2.h, hh, ← e1.h]
    rfl

/-- From output stage nine: the translate of an installation of `c` is an installation of `cz`,
and installations of `cz` are unique. -/
theorem installRel_shift_ge_eight (hd : 3 ≤ d) {c cz : RepairCtx d} {n : ℕ} {z : Fin d → ℤ}
    (hm : c.InstMoved (shiftMo z) (Motion.shift z) cz n) {κ : KitConstants d} {kit : Kit d}
    (hstand : κ.Standing c.p) (hkit : SweepSpec κ c.p kit.sweepQ kit.sweepTheta)
    (hpair : IsIncreasingPairBalls c.p n (c.instUs n) (c.instVs n))
    (hpair' : IsIncreasingPairBalls cz.p n (cz.instUs n) (cz.instVs n))
    (hS : ∀ γ ∈ c.admitted n, ∀ w, c.IsWitness n γ w →
      SweepInput (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius))
        (activeUnion (c.instUs n) (c.instVs n) γ.center (1.50 * γ.radius)
          (SweepDomain.inward (1.8 * γ.radius)) (c.current n γ w)) (c.current n γ w))
    (hS' : ∀ γ ∈ cz.admitted n, ∀ w, cz.IsWitness n γ w →
      SweepInput (cz.instUs n) (cz.instVs n) γ.center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius))
        (activeUnion (cz.instUs n) (cz.instVs n) γ.center (1.50 * γ.radius)
          (SweepDomain.inward (1.8 * γ.radius)) (cz.current n γ w)) (cz.current n γ w))
    (huniq : ∀ f f' : FieldPair d, cz.InstallRel kit n f → cz.InstallRel kit n f' →
      f.rho = f'.rho ∧ f.h = f'.h)
    {next next' : FieldPair d} (h : c.InstallRel kit n next) (h' : cz.InstallRel kit n next') :
    next'.rho =ᵐ[volume] (next.shift z).rho ∧ next'.h =ᵐ[volume] (next.shift z).h := by
  have hd1 : 1 ≤ d := by omega
  have hrep : next.IsRepresentative := h.1
  have hmove : cz.InstallRel kit n (next.shift z) :=
    hm.installRel_move hd1 kit hstand hkit hpair hpair' hS hS' (hrep.shift z)
      (fun y => by
        rw [shiftMo_T]
        exact shiftField_apply_neg z _ y)
      (fun y => by
        rw [shiftMo_T, shiftMo_conj]
        exact shiftField_apply_neg z _ y) h
  obtain ⟨e1, e2⟩ := huniq _ _ h' hmove
  exact ⟨Filter.EventuallyEq.of_eq e1, Filter.EventuallyEq.of_eq e2⟩

end IsotropicDrift.Construction

end
