/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Proofs.UpdateMeasurable.ResidualField
public import IsotropicDrift.Proofs.UpdateMeasStep.TrialCoeff

/-!
# The measurable data of the update for a local state rule (Section 11)

For a state rule local at level `m` (`IsLocalState`) and a parameter `g : Ω → RealSpace d Λ`
measurable for `F_M(ℝ^d)`, `m ≤ M`: the coefficient `a_n = ρ_n a - h_n`, the trial coefficient
`a_n^Z` (for a measurable reference scalar and a mask with measurable graph), the residual `e_n`,
the drifts `b_k`, `k ≤ M` are measurable random fields.  This feeds the data hypotheses of
`update_pair_measurable` from the library files of `Proofs/UpdateMeasurable`.
-/

public section

open MeasureTheory Set IsotropicDrift.Construction IsotropicDrift.Foundations.MeasFields
  IsotropicDrift.Proofs.UpdateMeasurable

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ} {Lam R : ℝ} {m M : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **The gauged coefficient `a_n` is a measurable random matrix field.** -/
theorem measMatField_coeff_of_local {st : Realization d → State d}
    (hst : IsLocalState Lam m R st) (hmM : m ≤ M) (hΛ : 1 ≤ Lam)
    (hrep : ∀ ω : RealSpace d Lam, (st ω.1).fields.IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g) :
    MeasMatField (fun ω x => (st (g ω).1).coeff (g ω).1 x) :=
  measMatField_state_coeff (measField_state_rho hst hmM hrep hg)
    (measMatField_state_h hst hmM hrep hg) (measMatField_realSpace_a hΛ hg)
    (fun ω i j _ _ => ⟨Lam, ae_restrict_of_ae
      ((ae_abs_realSpace_a_le hΛ (g ω) i j).mono fun x hx => by rwa [Real.norm_eq_abs])⟩)

/-- **The trial coefficient `a_n^Z` is a measurable random matrix field.** -/
theorem measMatField_trialCoeff_of_local {st : Realization d → State d}
    (hst : IsLocalState Lam m R st) (hmM : m ≤ M) (hΛ : 1 ≤ Lam)
    (hrep : ∀ ω : RealSpace d Lam, (st ω.1).fields.IsRepresentative)
    {g : Ω → RealSpace d Lam} (hg : Measurable[mΩ, realSigmaOn Lam M univ] g)
    {Pm : Ω → Set (PDE.Vec d)} {sg : Ω → ℝ} (hsg : Measurable sg)
    (hPm : MeasurableSet {q : Ω × PDE.Vec d | q.2 ∈ Pm q.1}) :
    MeasMatField (fun ω x => trialCoeff (sg ω) (Pm ω) (st (g ω).1) (g ω).1 x) :=
  measMatField_trialCoeff (st := fun ω => st (g ω).1) (rl := fun ω => (g ω).1) hsg hPm
    (measMatField_coeff_of_local hst hmM hΛ hrep hg)

end IsotropicDrift.Proofs.UpdateMeasStep

end
