/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.Covariance
import IsotropicDrift.Proofs.UpdateExistsNl.Main
import IsotropicDrift.Proofs.UpdateLinReg.LinBd
import IsotropicDrift.Proofs.UpdateLinReg.Main

/-!
# Covariance clauses of `update_a` with no open input (Section 11)

Clauses two and three of the statement `update_a`: `update_covariant_of_linbd` with its three inputs
discharged by `update_exists_unique`, `linbd_of_run` and `linreg_of_run`.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Covariance of the update** (Section 11): clauses two and three of `p.update`(a). -/
theorem update_a_covariance (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
        (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
      ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
          (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h :=
  update_covariant_of_linbd hd (update_exists_unique hd) (linbd_of_run hd) (linreg_of_run hd)

end IsotropicDrift.Construction

end
