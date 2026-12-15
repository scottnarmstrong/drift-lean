/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateSteps.ResidualBookkeeping

/-!
# The residuals `f_ν` of a run: support and integrability (Section 11)

For the incoming residuals `f ν`, `ν ≤ n_sub`, of `UpdateRel` (for the run, `f = run.subResid n ω`):
`f ν = 0` almost everywhere on `𝒫_n^- ∪ ⋃𝒟_n`, and `f ν ∈ L^{2d}(K)` for every compact `K`.  These are
the hypotheses `f_ν = 0` on `𝒫_n^-` and `f_ν ∈ L²` on the cells of `cmpb_mass_data_cmpCells`, and
`VecMemLp (2d)` of the cell test and of `N ‖f_ν‖_{L²(U)} ≤ C l d_ν`.
-/

public section

open MeasureTheory Set
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompareB

variable {d : ℕ}

/-- The residuals vanish on the mask and the holes, and are `L^{2d}_loc`. -/
theorem cmpb_resid_facts {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {σ : ℝ}
    {Pm : Set (PDE.Vec d)} {st : State d} {ω : Realization d} {upd : FieldPair d}
    {f : ℕ → PDE.Vec d → PDE.Vec d} (hupd : UpdateRel p kit n σ Pm st ω upd f) {ν : ℕ}
    (hν : ν ≤ nSub d) :
    (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ Pm ∪ holeUnion p st → f ν x = 0) ∧
      ∀ K : Set (PDE.Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K (f ν) := by
  obtain ⟨-, dat, hdat, hfeq, -⟩ := hupd
  have hfν : f ν =ᵐ[volume] dat.f ν := hfeq ν hν
  refine ⟨?_, fun K hK => ?_⟩
  · filter_upwards [hdat.f_ae_zero_on_mask_and_holes hν, hfν] with x hx hfx hmem
    rw [hfx]
    exact hx hmem
  · exact fun i => (hdat.2.1 ν hν K hK i).ae_eq
      ((ae_restrict_of_ae hfν.symm).mono fun x hx => by rw [hx])

end IsotropicDrift.UpdateCompareB

end
