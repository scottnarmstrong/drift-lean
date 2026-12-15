/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Events
public import IsotropicDrift.Proofs.UpdateNewResidual.Defs
import IsotropicDrift.Proofs.UpdateAClose.CellMass
import IsotropicDrift.Proofs.UpdateCovarianceClose.StageMove

/-!
# Bridges between the run and the update data (Section 11)

* `updc_workSideBefore_eq`: the side of the incoming cube of Step 7 is `workSideBefore`.
* `updc_substepTest_of_good`: on `𝒢_{n+1}(z)` the substep test holds for the residual `f_ν` of the
  run and the mask `𝒫_n^-` of the step relation.
* `updc_substepTest_congr`: the substep test only reads the a.e. class of `f_ν`.
* `updc_scaled_norm_congr`: the scaled cube norms read only the a.e. class.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.UpdateAClose

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The substep test holds for the residual of the run on the good event. -/
theorem updc_substepTest_of_good (p : ConstructionParams d) (kit : Kit d) (run : Run d) (n ν : ℕ)
    (hν : ν < nSub d) (z : Fin d → ℤ) (ω : Realization d) (hG : good p kit run (n + 1) z ω) :
    substepTest p kit n ν ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
      (run.state n ω) ω (run.subResid n ω ν) z := by
  have h := ((good_succ p kit run n z ω).1 hG).1.2 ν hν
  unfold substepAt at h
  rw [substepAt_mask_eq] at h
  exact h

/-- The substep test reads the residual only through its a.e. class. -/
theorem updc_substepTest_congr (p : ConstructionParams d) (kit : Kit d) {π : Vec d → ℝ}
    (hπ : PartitionSpec π) (hkit : kit.partition = π) (n ν : ℕ) (Pm : Set (Vec d)) (st : State d)
    (ω : Realization d) {f f' : Vec d → Vec d} (hf : f =ᵐ[volume] f') (z : Fin d → ℤ)
    (hH : 0 < p.rShifted (n + 1)) :
    substepTest p kit n ν Pm st ω f z → substepTest p kit n ν Pm st ω f' z := by
  rintro ⟨Y, hY, hw⟩
  refine ⟨Y, fun k => ?_, hw⟩
  exact (aclose_isCellMass_congr p kit hπ hkit n ν _ hH rfl (ae_restrict_of_ae hf)
    (ae_restrict_of_ae hf) Filter.EventuallyEq.rfl (fun _ => rfl) (Y k)).1 (hY k)

/-- A scaled cube norm of the residual reads only its a.e. class. -/
theorem updc_scaled_norm_congr (q : ENNReal) (s : ℝ) (S : Set (Vec d)) {f f' : Vec d → Vec d}
    (hf : f =ᵐ[volume] f') (D : ℝ) :
    ENNReal.ofReal s * vecAvgLpNorm q S f ≤ ENNReal.ofReal D ↔
      ENNReal.ofReal s * vecAvgLpNorm q S f' ≤ ENNReal.ofReal D := by
  rw [aclose_vecAvgLpNorm_congr_ae q S (ae_restrict_of_ae hf)]

end IsotropicDrift.Construction

end
