/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.RunMoved
import IsotropicDrift.Proofs.Cover.Stationary
import IsotropicDrift.Proofs.RunExists.Perm

/-!
# The realizations `ω(· + z)` and `ω^R` are moved by a motion at every stage of a run (Section 11)

`runMoved_shift`, `runMoved_perm`: by (H1) at stage `h` (`h1_state`, `h1_events`), for every
realization `ω`, in the realization space or not, the stage-`h` data of the run at `ω(· + z)`
(resp. `ω^R`) are those at `ω` moved by the motion `shiftMotion z` (resp. `permMotion R`). This is
the first half of `covariantEvents_of_motion`, stated for all realizations and every stage.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance PDE

variable {d : ℕ}

theorem shiftMotion_signed_one :
    Homogenization.IsSignedPermutationMatrix (1 : PDE.Mat d) :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun _ _ => Matrix.one_apply⟩

/-- The motion `y ↦ y - z`: the realization `ω(· + z)` is `ω` moved by it. -/
@[expose] noncomputable def shiftMotion (z : Fin d → ℤ) : UpdCovMotion d := ⟨1, -z, shiftMotion_signed_one⟩

/-- The motion `y ↦ Rᵗ y`: the realization `ω^R` is `ω` moved by it. -/
@[expose] noncomputable def permMotion (R : PDE.Mat d) (hR : Homogenization.IsSignedPermutationMatrix R) :
    UpdCovMotion d := ⟨R.transpose, 0, hR.transpose⟩

theorem runMoved_shift {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hI : InductionHypothesis p kit P X run n) (z : Fin d → ℤ) (ω : Realization d) :
    RunMoved p kit run n (shiftMotion z) ω (ω.shift z) := by
  let g : UpdCovMotion d := shiftMotion z
  have hlp : latticePoint (-z) = -latticePoint z := by
    funext i
    change (((-z) i : ℤ) : ℝ) = -((z i : ℤ) : ℝ)
    rw [Pi.neg_apply, Int.cast_neg]
  have hT (y : Vec d) : g.T y = y - latticePoint z := by
    rw [g.T_eq_add]
    change Matrix.mulVec (1 : PDE.Mat d) y + latticePoint (-z) = _
    rw [Matrix.one_mulVec, hlp, sub_eq_add_neg]
  have hTz (y : Vec d) : g.T y + latticePoint z = y := by rw [hT, sub_add_cancel]
  have hconj (M : PDE.Mat d) : g.O * M * g.O.transpose = M := by
    change (1 : PDE.Mat d) * M * (1 : PDE.Mat d).transpose = M
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hvec (v : Vec d) : matVecMul g.O v = v := Matrix.one_mulVec v
  have hs := hI.h1_state.2.1 z ω
  have M : RunMoved p kit run n g ω (ω.shift z) :=
    { a := fun y => by
        rw [hconj]
        change ω.a (g.T y + latticePoint z) = ω.a y
        rw [hTz]
      b := fun m y => by
        rw [hvec]
        change ω.b m (g.T y + latticePoint z) = ω.b m y
        rw [hTz]
      labels := by
        refine hs.2.2.1.trans (image_congr fun β _ => ?_)
        change (⟨β.center + -latticePoint z, β.radius, β.generation⟩ : Label d) =
          ⟨g.T β.center, β.radius, β.generation⟩
        rw [hT, sub_eq_add_neg]
      rho := fun y => by
        refine (congrFun hs.1 (g.T y)).trans ?_
        change (run.state n ω).fields.rho (g.T y + latticePoint z) = _
        rw [hTz]
      h := fun y => by
        rw [hconj]
        refine (congrFun hs.2.1 (g.T y)).trans ?_
        change (run.state n ω).fields.h (g.T y + latticePoint z) = _
        rw [hTz]
      pending := by
        refine hs.2.2.2.trans (image_congr fun e _ => ?_)
        have he : (fun x : Vec d => x - latticePoint z) = g.T := funext fun x => (hT x).symm
        rw [g.pentry_eq_mapCenters, ← he]
      good := fun w => by
        have hw : g.lat w + z = w := by
          have h : latticePoint (g.lat w + z) = latticePoint w := by
            have e : latticePoint (g.lat w + z) =
                latticePoint (g.lat w) + latticePoint z := by
              funext i
              change (((g.lat w + z) i : ℤ) : ℝ) = (((g.lat w) i : ℤ) : ℝ) + ((z i : ℤ) : ℝ)
              rw [Pi.add_apply, Int.cast_add]
            rw [e, g.latticePoint_lat, hTz]
          exact UpdCovMotion.latticePoint_injective h
        have h := hI.h1_events.2.1 z (g.lat w) ω
        rwa [hw] at h }
  exact M

theorem shiftMotion_lat (z y : Fin d → ℤ) : (shiftMotion z).lat (y + z) = y := by
  let g : UpdCovMotion d := shiftMotion z
  have hlp : latticePoint (-z) = -latticePoint z := by
    funext i
    change (((-z) i : ℤ) : ℝ) = -((z i : ℤ) : ℝ)
    rw [Pi.neg_apply, Int.cast_neg]
  have hT (y : Vec d) : g.T y = y - latticePoint z := by
    rw [g.T_eq_add]
    change Matrix.mulVec (1 : PDE.Mat d) y + latticePoint (-z) = _
    rw [Matrix.one_mulVec, hlp, sub_eq_add_neg]
  apply UpdCovMotion.latticePoint_injective
  have e : latticePoint (y + z) = latticePoint y + latticePoint z := by
    funext i
    change (((y + z) i : ℤ) : ℝ) = ((y i : ℤ) : ℝ) + ((z i : ℤ) : ℝ)
    rw [Pi.add_apply, Int.cast_add]
  rw [g.latticePoint_lat, e, hT, add_sub_cancel_right]

theorem runMoved_perm {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hI : InductionHypothesis p kit P X run n) (R : PDE.Mat d)
    (hR : Homogenization.IsSignedPermutationMatrix R) (ω : Realization d) :
    RunMoved p kit run n (permMotion R hR) ω (ω.perm R) := by
  let g : UpdCovMotion d := permMotion R hR
  have hT (y : Vec d) : g.T y = matVecMul R.transpose y := by
    have h0 : latticePoint (0 : Fin d → ℤ) = (0 : Vec d) := by
      funext i
      exact Int.cast_zero
    rw [g.T_eq_add]
    change matVecMul R.transpose y + latticePoint (0 : Fin d → ℤ) = _
    rw [h0, add_zero]
  have hback (y : Vec d) : matVecMul R (g.T y) = y := by
    rw [hT]
    change R.mulVec (R.transpose.mulVec y) = y
    rw [Matrix.mulVec_mulVec, show R * R.transpose = 1 from hR.mul_transpose_self,
      Matrix.one_mulVec]
  have hOt : g.O.transpose = R := Matrix.transpose_transpose R
  have hs := hI.h1_state.2.2 R hR ω
  have M : RunMoved p kit run n g ω (ω.perm R) :=
    { a := fun y => by
        rw [hOt]
        change R.transpose * ω.a (matVecMul R (g.T y)) * R = R.transpose * ω.a y * R
        rw [hback]
      b := fun m y => by
        change matVecMul R.transpose (ω.b m (matVecMul R (g.T y))) =
          matVecMul R.transpose (ω.b m y)
        rw [hback]
      labels := by
        refine hs.2.2.1.trans (image_congr fun β _ => ?_)
        change (⟨matVecMul R.transpose β.center, β.radius, β.generation⟩ : Label d) =
          ⟨g.T β.center, β.radius, β.generation⟩
        rw [hT]
      rho := fun y => by
        refine (congrFun hs.1 (g.T y)).trans ?_
        change (run.state n ω).fields.rho (matVecMul R (g.T y)) = _
        rw [hback]
      h := fun y => by
        rw [hOt]
        refine (congrFun hs.2.1 (g.T y)).trans ?_
        change R.transpose * (run.state n ω).fields.h (matVecMul R (g.T y)) * R =
          R.transpose * (run.state n ω).fields.h y * R
        rw [hback]
      pending := by
        refine hs.2.2.2.trans (image_congr fun e _ => ?_)
        have he : (matVecMul R.transpose : Vec d → Vec d) = g.T := funext fun x => (hT x).symm
        rw [g.pentry_eq_mapCenters, ← he]
        rfl
      good := fun w => by
        refine hI.h1_events.2.2 R hR (g.lat w) w ?_ ω
        rw [g.latticePoint_lat, hback] }
  exact M

theorem permMotion_lat (R : PDE.Mat d) (hR : Homogenization.IsSignedPermutationMatrix R)
    (y y' : Fin d → ℤ) (hy : latticePoint y' = PDE.matVecMul R (latticePoint y)) :
    (permMotion R hR).lat y' = y := by
  let g : UpdCovMotion d := permMotion R hR
  have hT (y : Vec d) : g.T y = matVecMul R.transpose y := by
    have h0 : latticePoint (0 : Fin d → ℤ) = (0 : Vec d) := by
      funext i
      exact Int.cast_zero
    rw [g.T_eq_add]
    change matVecMul R.transpose y + latticePoint (0 : Fin d → ℤ) = _
    rw [h0, add_zero]
  apply UpdCovMotion.latticePoint_injective
  rw [g.latticePoint_lat, hy, hT]
  change Matrix.mulVec R.transpose (Matrix.mulVec R (latticePoint y)) = _
  rw [Matrix.mulVec_mulVec, show R.transpose * R = 1 from hR.transpose_mul_self,
    Matrix.one_mulVec]

theorem shiftMotion_T (z : Fin d → ℤ) (y : Vec d) : (shiftMotion z).T y = y - latticePoint z := by
  have hlp : latticePoint (-z) = -latticePoint z := by
    funext i
    change (((-z) i : ℤ) : ℝ) = -((z i : ℤ) : ℝ)
    rw [Pi.neg_apply, Int.cast_neg]
  rw [(shiftMotion z).T_eq_add]
  change Matrix.mulVec (1 : PDE.Mat d) y + latticePoint (-z) = _
  rw [Matrix.one_mulVec, hlp, sub_eq_add_neg]

theorem permMotion_T (R : PDE.Mat d) (hR : Homogenization.IsSignedPermutationMatrix R) (y : Vec d) :
    (permMotion R hR).T y = matVecMul R.transpose y := by
  have h0 : latticePoint (0 : Fin d → ℤ) = (0 : Vec d) := by
    funext i
    exact Int.cast_zero
  rw [(permMotion R hR).T_eq_add]
  change matVecMul R.transpose y + latticePoint (0 : Fin d → ℤ) = _
  rw [h0, add_zero]

end IsotropicDrift.Construction

end
