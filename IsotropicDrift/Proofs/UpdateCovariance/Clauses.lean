/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Proofs.UpdateCovariance.Mask
public import IsotropicDrift.Proofs.UpdateCovariance.Data
import IsotropicDrift.Proofs.Cover.Stationary
import IsotropicDrift.Proofs.RunExists.Perm

/-!
# Translations and signed permutations as motions (Section 6, Section 11)

A translation of the realization by `z ∈ ℤ^d` is the motion `x ↦ x - z`, and the action of a
signed permutation `R` is the motion `x ↦ Rᵗ x`. Under `𝒮(n)` (H1) the stage-`n` state and the
good events move with these motions, so a motion statement for the updated pair gives the
translation and signed-permutation clauses of `p.update`(a).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance PDE

variable {d : ℕ}

private theorem updCov_isSignedPermutation_one :
    Homogenization.IsSignedPermutationMatrix (1 : PDE.Mat d) :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun _ _ => Matrix.one_apply⟩

/-- **The two covariance clauses of `p.update`(a) from the motion statement** (Section 11): for a
run satisfying `𝒮(n)`, if the updated pair moves with the realization whenever the realization,
the stage-`n` state and the good events of date `n` do, then it commutes with the integer
translations and with the signed permutations. -/
theorem update_covariant_of_motion {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hI : InductionHypothesis p kit P X run n)
    (hmot : ∀ (g : UpdCovMotion d) (ω ω' : Realization d),
      InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
      (∀ y, ω'.a (g.T y) = g.O * ω.a y * g.O.transpose) →
      (∀ m y, ω'.b m (g.T y) = matVecMul g.O (ω.b m y)) →
      (run.state n ω').labels = g.lab '' (run.state n ω).labels →
      (∀ y, (run.state n ω').fields.rho (g.T y) = (run.state n ω).fields.rho y) →
      (∀ y, (run.state n ω').fields.h (g.T y) =
        g.O * (run.state n ω).fields.h y * g.O.transpose) →
      (run.state n ω').pending = g.pentry '' (run.state n ω).pending →
      (∀ w, good p kit run n (g.lat w) ω' ↔ good p kit run n w ω) →
      (run.upd n ω').rho = actScalar g.O g.z (run.upd n ω).rho ∧
        (run.upd n ω').h = actMat g.O g.z (run.upd n ω).h) :
    (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
      (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
      (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
    ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
        (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h := by
  constructor
  · intro z ω hω
    let g : UpdCovMotion d := ⟨1, -z, updCov_isSignedPermutation_one⟩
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
    have h := hmot g ω (ω.shift z) hω (IsotropicDrift.Cover.inRealizationSpace_shift hω z)
      (fun y => by
        rw [hconj]
        change ω.a (g.T y + latticePoint z) = ω.a y
        rw [hTz])
      (fun m y => by
        rw [hvec]
        change ω.b m (g.T y + latticePoint z) = ω.b m y
        rw [hTz])
      (by
        refine hs.2.2.1.trans (image_congr fun β _ => ?_)
        change (⟨β.center + -latticePoint z, β.radius, β.generation⟩ : Label d) =
          ⟨g.T β.center, β.radius, β.generation⟩
        rw [hT, sub_eq_add_neg])
      (fun y => by
        refine (congrFun hs.1 (g.T y)).trans ?_
        change (run.state n ω).fields.rho (g.T y + latticePoint z) = _
        rw [hTz])
      (fun y => by
        rw [hconj]
        refine (congrFun hs.2.1 (g.T y)).trans ?_
        change (run.state n ω).fields.h (g.T y + latticePoint z) = _
        rw [hTz])
      (by
        refine hs.2.2.2.trans (image_congr fun e _ => ?_)
        have he : (fun x : Vec d => x - latticePoint z) = g.T := funext fun x => (hT x).symm
        rw [g.pentry_eq_mapCenters, ← he])
      (fun w => by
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
        rwa [hw] at h)
    have hback (x : Vec d) : matVecMul g.O.transpose (x - latticePoint g.z) =
        x + latticePoint z := by
      change Matrix.mulVec (1 : PDE.Mat d).transpose (x - latticePoint (-z)) = _
      rw [Matrix.transpose_one, Matrix.one_mulVec, hlp, sub_neg_eq_add]
    refine ⟨h.1.trans (funext fun x => ?_), h.2.trans (funext fun x => ?_)⟩
    · change (run.upd n ω).rho (matVecMul g.O.transpose (x - latticePoint g.z)) = _
      rw [hback]
      rfl
    · change g.O * (run.upd n ω).h (matVecMul g.O.transpose (x - latticePoint g.z)) *
        g.O.transpose = _
      rw [hconj, hback]
      rfl
  · intro R hR ω hω
    let g : UpdCovMotion d := ⟨R.transpose, 0, hR.transpose⟩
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
    exact hmot g ω (ω.perm R) hω (existsrun_inRealizationSpace_perm hω hR)
      (fun y => by
        rw [hOt]
        change R.transpose * ω.a (matVecMul R (g.T y)) * R = R.transpose * ω.a y * R
        rw [hback])
      (fun m y => by
        change matVecMul R.transpose (ω.b m (matVecMul R (g.T y))) =
          matVecMul R.transpose (ω.b m y)
        rw [hback])
      (by
        refine hs.2.2.1.trans (image_congr fun β _ => ?_)
        change (⟨matVecMul R.transpose β.center, β.radius, β.generation⟩ : Label d) =
          ⟨g.T β.center, β.radius, β.generation⟩
        rw [hT])
      (fun y => by
        refine (congrFun hs.1 (g.T y)).trans ?_
        change (run.state n ω).fields.rho (matVecMul R (g.T y)) = _
        rw [hback])
      (fun y => by
        rw [hOt]
        refine (congrFun hs.2.1 (g.T y)).trans ?_
        change R.transpose * (run.state n ω).fields.h (matVecMul R (g.T y)) * R =
          R.transpose * (run.state n ω).fields.h y * R
        rw [hback])
      (by
        refine hs.2.2.2.trans (image_congr fun e _ => ?_)
        have he : (matVecMul R.transpose : Vec d → Vec d) = g.T := funext fun x => (hT x).symm
        rw [g.pentry_eq_mapCenters, ← he]
        rfl)
      (fun w => by
        refine hI.h1_events.2.2 R hR (g.lat w) w ?_ ω
        rw [g.latticePoint_lat, hback])

end IsotropicDrift.Construction

end
