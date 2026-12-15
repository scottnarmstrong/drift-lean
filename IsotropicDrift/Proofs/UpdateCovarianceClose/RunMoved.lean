/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.SubstepMove
public import IsotropicDrift.Proofs.UpdateCovariance.Mask
public import IsotropicDrift.Construction.Run

/-!
# The realization `ω'` is the realization `ω` moved by `g`, at stage `n` of a run

The seven premises of `update_motion_of_update_unique` on the moved realization (the coefficient,
the drifts, the labels, `ρ_n`, `h_n`, the pending family and the good events of date `n`), packaged,
and their symmetry under the inverse motion.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance PDE

variable {d : ℕ}

/-- The realization `ω'` and the stage-`n` data of the run at `ω'` are those at `ω` moved by `g`. -/
structure RunMoved (p : ConstructionParams d) (kit : Kit d) (run : Run d) (n : ℕ)
    (g : UpdCovMotion d) (ω ω' : Realization d) : Prop where
  a : ∀ y, ω'.a (g.T y) = g.O * ω.a y * g.O.transpose
  b : ∀ m y, ω'.b m (g.T y) = matVecMul g.O (ω.b m y)
  labels : (run.state n ω').labels = g.lab '' (run.state n ω).labels
  rho : ∀ y, (run.state n ω').fields.rho (g.T y) = (run.state n ω).fields.rho y
  h : ∀ y, (run.state n ω').fields.h (g.T y) =
    g.O * (run.state n ω).fields.h y * g.O.transpose
  pending : (run.state n ω').pending = g.pentry '' (run.state n ω).pending
  good : ∀ w, good p kit run n (g.lat w) ω' ↔ good p kit run n w ω

end IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

variable {d : ℕ} (g : UpdCovMotion d)

namespace UpdCovMotion

theorem lab_inv_lab (β : Label d) : g.inv.lab (g.lab β) = β := by
  cases β
  change (⟨g.inv.T (g.T _), _, _⟩ : Label d) = _
  rw [g.inv_T_T]
  rfl

theorem inv_lab_image (L : Set (Label d)) : g.inv.lab '' (g.lab '' L) = L := by
  rw [image_image]
  simp only [g.lab_inv_lab, image_id']

theorem lat_inv_lat (w : Fin d → ℤ) : g.lat (g.inv.lat w) = w := by
  apply UpdCovMotion.latticePoint_injective
  rw [g.latticePoint_lat, g.inv.latticePoint_lat, g.T_inv_T]

theorem pentry_inv_pentry (e : PendingEntry d) : g.inv.pentry (g.pentry e) = e := by
  classical
  rw [g.pentry_eq_mapCenters, g.inv.pentry_eq_mapCenters]
  cases e with
  | mk kind owner baseCenter baseRadius =>
    cases owner with
    | mk date sites =>
      simp only [PendingEntry.mapCenters, Finset.image_image, g.inv_T_T, Function.comp_def,
        Finset.image_id']

theorem inv_pentry_image (P : Set (PendingEntry d)) : g.inv.pentry '' (g.pentry '' P) = P := by
  rw [image_image]
  simp only [g.pentry_inv_pentry, image_id']

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance PDE

variable {d : ℕ}

/-- The moved relation is symmetric: `ω` is `ω'` moved by the inverse motion. -/
theorem RunMoved.inv {p : ConstructionParams d} {kit : Kit d} {run : Run d} {n : ℕ}
    {g : UpdCovMotion d} {ω ω' : Realization d} (M : RunMoved p kit run n g ω ω') :
    RunMoved p kit run n g.inv ω' ω where
  a y := by
    have h := M.a (g.inv.T y)
    rw [g.T_inv_T] at h
    change ω.a (g.inv.T y) = g.O.transpose * ω'.a y * g.O.transpose.transpose
    rw [h, Matrix.transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g.transpose_mul,
      Matrix.one_mul, Matrix.mul_assoc, g.transpose_mul, Matrix.mul_one]
  b m y := by
    have h := M.b m (g.inv.T y)
    rw [g.T_inv_T] at h
    change ω.b m (g.inv.T y) = matVecMul g.O.transpose (ω'.b m y)
    rw [h]
    change _ = Matrix.mulVec g.O.transpose (Matrix.mulVec g.O (ω.b m (g.inv.T y)))
    rw [Matrix.mulVec_mulVec, g.transpose_mul, Matrix.one_mulVec]
  labels := by rw [M.labels, g.inv_lab_image]
  rho y := by
    have h := M.rho (g.inv.T y)
    rw [g.T_inv_T] at h
    exact h.symm
  h y := by
    have h := M.h (g.inv.T y)
    rw [g.T_inv_T] at h
    change (run.state n ω).fields.h (g.inv.T y) =
      g.O.transpose * (run.state n ω').fields.h y * g.O.transpose.transpose
    rw [h, Matrix.transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g.transpose_mul,
      Matrix.one_mul, Matrix.mul_assoc, g.transpose_mul, Matrix.mul_one]
  pending := by rw [M.pending, g.inv_pentry_image]
  good w := by
    have h := M.good (g.inv.lat w)
    rw [g.lat_inv_lat] at h
    exact h.symm

end IsotropicDrift.Construction

end
