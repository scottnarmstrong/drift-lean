/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Proofs.UpdateCleanCell.Kappa
import IsotropicDrift.Proofs.UpdateCells.CellSolution
import IsotropicDrift.Proofs.Excess.ScaleGeometry
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# The largest label radius `u_*` on a clean cell

The paper, Section 11: every label of an admissible hierarchy at
stage `n` has expanded radius at most `3 r_{n-1}^{1 - 1.75 τ}` (Step 1(a) of `p.records`), so
`u_* ≤ 3 H^{1 - 1.75 τ}` with `H = r_{n-1}`, and `22 u_* < h = r_{n-2}` for a large base exponent.
-/

public section

open MeasureTheory

namespace IsotropicDrift.UpdateCleanCell

open IsotropicDrift.Construction

variable {d : ℕ}

/-- `0 ≤ u_* ≤ 3 H^{1 - 1.75 τ}` for an admissible hierarchy at stage `n`, `H = r_{n-1}`. -/
theorem uStar_le_scale {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
    (hm : 40 ≤ p.S.mBase) (hadm : IsAdmissibleHierarchy p.S n H) (U : Set (PDE.Vec d)) :
    0 ≤ uStar H U ∧ uStar H U ≤ 3 * p.rShifted (n + 1) ^ (1 - 1.75 * p.K.tau p.α) := by
  have hrpos : 0 < p.rShifted (n + 1) := by
    unfold ConstructionParams.rShifted
    positivity
  have hB : 0 ≤ 3 * p.rShifted (n + 1) ^ (1 - 1.75 * p.K.tau p.α) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hrpos.le _)
  refine ⟨?_, UpdateCells.uStar_le_of_forall hB fun β hβ => ?_⟩
  · refine Real.sSup_nonneg ?_
    rintro r ⟨β, hβ, rfl, -⟩
    exact mul_nonneg (cRad_pos d).le (hadm.1.1 β hβ).1.le
  · have hg := (hadm.1.1 β hβ).2
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact label_expanded_radius_le p.S hm hadm hβ

/-- **`22 u_* < h`** (Section 11). -/
theorem twentytwo_uStar_lt {p : ConstructionParams d} {n : ℕ} {H : Set (Label d)}
    (hm : 40 ≤ p.S.mBase) (hadm : IsAdmissibleHierarchy p.S n H) (U : Set (PDE.Vec d))
    (hdata : ExpData (p.K.tau p.α) (p.S.mShifted n) (p.S.mShifted (n + 1))
      (p.S.mShifted (n + 2))) :
    22 * uStar H U < p.rShifted n := by
  have h1 := (uStar_le_scale hm hadm U).2
  have h2 := radius_small hdata
  rw [rShifted_eq_rpow p n]
  rw [rShifted_eq_rpow p (n + 1)] at h1
  linarith only [h1, h2]

end IsotropicDrift.UpdateCleanCell

end
