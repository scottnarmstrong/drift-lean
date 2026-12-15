/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateDSymm.MoveData
public import IsotropicDrift.Proofs.UpdateD.MassTransfer
import all IsotropicDrift.Proofs.UpdateD.MassTransfer

/-!
# The inversion through a lattice point is a motion of the run (Section 11)

`RunMoved.trans`: the composition of two motions. `runMoved_reflect`: the realization
`reflectR w ω = (ω^{-1})(· - 2w)` and the stage-`n` data of the run at it are those at `ω` moved by
the motion `y ↦ -y + 2w` (a signed permutation `-1` and the integer translation `2w`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance IsotropicDrift.UpdateD PDE

variable {d : ℕ}

theorem pendingEntry_comp (f g : Vec d → Vec d) (e : PendingEntry d) :
    PendingEntry.mapCenters f (PendingEntry.mapCenters g e) = PendingEntry.mapCenters (f ∘ g) e := by
  classical
  cases e with
  | mk kind owner baseCenter baseRadius =>
    cases owner with
    | mk date sites =>
      simp only [PendingEntry.mapCenters, Finset.image_image, Function.comp_def]

/-- **Composition of motions of the run data.** -/
theorem RunMoved.trans {p : ConstructionParams d} {kit : Kit d} {run : Run d} {n : ℕ}
    {g₁ g₂ g : UpdCovMotion d} {ω ω₁ ω₂ : Realization d}
    (M₁ : RunMoved p kit run n g₁ ω ω₁) (M₂ : RunMoved p kit run n g₂ ω₁ ω₂)
    (hT : ∀ y, g.T y = g₂.T (g₁.T y)) (hO : g.O = g₂.O * g₁.O) :
    RunMoved p kit run n g ω ω₂ where
  a y := by
    rw [hT, M₂.a, M₁.a, hO, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  b m y := by
    rw [hT, M₂.b, M₁.b, hO]
    change _ = Matrix.mulVec (g₂.O * g₁.O) _
    rw [← Matrix.mulVec_mulVec]
    rfl
  labels := by
    rw [M₂.labels, M₁.labels, Set.image_image]
    refine Set.image_congr fun β _ => ?_
    change (⟨g₂.T (g₁.T β.center), β.radius, β.generation⟩ : Label d) =
      ⟨g.T β.center, β.radius, β.generation⟩
    rw [hT]
  rho y := by rw [hT, M₂.rho, M₁.rho]
  h y := by
    rw [hT, M₂.h, M₁.h, hO, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  pending := by
    rw [M₂.pending, M₁.pending, Set.image_image]
    refine Set.image_congr fun e _ => ?_
    rw [g.pentry_eq_mapCenters, g₂.pentry_eq_mapCenters, g₁.pentry_eq_mapCenters,
      pendingEntry_comp]
    congr 1
    exact funext fun y => (hT y).symm
  good w := by
    have hl : g.lat w = g₂.lat (g₁.lat w) := by
      apply UpdCovMotion.latticePoint_injective
      rw [g.latticePoint_lat, g₂.latticePoint_lat, g₁.latticePoint_lat, hT]
    rw [hl, M₂.good, M₁.good]

/-- The motion `y ↦ -y + 2w`. -/
@[expose] noncomputable def reflMotion (w : Fin d → ℤ) : UpdCovMotion d := ⟨-1, (2 : ℤ) • w, isSignedPermutationMatrix_neg_one⟩

theorem reflMotion_O (w : Fin d → ℤ) : (reflMotion w).O = -1 := rfl

theorem reflMotion_z (w : Fin d → ℤ) : (reflMotion w).z = (2 : ℤ) • w := rfl

theorem reflMotion_T (w : Fin d → ℤ) (y : Vec d) :
    (reflMotion w).T y = (shiftMotion (-((2 : ℤ) • w))).T
      ((permMotion (-1) isSignedPermutationMatrix_neg_one).T y) := by
  rw [shiftMotion_T, permMotion_T, (reflMotion w).T_eq_add]
  have hlp : latticePoint (-((2 : ℤ) • w)) = -latticePoint ((2 : ℤ) • w) := by
    funext i
    change (((-((2 : ℤ) • w)) i : ℤ) : ℝ) = -(((((2 : ℤ) • w) i : ℤ)) : ℝ)
    rw [Pi.neg_apply, Int.cast_neg]
  rw [hlp, sub_neg_eq_add, reflMotion_O, reflMotion_z, Matrix.transpose_neg, Matrix.transpose_one]

/-- The inversion of the realization, as a composition of a signed permutation and a translation.
(The body of `reflectR` is not exposed; the equation is read through `import all`.) -/
theorem reflectR_eq (w : Fin d → ℤ) (ω : Realization d) :
    reflectR w ω = (ω.perm (-1)).shift (-((2 : ℤ) • w)) := by
  unfold reflectR
  rfl

/-- **The inversion through a lattice point is a motion of the run data.** -/
theorem runMoved_reflect {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hI : InductionHypothesis p kit P X run n) (w : Fin d → ℤ) (ω : Realization d) :
    RunMoved p kit run n (reflMotion w) ω (reflectR w ω) := by
  rw [reflectR_eq]
  exact (runMoved_perm hI (-1) isSignedPermutationMatrix_neg_one ω).trans
    (runMoved_shift hI (-((2 : ℤ) • w)) (ω.perm (-1))) (reflMotion_T w) (by
      change (-1 : PDE.Mat d) = 1 * (-1 : PDE.Mat d).transpose
      rw [Matrix.transpose_neg, Matrix.transpose_one, Matrix.one_mul])

theorem reflMotion_T_center (w : Fin d → ℤ) : (reflMotion w).T (latticePoint w) = latticePoint w := by
  rw [(reflMotion w).T_eq_add]
  have h2 : latticePoint ((2 : ℤ) • w) = (2 : ℝ) • latticePoint w := by
    funext i
    change ((((2 : ℤ) • w) i : ℤ) : ℝ) = 2 * ((w i : ℤ) : ℝ)
    simp
  rw [reflMotion_z, h2, reflMotion_O]
  funext i
  change ((-1 : PDE.Mat d).mulVec (latticePoint w)) i + (2 * (latticePoint w i)) = latticePoint w i
  rw [Matrix.neg_mulVec, Matrix.one_mulVec]
  simp only [Pi.neg_apply]
  ring

end IsotropicDrift.Construction

end
