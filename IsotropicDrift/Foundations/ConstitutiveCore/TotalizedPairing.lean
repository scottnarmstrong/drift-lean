/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import PDEFoundation.Ambient.Basis

/-!
# Square-integrability excludes the earlier totalized-gradient witness

The repaired Dirichlet relation in Section 11 requires the given
gradient to be in `L²`. The old field made every pairing vanish even after
adding a constant vector, which is impossible on a window of positive
finite volume once its coordinates are integrable.
-/

public section

open Filter MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

/-- The former counterexample's totalized pairing property contradicts
the repaired `VecMemLp 2` clause already on any one basis coordinate. -/
theorem not_vecMemLp_of_totalized_pairings {d : ℕ} {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hUtop : volume U ≠ ∞) (i : Fin d) {DG : Vec d → Vec d}
    (hpair : ∀ {a b : Vec d → Vec d}, AEStronglyMeasurable a (volume.restrict U) →
      AEStronglyMeasurable b (volume.restrict U) →
      ∫ x in U, vecDot (DG x + b x) (a x) = 0) :
    ¬ VecMemLp 2 U DG := by
  intro hDG
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUtop
  have hm := MemLp.integrable (by norm_num) (hDG i)
  have h0 := hpair (a := fun _ => basisVec i) (b := fun _ => 0)
    aestronglyMeasurable_const aestronglyMeasurable_const
  have h1 := hpair (a := fun _ => basisVec i) (b := fun _ => basisVec i)
    aestronglyMeasurable_const aestronglyMeasurable_const
  simp only [add_zero, vecDot_basisVec_right] at h0
  simp only [vecDot_basisVec_right, Pi.add_apply, basisVec_apply, ite_true] at h1
  rw [integral_add hm (integrable_const _), h0, zero_add, setIntegral_const, smul_eq_mul, mul_one] at h1
  exact (ENNReal.toReal_ne_zero.mpr ⟨hU0, hUtop⟩) h1

end IsotropicDrift.Foundations.ConstitutiveCore
