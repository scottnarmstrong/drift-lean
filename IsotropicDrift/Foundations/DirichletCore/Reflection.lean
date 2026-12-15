/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Foundations.PoincareForms.Reflection

/-!
# Identifying the even reflection used by the free fill

The paper, Section 11 and Section 15.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

private theorem foldInterval_eq_foldR {a b t : ℝ} (hab : a < b)
    (hlo : 2 * a - b < t) (hhi : t < 2 * b - a) :
    foldInterval a b t = Homogenization.foldR a b t := by
  have hlen : 0 < 2 * (b - a) := by linarith only [hab]
  unfold foldInterval Homogenization.foldR
  by_cases ha : t < a
  · have hf : ⌊(t - a) / (2 * (b - a))⌋ = (-1 : ℤ) := by
      apply Int.floor_eq_iff.mpr
      norm_num
      constructor
      · exact (le_div_iff₀ hlen).2 (by linarith only [hlo, hab])
      · exact div_neg_of_neg_of_pos (sub_neg.mpr ha) hlen
    rw [hf, ite_eq_left ha, Int.cast_neg, Int.cast_one,
      min_eq_right (by linarith only [hlo, hab])]
    ring
  · have haf : a ≤ t := le_of_not_gt ha
    have hf : ⌊(t - a) / (2 * (b - a))⌋ = (0 : ℤ) := by
      apply Int.floor_eq_iff.mpr
      norm_num
      exact ⟨div_nonneg (sub_nonneg.mpr haf) hlen.le,
        (div_lt_iff₀ hlen).2 (by linarith only [hhi])⟩
    rw [hf, ite_eq_right ha, Int.cast_zero, mul_zero, sub_zero]
    by_cases hb : b < t
    · rw [ite_eq_left hb, min_eq_right (by linarith only [hb])]
      ring
    · rw [ite_eq_right hb, min_eq_left (by linarith only [le_of_not_gt hb])]
      ring

/-- The installed periodic fold and the Sobolev one-step fold agree on the
tripled cube, the whole domain used for the lift at Section 15. -/
theorem foldCube_eqOn_cubeFold (z : Vec d) {R : ℝ} (hR : 0 < R) :
    EqOn (foldCube z R) (PoincareForms.cubeFold z R) (cube z (3 * R)) := by
  intro x hx
  funext i
  have h := mem_univ_pi.mp hx i
  change z i - (3 * R) / 2 < x i ∧ x i < z i + (3 * R) / 2 at h
  exact foldInterval_eq_foldR (by linarith only [hR]) (by linarith only [h.1])
    (by linarith only [h.2])

/-- The even reflection at Section 15 has a dimensional gradient bound
in the raw Lᵖ norm, with the actual fold used by the kit on the tripled cube. -/
theorem exists_evenReflection_for_freeFill (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → ∀ (z : Vec d) (R : ℝ), 0 < R →
      ∀ g : W1pFunction (cube z R) (ENNReal.ofReal p),
        ∃ g' : W1pFunction (cube z (3 * R)) (ENNReal.ofReal p),
          EqOn g'.toFun (g.toFun ∘ foldCube z R) (cube z (3 * R)) ∧
          EqOn g'.toFun g.toFun (cube z R) ∧ EqOn g'.grad g.grad (cube z R) ∧
          eLpNorm (fun x => vecEuclideanNorm (g'.grad x)) (ENNReal.ofReal p)
              (volume.restrict (cube z (3 * R))) ≤
            ENNReal.ofReal C * eLpNorm (fun x => vecEuclideanNorm (g.grad x))
              (ENNReal.ofReal p) (volume.restrict (cube z R)) := by
  obtain ⟨C, hC, he⟩ := PoincareForms.exists_evenReflection_cube d hd
  refine ⟨C, hC, fun p hp z R hR g => ?_⟩
  obtain ⟨g', hg', hval, hgrad, _, hbound⟩ := he p hp z R hR g
  refine ⟨g', fun x hx => ?_, hval, hgrad, hbound⟩
  rw [hg', Function.comp_apply, Function.comp_apply, foldCube_eqOn_cubeFold z hR hx]

end IsotropicDrift.Foundations.DirichletCore
