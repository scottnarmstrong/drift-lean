/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.OrthantShell
public import IsotropicDrift.Foundations.Poincare.ConnectedW1p

/-!
# Sobolev gain on the straightened shell

The local scalar-to-flux scale corresponds to a subcritical
Sobolev exponent on the orthant shell. The dimension fixes all choices
of faces.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

/-- A subcritical Sobolev–Poincaré constant uniform over the orthant faces. -/
theorem exists_uniform_sobolev_poincare_on_orthantShell (hd : 2 ≤ d) {q s : ℝ}
    (hq : 1 < q) (hs : 1 < s) (hsd : s < d) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (I : Finset (Fin d)) (u : W1pFunction (orthantShell I q) (ENNReal.ofReal s)),
      ∃ c : ℝ, eLpNormOn (orthantShell I q) (ENNReal.ofReal (sobolevConjugate d s))
        (fun x => u x - c) ≤ C * euclideanFieldELpNormOn (orthantShell I q) (ENNReal.ofReal s) u.grad := by
  classical
  have hex (I : Finset (Fin d)) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ u : W1pFunction (orthantShell I q) (ENNReal.ofReal s),
      ∃ c : ℝ, eLpNormOn (orthantShell I q) (ENNReal.ofReal (sobolevConjugate d s))
        (fun x => u x - c) ≤ C * euclideanFieldELpNormOn (orthantShell I q) (ENNReal.ofReal s) u.grad := by
    obtain ⟨ι, _, A, B, hcov, hA, hB, hseg⟩ := exists_segment_cover_orthantShell I hq
    have hW := isOpen_orthantShell I q
    have hfin : volume (orthantShell I q) < ∞ :=
      (measure_mono inter_subset_left).trans_lt
        (volume_roundAnnulus_lt_top (0 : Vec d) 1 (zero_lt_one.trans hq).le)
    refine exists_sobolev_poincare_w1p_of_segment_cover hd hs hsd hW
      (isPreconnected_orthantShell hd I hq)
      (hW.measure_pos volume (orthantShell_nonempty (by omega) I hq)) hfin
      A B hcov (fun i => (hA i).1) (fun i => (hA i).2)
      (fun i => ?_) (fun i => ?_) (fun i => ?_) hseg (D := 2 * q) (by positivity) ?_
    · obtain ⟨z, r, _, he, _⟩ := hB i
      rw [he]
      exact (isOpen_euclideanBall z r).measurableSet
    · obtain ⟨z, r, hr, he, _⟩ := hB i
      rw [he]
      exact volume_euclideanBall_pos z hr
    · obtain ⟨_, _, _, _, hh⟩ := hB i
      exact hh
    · intro x hx y hy
      exact hasEuclideanDiameterLE_euclideanBall (0 : Vec d) (zero_lt_one.trans hq)
        hy.1.1 hx.1.1
  choose C hC h using hex
  refine ⟨∑ I, C I, ENNReal.sum_ne_top.mpr fun I _ => hC I, fun I u => ?_⟩
  obtain ⟨c, hc⟩ := h I u
  exact ⟨c, hc.trans (mul_le_mul_left (Finset.single_le_sum (fun _ _ => bot_le)
    (Finset.mem_univ I)) _)⟩

end IsotropicDrift.Foundations.Poincare
