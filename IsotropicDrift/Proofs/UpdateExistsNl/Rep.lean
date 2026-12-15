/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.NlW1
import IsotropicDrift.Foundations.Gauge.Representative

/-!
# Continuous representatives of the pairs of the generation loop

A locally bounded function with weak gradient in `L^{2d}_loc` has a continuous representative
(Morrey, `2d > d`), componentwise for matrix fields. The pairs of the generation loop, to which
`l.patch`(b) is applied, are these representatives (Section 3, Section 6).
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

/-- A function of the class `NlW1` has a continuous representative of the same class. -/
theorem nlx_continuous_rep (hd : 3 ≤ d) {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : NlW1 u Du) :
    ∃ v : Vec d → ℝ, Continuous v ∧ v =ᵐ[volume] u ∧ NlW1 v Du := by
  have hp : ENNReal.ofReal (2 * d : ℝ) = ((2 * d : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hW : W1pLoc (univ : Set (Vec d)) (ENNReal.ofReal (2 * d : ℝ)) u := by
    rw [hp]
    intro V hVo hVc _
    have hfin : IsFiniteMeasure (volume.restrict (closure V)) :=
      isFiniteMeasure_restrict.mpr hVc.measure_lt_top.ne
    have hv : MemLp u (2 * d : ℕ) (volume.restrict V) := by
      have h : MemLp u ∞ (volume.restrict (closure V)) :=
        hu.1.2 (closure V) hVc (subset_univ _)
      exact (h.mono_exponent le_top).mono_measure (Measure.restrict_mono_set _ subset_closure)
    have hg (i : Fin d) : MemLp (fun x => Du x i) (2 * d : ℕ) (volume.restrict V) := by
      have h : MemLp (fun x => Du x i) (2 * d : ℕ) (volume.restrict (closure V)) :=
        hu.2 i (closure V) hVc (subset_univ _)
      exact h.mono_measure (Measure.restrict_mono_set _ subset_closure)
    exact ⟨⟨u, Du, hv, hg, hu.1.1.2.2.restrict hVo (subset_univ _)⟩, Filter.EventuallyEq.rfl⟩
  have hlt : (d : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    linarith only [this]
  obtain ⟨v, hv, hvc⟩ := exists_continuousOn_of_w1pLoc (by omega : 2 ≤ d) isOpen_univ hlt hW
  have hv' : v =ᵐ[volume] u := by
    rwa [show volumeOn (univ : Set (Vec d)) = volume from Measure.restrict_univ] at hv
  exact ⟨v, continuousOn_univ.mp hvc, hv', hu.congr_ae hv'.symm⟩

/-- A matrix field with entries of the class `NlW1` has a continuous representative with the same
gradients. -/
theorem nlx_continuous_rep_mat (hd : 3 ≤ d) {h : Vec d → Mat d}
    {Dh : Fin d → Fin d → Vec d → Vec d} (hh : ∀ i j, NlW1 (fun x => h x i j) (Dh i j)) :
    ∃ h' : Vec d → Mat d, Continuous h' ∧ h' =ᵐ[volume] h ∧
      ∀ i j, NlW1 (fun x => h' x i j) (Dh i j) := by
  have H (i j : Fin d) := nlx_continuous_rep hd (hh i j)
  choose v hv hae hw using H
  refine ⟨fun x => Matrix.of fun i j => v i j x, ?_, ?_, fun i j => hw i j⟩
  · exact continuous_matrix fun i j => hv i j
  · filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hae i j] with x hx
    ext i j
    exact hx i j

end IsotropicDrift.Construction

end
