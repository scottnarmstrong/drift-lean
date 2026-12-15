/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.H10
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.Ch4.H10Algebra
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import IsotropicDrift.Foundations.Truncation.CompositionTrace

/-!
# Anchoring the exterior oscillation at the unit trace

Trace one places the value one in the closure of the range outside any compact
interior region. This gives the anchoring step of Section 13,
without a boundary-continuous representative.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter

namespace IsotropicDrift.Foundations.UnitCore

open RoughDrift Truncation

/-- The unit-trace value is approached by values outside any compact interior
region. This applies with the union of the closed core balls in the paper. -/
theorem exists_exterior_value_near_one {d : ℕ} (hd : 3 ≤ d)
    {W K : Set (Vec d)} (hW : IsOpen W) (hfin : volume W ≠ ⊤) (hvol : volume W ≠ 0)
    (hK : IsCompact K) (hKW : K ⊆ W) (u : H1Function W)
    (htrace : MemH10 W (fun x => u x - 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ W \ K, |u x - 1| < δ := by
  by_contra! hgap
  let : IsFiniteMeasure (volumeOn W) := isFiniteMeasure_restrict.mpr hfin
  have hLip : LipschitzWith 1 (fun t : ℝ => |t - 1|) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  obtain ⟨w, hw, _⟩ := exists_h10_comp_of_trace_one hW hfin u htrace
    (hLip.min_const δ) (by simp [hδ.le])
  let g : H1Function W := H1Function.const δ - w.toH1Function
  have hg : EqOn g.toFun 0 (W \ K) := by
    intro x hx
    change δ - w x = 0
    rw [congrFun hw x]
    change δ - min |u x - 1| δ = 0
    rw [min_eq_right (hgap x hx), sub_self]
  obtain ⟨v, hv, _⟩ := exists_h10_of_compact_inside hW hK hKW g hg
  let q := h10Sub w (h10Sub (h10Sub v v) v)
  have hq : q.toH1Function.toFun =ᵐ[volumeOn W] (H1Function.const δ : H1Function W).toFun := by
    filter_upwards [ae_restrict_mem (μ := volume) hW.measurableSet] with x hx
    change w x - (v x - v x - v x) = δ
    have hvx : v x = δ - w x := hv hx
    rw [hvx]
    ring
  have hga := grad_ae_eq_of_ae_eq hW q.toH1Function _ hq
  have hn : ‖q.gradMemL2.toHilbertVectorLp‖ = 0 := by
    apply sq_eq_zero_iff.mp
    rw [← setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp q.gradMemL2]
    apply integral_eq_zero_of_ae
    filter_upwards [hga] with x hx
    change q.grad x = 0 at hx
    simp [hx, vecNormSq, vecDot]
  have hfalse : ∀ᵐ _x ∂volumeOn W, False := by
    filter_upwards [hq, ae_eq_zero_of_grad_norm_zero hd q hn] with x hx hy
    exact hδ.ne' (hx.symm.trans hy)
  have hz : volumeOn W (univ : Set (Vec d)) = 0 := by
    simpa only [ae_iff, not_false_eq_true, ofPred_true] using hfalse
  exact hvol (by simpa only [volumeOn, Measure.restrict_apply_univ] using hz)

end IsotropicDrift.Foundations.UnitCore
