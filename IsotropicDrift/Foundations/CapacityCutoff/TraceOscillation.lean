/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Truncation.CompositionTrace
import IsotropicDrift.Foundations.CapacityCutoff.PositiveShift
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import IsotropicDrift.Foundations.SobolevAdapt.Truncation

/-! # Anchoring logarithmic oscillation by a zero-trace condition

For the ball with no holes, the bound in multiplicative truncation (ii)(b)
controls the oscillation of the logarithm of the trace-one normalization.
Trace one places (1) in the closure of the values, even without continuity
on the boundary of the ball.
-/

public section

namespace IsotropicDrift.Foundations.CapacityCutoff

open Set MeasureTheory PDE PDE.Ch4Infra RoughDrift

private theorem exists_value_near_one {d : ℕ} (hd : 3 ≤ d) {B : Set (Vec d)}
    (hB : IsOpen B) (hfin : volume B ≠ ⊤) (hvol : volume B ≠ 0)
    (h : H1Function B) (htrace : MemH10 B (fun x => h x - 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ B, |h x - 1| < δ := by
  by_contra! hgap
  have hLip : LipschitzWith 1 (fun t : ℝ => |t - 1|) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  obtain ⟨w, hw, _⟩ := Truncation.exists_h10_comp_of_trace_one hB hfin h htrace
    (hLip.min_const δ) (by simp [hδ.le])
  have heq : ∀ᵐ x ∂volumeOn B, w.toH1Function.toFun x = δ := by
    filter_upwards [ae_restrict_mem (μ := volume) hB.measurableSet] with x hx
    exact (congrFun hw x).trans (min_eq_right (hgap x hx))
  have hg : ∀ᵐ x ∂volumeOn B, w.toH1Function.grad x = 0 := by
    filter_upwards [heq, SobolevAdapt.grad_ae_zero_on_level_set hB w.toH1Function δ] with x hx hy
    exact hy hx
  have hn : ‖w.toH1Function.gradMemL2.toHilbertVectorLp‖ = 0 := by
    apply sq_eq_zero_iff.mp
    rw [← setIntegral_vecNormSq_eq_sq_norm_toHilbertVectorLp w.toH1Function.gradMemL2]
    calc
      _ = ∫ _x in B, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        rw [hx]
        simp [vecNormSq, vecDot]
      _ = 0 := integral_zero _ _
  have hfalse : ∀ᵐ _x ∂volumeOn B, False := by
    filter_upwards [heq, ae_eq_zero_of_grad_norm_zero hd w hn] with x hx hy
    exact hδ.ne' (hx.symm.trans hy)
  have hz : volumeOn B (univ : Set (Vec d)) = 0 := by simpa only [ae_iff, not_false_eq_true, ofPred_true] using hfalse
  exact hvol (by simpa only [volumeOn, Measure.restrict_apply_univ] using hz)

/-- In the trace-one alternative with no holes, uniform oscillation bounds
for the normalized shifts imply positivity and the absolute logarithmic bound. -/
theorem ae_log_abs_le_of_trace_one_shift_oscillation {d : ℕ} (hd : 3 ≤ d)
    {B : Set (Vec d)} (hB : IsOpen B) (hfin : volume B ≠ ⊤) (hvol : volume B ≠ 0)
    (h : H1Function B) (htrace : MemH10 B (fun x => h x - 1))
    (h₀ : ∀ᵐ x ∂volumeOn B, 0 ≤ h x) {X : ℝ}
    (hshift : ∀ ε : ℝ, 0 < ε →
      let V := (fun t : ℝ => Real.log ((t + ε) / (1 + ε))) '' (h.toFun '' B)
      BddBelow V ∧ BddAbove V ∧ sSup V - sInf V ≤ X) :
    ∀ᵐ x ∂volumeOn B, 0 < h x ∧ |Real.log (h x)| ≤ X := by
  apply ae_log_abs_le_of_normalized_shifts h₀
  intro ε hε
  let F (t : ℝ) := Real.log ((t + ε) / (1 + ε))
  obtain ⟨hbelow, habove, hosc⟩ := hshift ε hε
  have hden : 1 + ε ≠ 0 := (add_pos zero_lt_one hε).ne'
  have hF : F 1 = 0 := by dsimp [F]; rw [div_self hden, Real.log_one]
  have hcont : ContinuousAt F 1 := by
    apply ContinuousAt.log
    · exact (continuous_id.add continuous_const).div_const _ |>.continuousAt
    · exact div_ne_zero hden hden
  apply ae_restrict_of_forall_mem hB.measurableSet
  intro x hx
  change |F (h x)| ≤ X
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont η hη
  obtain ⟨y, hy, hyδ⟩ := exists_value_near_one hd hB hfin hvol h htrace hδ
  have hyη := hclose (x := h y) (by simpa only [Real.dist_eq] using hyδ)
  rw [Real.dist_eq, hF, sub_zero] at hyη
  have hxm : F (h x) ∈ F '' (h.toFun '' B) := ⟨h x, ⟨x, hx, rfl⟩, rfl⟩
  have hym : F (h y) ∈ F '' (h.toFun '' B) := ⟨h y, ⟨y, hy, rfl⟩, rfl⟩
  have hx1 := le_csSup habove hxm
  have hx2 := csInf_le hbelow hxm
  have hy1 := le_csSup habove hym
  have hy2 := csInf_le hbelow hym
  rcases abs_lt.mp hyη with ⟨hyl, hyu⟩
  exact abs_le.mpr ⟨by linarith only [hx2, hy1, hyl, hosc],
    by linarith only [hx1, hy2, hyu, hosc]⟩

end IsotropicDrift.Foundations.CapacityCutoff
