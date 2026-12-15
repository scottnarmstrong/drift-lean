/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.InstallI.Group
import IsotropicDrift.Proofs.UpdateSteps.Sobolev
import IsotropicDrift.Foundations.SobolevAdapt.Truncation
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
import IsotropicDrift.Foundations.RunObligations.InstallFactors

/-!
# The residual off the repair balls (Section 13, Proposition `p.install`(i))

The installed pair equals the updated pair off the repair balls, and so does its weak gradient
a.e. there: a `W^{1,2d}_loc` function has zero gradient a.e. on its zero set. Hence the residual
there is `e'_t`.
-/

public section

namespace IsotropicDrift.Construction

open PDE MeasureTheory Filter Set IsotropicDrift.Foundations
open scoped ENNReal

variable {d : ℕ}

/-- The weak gradient of a `W^{1,2d}_loc(ℝ^d)` function vanishes a.e. on its zero set. -/
theorem LocSob.grad_ae_zero_of_zero (hd : 3 ≤ d) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (h : LocSob univ f Df) : ∀ᵐ x ∂(volume : Measure (Vec d)), f x = 0 → Df x = 0 := by
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * d) := by
    have hr : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hr])
  have hball (m : ℕ) : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Vec d) m)), f x = 0 → Df x = 0 := by
    have hU : IsOpen (Metric.ball (0 : Vec d) m) := Metric.isOpen_ball
    have hUc : IsCompact (closure (Metric.ball (0 : Vec d) m)) :=
      (isCompact_closedBall (0 : Vec d) m).of_isClosed_subset isClosed_closure
        (Metric.closure_ball_subset_closedBall)
    obtain ⟨v, hv, hdv⟩ := exists_w1pFunction_on_compact_subdomain hU hUc (subset_univ _)
      h.1 h.2.1 h.2.2
    have hfin : volume (Metric.ball (0 : Vec d) m) ≠ ⊤ :=
      (measure_mono subset_closure |>.trans_lt hUc.measure_lt_top).ne
    have hz := SobolevAdapt.grad_ae_zero_on_level_set hU (SobolevAdapt.w1pToH1 hfin hp2 v) 0
    filter_upwards [hz] with x hx hfx
    have := hx (by simpa only [SobolevAdapt.w1pToH1, hv] using hfx)
    simpa only [SobolevAdapt.w1pToH1, hdv] using this
  have hcover : (⋃ m : ℕ, Metric.ball (0 : Vec d) m) = univ := Metric.iUnion_ball_nat 0
  have h2 : ∀ᵐ x ∂(volume.restrict (⋃ m : ℕ, Metric.ball (0 : Vec d) m)), f x = 0 → Df x = 0 :=
    ae_restrict_iUnion_iff _ _ |>.mpr hball
  rwa [hcover, Measure.restrict_univ] at h2

/-- Off the repair balls the residual of the installed pair is `e'_t` (Section 13). -/
theorem RepairCtx.residual_off_balls (hd : 3 ≤ d) (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (hUpd : (c.upd n).IsRepresentative) {next : FieldPair d} (hnext : next.IsRepresentative)
    (w : GroupBall d → InstallWitness d)
    (hρ : next.rho =ᵐ[volume] fun x => c.gAll n w x * (c.upd n).rho x)
    (hh : next.h =ᵐ[volume] fun x => c.gAll n w x • (c.upd n).h x + c.hAddAll kit n w x) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
      gaugedDrift c.ω.a (c.ω.b (c.p.S.m (n + 1))) next.rho next.drho next.dh x = c.eNew n x := by
  obtain ⟨hρ'W, hh'W⟩ := hUpd.isW1pLocWithGrad
  obtain ⟨hnρW, hnhW⟩ := hnext.isW1pLocWithGrad
  have hU : IsOpen (univ : Set (Vec d)) := isOpen_univ
  have h0 := LocSob.grad_ae_zero_of_zero hd
    ((LocSob.of_univ hU hnρW).sub hd hU (LocSob.of_univ hU hρ'W))
  have hij : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i j, next.h x i j - (c.upd n).h x i j = 0 →
      (fun k => next.dh i j x k - (c.upd n).dh i j x k) = 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    exact LocSob.grad_ae_zero_of_zero hd
      ((LocSob.of_univ hU (hnhW i j)).sub hd hU (LocSob.of_univ hU (hh'W i j)))
  filter_upwards [h0, hij, hρ, hh] with x h0x hijx hρx hhx hoff
  obtain ⟨hg1, hg0⟩ := c.installFactors_off_repairBalls kit n w hoff
  have hr : next.rho x = (c.upd n).rho x := by rw [hρx, hg1, one_mul]
  have hm : next.h x = (c.upd n).h x := by
    rw [show next.h x = (c.gAll n w x • (c.upd n).h x + c.hAddAll kit n w x) from hhx,
      hg1, hg0, one_smul, add_zero]
  have e1 : next.drho x = (c.upd n).drho x := by
    have := h0x (by rw [hr, sub_self])
    funext i
    exact sub_eq_zero.mp (congrFun this i)
  have e2 : ∀ i j, next.dh i j x = (c.upd n).dh i j x := by
    intro i j
    have := hijx i j (by rw [hm, sub_self])
    funext k
    exact sub_eq_zero.mp (congrFun this k)
  change _ = gaugedDrift c.ω.a (c.ω.b (c.p.S.m (n + 1))) (c.upd n).rho (c.upd n).drho (c.upd n).dh x
  funext j
  simp only [gaugedDrift, hr, e1, e2]

end IsotropicDrift.Construction

end
