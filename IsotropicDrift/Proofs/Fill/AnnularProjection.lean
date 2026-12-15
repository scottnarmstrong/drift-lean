/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Round
import IsotropicDrift.Foundations.Neumann.ScaledGradientProjection
import PDEFoundation.Sobolev.H1.Mean
import Mathlib.Tactic.Linarith

/-!
# The annular potential in the fill step

On square-integrable input, this is minus the mean-zero potential of
the weak Neumann gradient projection. Its characterization is independent
of the chosen Sobolev representative.
-/

public section

open Set MeasureTheory PDE IsotropicDrift.Foundations.Neumann
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem annulus_volume_pos (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : 0 < volume (roundAnnulus z a b) :=
  (isOpen_roundAnnulus z a b).measure_pos volume (roundAnnulus_nonempty (by omega) z ha.le hab)

private theorem annulus_volume_lt_top (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : volume (roundAnnulus z a b) < ∞ :=
  (measure_mono (roundAnnulus_subset_ball z a (ha.trans hab))).trans_lt
    (isOpenBoundedConvexDomain_euclideanBall z (ha.trans hab)).volume_lt_top

private theorem exists_annularFluxPotential (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y : Vec d → Vec d}
    (hY : GradMemLpOn (roundAnnulus z a b) 2 Y) :
    ∃ u : H1Function (roundAnnulus z a b),
      MeanZeroOn (roundAnnulus z a b) u ∧ IsWeakSolution u 0 Y := by
  obtain ⟨C, hC, h⟩ := exists_centered_poincare_on_roundAnnulus hd ha hab
  have hP (w : H1Function (roundAnnulus z a b)) :
      (∫ x in roundAnnulus z a b, (w x - integralAverage (roundAnnulus z a b) w) ^ 2) ≤
        (Real.sqrt C) ^ 2 * ∫ x in roundAnnulus z a b, vecNormSq (w.grad x) := by
    rw [Real.sq_sqrt hC]
    exact h z w
  obtain ⟨u, hu, hs, _⟩ := exists_weakSolution_of_poincare (annulus_volume_pos hd z ha hab)
    (annulus_volume_lt_top z ha hab) (Real.sqrt_nonneg C) hP MemLp.zero
    (by simp only [MeanZeroOn, Pi.zero_apply, integral_zero]) hY
  exact ⟨u, hu, hs⟩

/-- The centered annular Neumann potential of the flux `Y`. -/
noncomputable def annularFluxPotential (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y : Vec d → Vec d}
    (hY : GradMemLpOn (roundAnnulus z a b) 2 Y) : H1Function (roundAnnulus z a b) :=
  (exists_annularFluxPotential hd z ha hab hY).choose

/-- The selected potential satisfies precisely the mean-zero Neumann problem. -/
theorem annularFluxPotential_spec (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y : Vec d → Vec d}
    (hY : GradMemLpOn (roundAnnulus z a b) 2 Y) :
    MeanZeroOn (roundAnnulus z a b) (annularFluxPotential hd z ha hab hY) ∧
      IsWeakSolution (annularFluxPotential hd z ha hab hY) 0 Y :=
  (exists_annularFluxPotential hd z ha hab hY).choose_spec

/-- On the annulus the mean-zero Neumann conditions determine the potential
up to almost-everywhere equality. -/
theorem annularFluxPotential_ae_eq (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {Y : Vec d → Vec d}
    (hY : GradMemLpOn (roundAnnulus z a b) 2 Y)
    (u : H1Function (roundAnnulus z a b)) (hu : MeanZeroOn (roundAnnulus z a b) u)
    (hs : IsWeakSolution u 0 Y) :
    (annularFluxPotential hd z ha hab hY).toFun =ᵐ[volumeOn (roundAnnulus z a b)] u.toFun := by
  let A := roundAnnulus z a b
  let v := annularFluxPotential hd z ha hab hY
  obtain ⟨hv, hvsol⟩ := annularFluxPotential_spec hd z ha hab hY
  let : IsFiniteMeasure (volumeOn A) := isFiniteMeasure_restrict.mpr
    (annulus_volume_lt_top z ha hab).ne
  have havg : integralAverage A (v - u).toFun = 0 := by
    rw [integralAverage, H1Function.sub_toFun, integral_sub v.integrableOn u.integrableOn]
    change (volume A).toReal⁻¹ * ((∫ x in A, v x) - (∫ x in A, u x)) = 0
    rw [(meanZeroOn_iff_integral_eq_zero.mp hv), (meanZeroOn_iff_integral_eq_zero.mp hu),
      sub_self, mul_zero]
  have h := hvsol.ae_eq_add_const_on_roundAnnulus hd z ha hab hs
  change v.toFun =ᵐ[volumeOn A] (fun x => u x + integralAverage A (v - u).toFun) at h
  simpa only [havg, add_zero] using h

/-- The annular potential on a gradient recovers the input minus its mean.
Consequently the negative potential has the sign specified in Section 8. -/
theorem annularFluxPotential_gradient (hd : 2 ≤ d) (z : Vec d) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (w : H1Function (roundAnnulus z a b)) :
    (annularFluxPotential hd z ha hab w.gradMemL2).toFun =ᵐ[volumeOn (roundAnnulus z a b)]
      fun x => w x - integralAverage (roundAnnulus z a b) w := by
  let A := roundAnnulus z a b
  let : IsFiniteMeasure (volumeOn A) := isFiniteMeasure_restrict.mpr
    (annulus_volume_lt_top z ha hab).ne
  have hs : IsWeakSolution w.subAverage 0 w.grad := by
    refine ⟨MemLp.zero, w.gradMemL2, fun _ => ?_⟩
    simp only [H1Function.grad_subAverage, Pi.zero_apply, zero_mul, integral_zero, zero_add]
  have h := annularFluxPotential_ae_eq hd z ha hab w.gradMemL2 w.subAverage
    (w.meanZeroOn_subAverage (annulus_volume_pos hd z ha hab) (annulus_volume_lt_top z ha hab)) hs
  filter_upwards [h] with x hx
  exact hx.trans (H1Function.subAverage_apply w x)

/-- The projection onto gradients is bounded in `Lᵖ` uniformly under
translation and dilation of a fixed annular template. -/
theorem annularFluxPotential_grad_bound (hd : 2 ≤ d) {a b p : ℝ}
    (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {r : ℝ} (hr : 0 < r),
      ∀ {Y : Vec d → Vec d} (hY : GradMemLpOn (roundAnnulus z (r * a) (r * b)) 2 Y)
        (hYp : GradMemLpOn (roundAnnulus z (r * a) (r * b)) (ENNReal.ofReal p) Y),
      let v := annularFluxPotential hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) hY
      ∃ hG : GradMemLpOn (roundAnnulus z (r * a) (r * b)) (ENNReal.ofReal p) v.grad,
        ‖hG.toHilbertVectorLp‖ ≤ C * ‖hYp.toHilbertVectorLp‖ := by
  obtain ⟨C, hC, he⟩ := exists_gradient_projection_bound_on_scaled_roundAnnulus hd ha hab hp
  refine ⟨C, hC, fun z r hr Y hY hYp => ?_⟩
  exact he z hr _ (annularFluxPotential_spec hd z (mul_pos hr ha)
    (mul_lt_mul_of_pos_left hab hr) hY).2 hYp

end IsotropicDrift.Construction

end
