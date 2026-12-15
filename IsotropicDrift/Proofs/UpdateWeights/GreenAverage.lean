/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.GreenFormula
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Foundations.NewtonGreen.LocalBounds

/-!
# Component averages of `greenGrad`

Section 11. The vector cell average `⨍_Q greenGrad c R x y dy` has components
`integralAverage Q (ballGreenDeriv c R j · x)`, for a measurable cell `Q ⊆ B_R(c)` and a pole `x`
in `B_{(7/10) R}(c)`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE Foundations.NewtonGreen

variable {d : ℕ}

/-- The component of a vector average is the average of the component. -/
theorem average_apply_eq_integralAverage {Q : Set (Vec d)} {F : Vec d → Vec d}
    (hF : ∀ j, IntegrableOn (fun y => F y j) Q) (j : Fin d) :
    (⨍ y in Q, F y) j = integralAverage Q (fun y => F y j) := by
  rw [setAverage_eq, integralAverage]
  have hint : ∀ i, Integrable (fun y => F y i) (volume.restrict Q) := hF
  rw [Pi.smul_apply, eval_integral hint j, measureReal_def, smul_eq_mul]

/-- `greenGrad` is a.e. equal to `ballGreenDeriv` on a cell inside the ball. -/
theorem greenGrad_ae_eq {c x : Vec d} {R : ℝ} (hd : 3 ≤ d) (hR : 0 < R)
    (hx : x ∈ euclideanBall c R) {Q : Set (Vec d)} (hQm : MeasurableSet Q)
    (hQ : Q ⊆ euclideanBall c R) (j : Fin d) :
    (fun y => greenGrad c R x y j) =ᵐ[volume.restrict Q] fun y => ballGreenDeriv c R j y x := by
  have : NeZero d := ⟨by omega⟩
  have hne : ∀ᵐ y ∂(volume : Measure (Vec d)), y ≠ x := by
    have := (Set.countable_singleton x).ae_notMem (volume : Measure (Vec d))
    filter_upwards [this] with y hy
    exact fun h => hy (by simp [h])
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem hQm] with y hy hyQ
  exact greenGrad_apply_eq hd hR hx (hQ hyQ) hy j

/-- Integrability of the components of `greenGrad` on a cell. -/
theorem integrableOn_greenGrad {c x : Vec d} {R : ℝ} (hd : 3 ≤ d) (hR : 0 < R)
    (hx : x ∈ euclideanClosedBall c (7 / 10 * R)) {Q : Set (Vec d)} (hQm : MeasurableSet Q)
    (hQ : Q ⊆ euclideanBall c R) (j : Fin d) :
    IntegrableOn (fun y => greenGrad c R x y j) Q := by
  obtain ⟨K, -, hK⟩ := integral_abs_ballGreenDeriv_le (d := d) (by omega)
    (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num : (7 / 10 : ℝ) < 1)
  have hxb : x ∈ euclideanBall c R := by
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hR]
    have := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hx
    linarith
  exact ((hK c x hR hx j).1.mono_set hQ).congr_fun_ae (greenGrad_ae_eq hd hR hxb hQm hQ j).symm

/-- The components of the cell average of `greenGrad`. -/
theorem average_greenGrad_apply {c x : Vec d} {R : ℝ} (hd : 3 ≤ d) (hR : 0 < R)
    (hx : x ∈ euclideanClosedBall c (7 / 10 * R)) {Q : Set (Vec d)} (hQm : MeasurableSet Q)
    (hQ : Q ⊆ euclideanBall c R) (j : Fin d) :
    (⨍ y in Q, greenGrad c R x y) j = integralAverage Q (fun y => ballGreenDeriv c R j y x) := by
  have hxb : x ∈ euclideanBall c R := by
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hR]
    have := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mp hx
    linarith
  rw [average_apply_eq_integralAverage (integrableOn_greenGrad hd hR hx hQm hQ)]
  unfold integralAverage
  rw [integral_congr_ae (greenGrad_ae_eq hd hR hxb hQm hQ j)]

end IsotropicDrift.Construction

end
