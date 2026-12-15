/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.CurrentWeight
import IsotropicDrift.Proofs.UpdateWeights.CurrentIdentify
import IsotropicDrift.Proofs.UpdateWeights.CurrentBound

/-!
# The cell weights of a smooth current, by the formula `currentWeight` (Section 11)

For a zero-data Dirichlet solution `(w, Dw)` of `-Δw = ∇·𝐕` on `B_{6S}(z)`, `𝐕 = S Φ_S(x - ·) e_i`,
the average of `𝐕 + Dw` over a set `Q ⊆ B_{6S}(z)` is the vector with components
`currentWeight Φ S z Q True i x j` (`currentWeight` is defined from the explicit Green potential).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations Foundations.NewtonGreen Foundations.NewtonForms

variable {d : ℕ} {Φ : Vec d → ℝ}

/-- The average of `𝐕 + Dw` over `Q ⊆ B_{6S}(z)` is given by `currentWeight`. -/
theorem newres_avg_current_eq (hΦ : MollifierSpec Φ) (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    (z : Vec d) (i : Fin d) {x : Vec d} (hx : x ∈ euclideanClosedBall z (2 * S))
    {w : Vec d → ℝ} {Dw : Vec d → Vec d}
    (hsol : IsDirichletSolution (eBall z (6 * S)) (fun _ => 1) (currentTest Φ S i x)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw)
    {Q : Set (Vec d)} (hQB : Q ⊆ euclideanBall z (6 * S)) :
    (⨍ y in Q, (currentTest Φ S i x y + Dw y)) =
      fun j => currentWeight Φ S z Q True i x j := by
  rw [eBall_eq_euclideanBall (by positivity)] at hsol
  have hfin : IsFiniteMeasure (volume.restrict (euclideanBall z (6 * S))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (volume_euclideanBall_ne_top _ (by positivity)).lt_top⟩
  have hae := currentField_ae_eq_of_isDirichletSolution hΦ hd hS z i hx hsol
  obtain ⟨-, -, -, -, hDw, -, -, -⟩ := hsol
  have hVL2 := memVectorL2_currentTest hΦ hS i x (euclideanBall z (6 * S))
  have hint (j : Fin d) : IntegrableOn (fun y => (currentTest Φ S i x y + Dw y) j) Q := by
    have h1 : IntegrableOn (fun y => currentTest Φ S i x y j) (euclideanBall z (6 * S)) :=
      (hVL2 j).integrable one_le_two
    have h2 : IntegrableOn (fun y => Dw y j) (euclideanBall z (6 * S)) :=
      (hDw j).integrable one_le_two
    exact (h1.add h2).mono_set hQB
  funext j
  rw [average_apply_eq_integralAverage hint]
  simp only [currentWeight, ite_true]
  unfold integralAverage
  congr 1
  refine integral_congr_ae ?_
  have := ae_restrict_of_ae_restrict_of_subset hQB hae
  filter_upwards [this] with y hy
  rw [hy]

end IsotropicDrift.Construction

end
