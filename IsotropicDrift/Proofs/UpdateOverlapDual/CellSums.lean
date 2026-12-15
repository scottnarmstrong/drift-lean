/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapDual.GreenSide
public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Proofs.UpdateWeights.GreenAverage

/-!
# The sums over cells for the two centres

Section 11: by `e.upd.vector` and `e.upd.compare` for both centres,
`⨍_{V₂} φ u = -σ⁻¹ ⨍_{V₂} φ(x) Σ_W a_W(x)·Y_W dx + O(·)`, with the Green-difference weights.
Here is the algebra: the difference of the two cell sums `Σ_{W∈𝒮_{z'}} p_W·Y_W` and
`Σ_{W∈𝒮_{z₀}} p_W·Y_W`, with `p_W = ⨍_{3W/2} F`, is `σ⁻¹ ⨍_{V₂} φ(x) G(x) dx`,
`G(x) = Σ_W a_W(x)·Y_W` (`cell_sum_diff`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction PDE IsotropicDrift.Foundations.NewtonGreen
  IsotropicDrift.Foundations.NewtonForms

variable {d : ℕ}

/-- The average of `φ ·(1_{s'} a' - 1_{s₀} a₀)` is the difference of the averages of the
selected terms. -/
theorem integralAverage_selected_diff {V : Set (Vec d)} {φ a' a₀ : Vec d → ℝ} {s' s₀ : Prop}
    [Decidable s'] [Decidable s₀]
    (h' : s' → IntegrableOn (fun x => φ x * a' x) V)
    (h₀ : s₀ → IntegrableOn (fun x => φ x * a₀ x) V) :
    integralAverage V (fun x => φ x * ((if s' then a' x else 0) - (if s₀ then a₀ x else 0))) =
      (if s' then integralAverage V (fun x => φ x * a' x) else 0) -
        (if s₀ then integralAverage V (fun x => φ x * a₀ x) else 0) := by
  unfold integralAverage
  by_cases hs' : s'
  · by_cases hs₀ : s₀
    · simp only [hs', hs₀, ite_true, mul_sub]
      rw [integral_sub (h' hs') (h₀ hs₀), mul_sub]
    · simp [hs', hs₀]
  · by_cases hs₀ : s₀
    · simp [hs', hs₀, integral_neg]
    · simp [hs', hs₀]

/-- Linearity of the average over a finite sum of integrable functions. -/
theorem integralAverage_finsetSum {ι : Type*} (s : Finset ι) {V : Set (Vec d)}
    {f : ι → Vec d → ℝ} (h : ∀ j ∈ s, IntegrableOn (f j) V) :
    integralAverage V (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, integralAverage V (f j) := by
  unfold integralAverage
  rw [integral_finsetSum _ h, Finset.mul_sum]

/-- Constants come out of the average. -/
theorem integralAverage_const_mul {V : Set (Vec d)} (c : ℝ) (f : Vec d → ℝ) :
    integralAverage V (fun x => c * f x) = c * integralAverage V f := by
  unfold integralAverage
  rw [integral_const_mul]; ring

/-- The pairing of the average of a field with a vector is the sum of the averages of the
components. -/
theorem vecDot_average_eq {Q : Set (Vec d)} {F : Vec d → Vec d}
    (hF : ∀ j, IntegrableOn (fun y => F y j) Q) (Y : Vec d) :
    vecDot (⨍ y in Q, F y) Y = ∑ i, integralAverage Q (fun y => F y i) * Y i := by
  unfold vecDot
  exact Finset.sum_congr rfl fun i _ => by rw [average_apply_eq_integralAverage hF i]

end IsotropicDrift.UpdateOverlapDual

end
