/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapDual.CellSums

/-!
# The difference of the cell sums of the two centres

Section 11. With `p_W = ⨍_{3W/2} F` and `F = ∇Ψ̄` the field of the test pair of
`MassTestPair`, `Σ_{W∈𝒮_{z'}} p_W·Y_W - Σ_{W∈𝒮_{z₀}} p_W·Y_W = σ⁻¹ ⨍_{V₂} φ(x) G(x) dx` with
`G(x) = Σ_W a_W(x)·Y_W` the Green-difference weights (`cell_sum_diff`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction PDE IsotropicDrift.Foundations.NewtonGreen
  IsotropicDrift.Foundations.NewtonForms

variable {d : ℕ}

open Classical in
/-- **The difference of the cell sums** (Section 11). -/
theorem cell_sum_diff (hd : 3 ≤ d) (p : ConstructionParams d) (n ν : ℕ) (z z₀ z' : Fin d → ℤ)
    {σ : ℝ} (hS : 0 < substepScale p n (ν + 1)) (hH : 0 < p.rShifted (n + 1))
    (hz : vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤
      21 / 10 * substepScale p n (ν + 1))
    {φ : Vec d → ℝ}
    (hφ : IntegrableOn φ (euclideanBall (latticePoint z₀) (2 * substepScale p n (ν + 1))))
    (Y : (Fin d → ℤ) → Vec d) (T : Finset (Fin d → ℤ))
    (hT : ∀ k, inSelector p n ν (latticePoint z') (cellCenter p n z k) ∨
      inSelector p n ν (latticePoint z₀) (cellCenter p n z k) → k ∈ T)
    (F' F₀ : Vec d → Vec d)
    (hF' : ∀ {Q : Set (Vec d)}, Q ⊆ euclideanBall (latticePoint z') (6 * substepScale p n (ν + 1)) →
      ∀ i, integralAverage Q (fun y => F' y i) = σ⁻¹ *
        integralAverage (euclideanBall (latticePoint z₀) (2 * substepScale p n (ν + 1)))
          (fun x => φ x * greenCellWeight (latticePoint z') (6 * substepScale p n (ν + 1)) Q i x))
    (hF₀ : ∀ {Q : Set (Vec d)}, Q ⊆ euclideanBall (latticePoint z₀) (6 * substepScale p n (ν + 1)) →
      ∀ i, integralAverage Q (fun y => F₀ y i) = σ⁻¹ *
        integralAverage (euclideanBall (latticePoint z₀) (2 * substepScale p n (ν + 1)))
          (fun x => φ x * greenCellWeight (latticePoint z₀) (6 * substepScale p n (ν + 1)) Q i x))
    (hFi' : ∀ k, inSelector p n ν (latticePoint z') (cellCenter p n z k) → ∀ j,
      IntegrableOn (fun y => F' y j) (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))))
    (hFi₀ : ∀ k, inSelector p n ν (latticePoint z₀) (cellCenter p n z k) → ∀ j,
      IntegrableOn (fun y => F₀ y j) (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))) :
    (∑ᶠ k, if inSelector p n ν (latticePoint z') (cellCenter p n z k) then
        vecDot (testPW p n (cellCenter p n z k) F') (Y k) else 0) -
      (∑ᶠ k, if inSelector p n ν (latticePoint z₀) (cellCenter p n z k) then
        vecDot (testPW p n (cellCenter p n z k) F₀) (Y k) else 0) =
    σ⁻¹ * integralAverage (euclideanBall (latticePoint z₀) (2 * substepScale p n (ν + 1)))
      (fun x => φ x * ∑ᶠ k, vecDot (greenWeightFormula p n ν z z₀ z' k x) (Y k)) := by
  classical
  set S := substepScale p n (ν + 1) with hSdef
  set H := p.rShifted (n + 1) with hHdef
  set V2 := euclideanBall (latticePoint z₀) (2 * S) with hV2
  have hVm : MeasurableSet V2 := measurableSet_euclideanBall _ _
  have hV2c : ∀ x ∈ V2, x ∈ euclideanClosedBall (latticePoint z₀) (2 * S) :=
    fun x hx => euclideanBall_subset_euclideanClosedBall _ _ hx
  let s' : (Fin d → ℤ) → Prop := fun k => inSelector p n ν (latticePoint z') (cellCenter p n z k)
  let s₀ : (Fin d → ℤ) → Prop := fun k => inSelector p n ν (latticePoint z₀) (cellCenter p n z k)
  let Q : (Fin d → ℤ) → Set (Vec d) := fun k => cube (cellCenter p n z k) (1.5 * H)
  have hQ' : ∀ k, s' k → Q k ⊆ euclideanBall (latticePoint z') (6 * S) := fun k hk =>
    cube_subset_euclideanBall hS hH.le hk
  have hQ₀ : ∀ k, s₀ k → Q k ⊆ euclideanBall (latticePoint z₀) (6 * S) := fun k hk =>
    cube_subset_euclideanBall hS hH.le hk
  have hV2sub' : V2 ⊆ euclideanBall (latticePoint z') (7 / 10 * (6 * S)) := by
    intro y hy
    have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hy
    refine (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr ?_
    have htri := vecEuclideanNorm_add_le (y - latticePoint z₀) (-(latticePoint z' - latticePoint z₀))
    rw [vecEuclideanNorm_neg, show y - latticePoint z₀ + -(latticePoint z' - latticePoint z₀) =
      y - latticePoint z' by abel] at htri
    linarith
  have hV2sub₀ : V2 ⊆ euclideanBall (latticePoint z₀) (7 / 10 * (6 * S)) := by
    intro y hy
    have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hy
    exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr (by linarith)
  -- the integrable weighted test functions
  have hI' : ∀ k, s' k → ∀ i, IntegrableOn
      (fun x => φ x * greenCellWeight (latticePoint z') (6 * S) (Q k) i x) V2 := fun k hk i =>
    integrableOn_phi_mul_greenCellWeight hd (by positivity) hV2sub' (hQ' k hk) hφ hVm i
  have hI₀ : ∀ k, s₀ k → ∀ i, IntegrableOn
      (fun x => φ x * greenCellWeight (latticePoint z₀) (6 * S) (Q k) i x) V2 := fun k hk i =>
    integrableOn_phi_mul_greenCellWeight hd (by positivity) hV2sub₀ (hQ₀ k hk) hφ hVm i
  -- the weights of one cell
  let W : (Fin d → ℤ) → Fin d → Vec d → ℝ := fun k i x =>
    (if s' k then greenCellWeight (latticePoint z') (6 * S) (Q k) i x else 0) -
      (if s₀ k then greenCellWeight (latticePoint z₀) (6 * S) (Q k) i x else 0)
  have hWint : ∀ k i, IntegrableOn (fun x => φ x * W k i x) V2 := by
    intro k i
    have e : (fun x => φ x * W k i x) = fun x =>
        (if s' k then φ x * greenCellWeight (latticePoint z') (6 * S) (Q k) i x else 0) -
          (if s₀ k then φ x * greenCellWeight (latticePoint z₀) (6 * S) (Q k) i x else 0) := by
      funext x
      by_cases h1 : s' k <;> by_cases h2 : s₀ k <;> simp [W, h1, h2, mul_sub]
    rw [e]
    refine IntegrableOn.sub ?_ ?_
    · by_cases h1 : s' k
      · simpa [h1] using hI' k h1 i
      · simp [h1]
    · by_cases h1 : s₀ k
      · simpa [h1] using hI₀ k h1 i
      · simp [h1]
  have hWavg : ∀ k i, integralAverage V2 (fun x => φ x * W k i x) =
      (if s' k then integralAverage V2 (fun x => φ x * greenCellWeight (latticePoint z') (6 * S) (Q k) i x) else 0) -
      (if s₀ k then integralAverage V2 (fun x => φ x * greenCellWeight (latticePoint z₀) (6 * S) (Q k) i x) else 0) :=
    fun k i => integralAverage_selected_diff (hI' k · i) (hI₀ k · i)
  -- the vector weights are the `W`
  have hform : ∀ x ∈ V2, ∀ k, vecDot (greenWeightFormula p n ν z z₀ z' k x) (Y k) =
      ∑ i, W k i x * Y k i := by
    intro x hx k
    unfold vecDot
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold greenWeightFormula
    rw [greenCellDiff_apply hd hS hH _ _ _ hz (hV2c x hx) i]
    rfl
  -- the finite sums
  have hsupp' : (Function.support fun k => if s' k then
      vecDot (testPW p n (cellCenter p n z k) F') (Y k) else 0) ⊆ ↑T := fun k hk => by
    refine Finset.mem_coe.mpr (hT k (Or.inl ?_))
    by_contra h
    exact hk (ite_eq_right_iff.mpr fun h' => absurd h' h)
  have hsupp₀ : (Function.support fun k => if s₀ k then
      vecDot (testPW p n (cellCenter p n z k) F₀) (Y k) else 0) ⊆ ↑T := fun k hk => by
    refine Finset.mem_coe.mpr (hT k (Or.inr ?_))
    by_contra h
    exact hk (ite_eq_right_iff.mpr fun h' => absurd h' h)
  have hsuppG : ∀ x, (Function.support fun k =>
      vecDot (greenWeightFormula p n ν z z₀ z' k x) (Y k)) ⊆ ↑T := fun x k hk => by
    refine Finset.mem_coe.mpr (hT k ?_)
    by_contra h
    rw [not_or] at h
    apply hk
    have : greenWeightFormula p n ν z z₀ z' k x = 0 := by
      unfold greenWeightFormula greenCellDiff
      have h1 : ¬ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
          eBall (latticePoint z') (6 * substepScale p n (ν + 1) - 4 * p.rShifted (n + 1)) := h.1
      have h2 : ¬ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
          eBall (latticePoint z₀) (6 * substepScale p n (ν + 1) - 4 * p.rShifted (n + 1)) := h.2
      simp [h1, h2]
    simp [this, vecDot]
  rw [finsum_eq_sum_of_support_subset _ hsupp', finsum_eq_sum_of_support_subset _ hsupp₀,
    ← Finset.sum_sub_distrib]
  -- the right side
  have hG : ∀ x ∈ V2, φ x * ∑ᶠ k, vecDot (greenWeightFormula p n ν z z₀ z' k x) (Y k) =
      ∑ k ∈ T, ∑ i, Y k i * (φ x * W k i x) := by
    intro x hx
    rw [finsum_eq_sum_of_support_subset _ (hsuppG x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hform x hx k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hRHS : integralAverage V2 (fun x => φ x * ∑ᶠ k,
      vecDot (greenWeightFormula p n ν z z₀ z' k x) (Y k)) =
      ∑ k ∈ T, ∑ i, Y k i * integralAverage V2 (fun x => φ x * W k i x) := by
    unfold integralAverage
    rw [setIntegral_congr_fun hVm hG, integral_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun i _ => (hWint k i).const_mul (Y k i)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun i _ => (hWint k i).const_mul (Y k i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]; ring
  rw [hRHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  -- one cell
  have hT' : s' k → vecDot (testPW p n (cellCenter p n z k) F') (Y k) =
      ∑ i, σ⁻¹ * integralAverage V2 (fun x => φ x *
        greenCellWeight (latticePoint z') (6 * S) (Q k) i x) * Y k i := fun hk => by
    unfold testPW
    rw [vecDot_average_eq (hFi' k hk) (Y k)]
    exact Finset.sum_congr rfl fun i _ => by rw [hF' (hQ' k hk) i]
  have hT₀ : s₀ k → vecDot (testPW p n (cellCenter p n z k) F₀) (Y k) =
      ∑ i, σ⁻¹ * integralAverage V2 (fun x => φ x *
        greenCellWeight (latticePoint z₀) (6 * S) (Q k) i x) * Y k i := fun hk => by
    unfold testPW
    rw [vecDot_average_eq (hFi₀ k hk) (Y k)]
    exact Finset.sum_congr rfl fun i _ => by rw [hF₀ (hQ₀ k hk) i]
  have e1 : (if s' k then vecDot (testPW p n (cellCenter p n z k) F') (Y k) else 0) =
      ∑ i, σ⁻¹ * (if s' k then integralAverage V2 (fun x => φ x *
        greenCellWeight (latticePoint z') (6 * S) (Q k) i x) else 0) * Y k i := by
    by_cases h : s' k
    · simp only [h, ite_true, hT' h]
    · simp [h]
  have e0 : (if s₀ k then vecDot (testPW p n (cellCenter p n z k) F₀) (Y k) else 0) =
      ∑ i, σ⁻¹ * (if s₀ k then integralAverage V2 (fun x => φ x *
        greenCellWeight (latticePoint z₀) (6 * S) (Q k) i x) else 0) * Y k i := by
    by_cases h : s₀ k
    · simp only [h, ite_true, hT₀ h]
    · simp [h]
  rw [e1, e0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hWavg k i]
  ring

end IsotropicDrift.UpdateOverlapDual

end
