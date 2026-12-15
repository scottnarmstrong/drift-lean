/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.GreenWeight
public import IsotropicDrift.Proofs.UpdateWeights.GreenCell
import IsotropicDrift.Proofs.UpdateWeights.GreenAverage
import IsotropicDrift.Foundations.NewtonForms.BallRepresentation
import IsotropicDrift.Foundations.NewtonForms.TestPairs

/-!
# The Green-difference weights as the weights of the substep test

Section 11. The weights `a_W(x)` with `x ∈ 𝒩(z₀, S) ∩ B_{2S}(z₀)` of the first family
of the substep test are the vectors `greenWeightFormula` (`isGreenWeight_formula`); their
components are the Green-difference weights `greenDifferenceWeight` of the cell
(`greenCellDiff_apply`); and `x ↦ φ(x) ⨍_{3W/2} ∇_yG(y,x) dy` is integrable on `V₂`
(`integrableOn_phi_mul_greenCellWeight`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction PDE IsotropicDrift.Foundations.NewtonGreen
  IsotropicDrift.Foundations.NewtonForms

variable {d : ℕ}

/-- **`IsGreenWeight` from the formula**: the vectors `greenWeightFormula` of a net point `x`
form a Green-difference weight family of the substep test (Section 11). -/
theorem isGreenWeight_formula (p : ConstructionParams d) (n ν : ℕ) (z z₀ z' : Fin d → ℤ)
    (x : Vec d)
    (h1 : latticePoint z₀ ∈ cube (latticePoint z)
      (workSide p n ν + 1.2 * substepScale p n (ν + 1)))
    (h2 : vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * substepScale p n (ν + 1))
    (h3 : x ∈ latticeNet (latticePoint z₀) (substepScale p n (ν + 1)) (substepRatio p n ν))
    (h4 : x ∈ eBall (latticePoint z₀) (2 * substepScale p n (ν + 1))) :
    IsGreenWeight p n ν z (fun k => greenWeightFormula p n ν z z₀ z' k x) := by
  classical
  refine ⟨z₀, z', x, h1, h2, h3, h4, fun k => ?_⟩
  unfold greenWeightFormula greenCellDiff
  refine ⟨(if cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
      eBall (latticePoint z') (6 * substepScale p n (ν + 1) - 4 * p.rShifted (n + 1)) then
      ⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)),
        greenGrad (latticePoint z') (6 * substepScale p n (ν + 1)) x y else 0),
    (if cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
      eBall (latticePoint z₀) (6 * substepScale p n (ν + 1) - 4 * p.rShifted (n + 1)) then
      ⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)),
        greenGrad (latticePoint z₀) (6 * substepScale p n (ν + 1)) x y else 0), ?_, ?_, ?_, ?_, ?_⟩
  · congr
  · intro hs; exact ite_eq_left hs
  · intro hs; exact ite_eq_right hs
  · intro hs; exact ite_eq_left hs
  · intro hs; exact ite_eq_right hs

/-- A cell selected by neither centre has weight zero. -/
theorem greenWeightFormula_eq_zero (p : ConstructionParams d) (n ν : ℕ) (z z₀ z' : Fin d → ℤ)
    (k : Fin d → ℤ) (x : Vec d)
    (h' : ¬ inSelector p n ν (latticePoint z') (cellCenter p n z k))
    (h₀ : ¬ inSelector p n ν (latticePoint z₀) (cellCenter p n z k)) :
    greenWeightFormula p n ν z z₀ z' k x = 0 := by
  unfold greenWeightFormula greenCellDiff
  have h1 : ¬ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
      eBall (latticePoint z') (6 * substepScale p n (ν + 1) - 4 * p.rShifted (n + 1)) := h'
  have h2 : ¬ cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
      eBall (latticePoint z₀) (6 * substepScale p n (ν + 1) - 4 * p.rShifted (n + 1)) := h₀
  simp [h1, h2]

private theorem mem_closedBall_pole' {S : ℝ} {z₀ z' c w : Vec d}
    (hz : vecEuclideanNorm (z' - z₀) ≤ 21 / 10 * S) (hc : c = z₀ ∨ c = z')
    (hw : w ∈ euclideanClosedBall z₀ (2 * S)) (hS : 0 < S) :
    w ∈ euclideanClosedBall c (7 / 10 * (6 * S)) := by
  rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)] at hw ⊢
  rcases hc with rfl | rfl
  · linarith
  have h := vecEuclideanNorm_add_le (w - z₀) (-(c - z₀))
  rw [vecEuclideanNorm_neg, show w - z₀ + -(c - z₀) = w - c by abel] at h
  linarith

/-- **The components of the weight vector** `a_W(x)` are the Green-difference weights. -/
theorem greenCellDiff_apply (hd : 3 ≤ d) {S H : ℝ} (hS : 0 < S) (hH : 0 < H)
    (xW z₀ z' : Vec d) (hz : vecEuclideanNorm (z' - z₀) ≤ 21 / 10 * S) {w : Vec d}
    (hw : w ∈ euclideanClosedBall z₀ (2 * S)) (i : Fin d) :
    greenCellDiff S H xW z₀ z' w i =
      greenDifferenceWeight S z₀ z' (cube xW (1.5 * H))
        (cube xW (2 * H) ⊆ eBall z' (6 * S - 4 * H))
        (cube xW (2 * H) ⊆ eBall z₀ (6 * S - 4 * H)) i w := by
  have hcell (c : Vec d) (hc : c = z₀ ∨ c = z')
      (h : cube xW (2 * H) ⊆ eBall c (6 * S - 4 * H)) :
      (⨍ y in cube xW (1.5 * H), greenGrad c (6 * S) w y) i =
        greenCellWeight c (6 * S) (cube xW (1.5 * H)) i w :=
    average_greenGrad_apply hd (by positivity) (mem_closedBall_pole' hz hc hw hS)
      (measurableSet_cube _ _) (cube_subset_euclideanBall hS hH.le h) i
  unfold greenCellDiff greenDifferenceWeight
  by_cases h' : cube xW (2 * H) ⊆ eBall z' (6 * S - 4 * H)
  · by_cases h₀ : cube xW (2 * H) ⊆ eBall z₀ (6 * S - 4 * H)
    · simp [h', h₀, Pi.sub_apply, hcell z' (Or.inr rfl) h', hcell z₀ (Or.inl rfl) h₀]
    · simp [h', h₀, Pi.sub_apply, hcell z' (Or.inr rfl) h']
  · by_cases h₀ : cube xW (2 * H) ⊆ eBall z₀ (6 * S - 4 * H)
    · simp [h', h₀, Pi.sub_apply, hcell z₀ (Or.inl rfl) h₀]
    · simp [h', h₀]

/-- **Integrability of the Green-weighted test function**: for `φ ∈ L¹(V)` with
`V ⊆ B_{(7/10) R}(c)` and a measurable cell `Q ⊆ B_R(c)`, `x ↦ φ(x) ⨍_Q ∂_{y_i}G(y,x) dy` is
integrable on `V`. -/
theorem integrableOn_phi_mul_greenCellWeight (hd : 3 ≤ d) {c : Vec d} {R : ℝ} (hR : 0 < R)
    {V Q : Set (Vec d)} (hV : V ⊆ euclideanBall c (7 / 10 * R)) (hQ : Q ⊆ euclideanBall c R)
    {φ : Vec d → ℝ} (hφ : IntegrableOn φ V) (hVm : MeasurableSet V) (i : Fin d) :
    IntegrableOn (fun x => φ x * greenCellWeight c R Q i x) V := by
  set A := euclideanBall c (7 / 10 * R) with hA
  have hg : Integrable (V.indicator φ) volume := (integrable_indicator_iff hVm).mpr hφ
  have hprod := integrable_ballGreenDeriv_mul (c := c) hd hR (by norm_num : (0 : ℝ) < 7 / 10)
    (by norm_num : (7 / 10 : ℝ) < 1) i hg.integrableOn
  have hprodQ : Integrable (fun q : Vec d × Vec d => ballGreenDeriv c R i q.1 q.2 * V.indicator φ q.2)
      ((volume.restrict Q).prod (volume.restrict A)) :=
    hprod.mono_measure (Measure.prod_mono (Measure.restrict_mono_set volume hQ) le_rfl)
  have h1 := hprodQ.integral_prod_right
  have h2 : IntegrableOn (fun x => (volume Q).toReal⁻¹ * ((∫ y in Q, ballGreenDeriv c R i y x) *
      V.indicator φ x)) A := by
    refine (h1.const_mul (volume Q).toReal⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [integral_mul_const]
  refine (h2.mono_set hV).congr_fun (fun x hx => ?_) hVm
  simp only [greenCellWeight, integralAverage, indicator_of_mem hx]
  ring

end IsotropicDrift.UpdateOverlapDual

end
