/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateOverlapDual.MassPair
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The mass test pair is a test pair

Section 11. For `φ ∈ L^{2d}(V₂)` with `‖φ‖_{L̲^{2d}(V₂)} ≤ 1` vanishing on `H(3.6)` and
`|z - z₀| ≤ 2.1 S`, `(φ 1_{V₂}/|V₂|, 0)` is a `TestPair` on `B_{6S}(z)` with the constant
`4 d C(d)`, `σ ≥ 1/2`, and the field `F = ∇Ψ̄` has the cell averages `p_W` of the paper.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateOverlapDual

open IsotropicDrift IsotropicDrift.Construction PDE IsotropicDrift.Foundations.NewtonForms
open IsotropicDrift.Foundations

variable {d : ℕ}

/-- The sup-norm bound `|v_i| ≤ b` for all `i` gives `‖v‖ ≤ d b`. -/
theorem vecEuclideanNorm_le_card_mul {v : Vec d} {b : ℝ} (h : ∀ i, |v i| ≤ b) :
    vecEuclideanNorm v ≤ d * b := by
  refine (vecEuclideanNorm_le_sum_abs v).trans ?_
  calc ∑ i, |v i| ≤ ∑ _i : Fin d, b := Finset.sum_le_sum fun i _ => h i
    _ = d * b := by simp

/-- **The mass test pair** (Section 11). -/
theorem massPair_testPair (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ConstructionParams d) (st : State d) {S σ : ℝ}, 0 < S → 1 / 2 ≤ σ →
      ∀ (z₀ z : Fin d → ℤ), vecEuclideanNorm (latticePoint z - latticePoint z₀) ≤ 21 / 10 * S →
      ∀ {φ : Vec d → ℝ},
        MemLp φ (ENNReal.ofReal (2 * (d : ℝ))) (volume.restrict (euclideanBall (latticePoint z₀) (2 * S))) →
        eLpMeanNormOn (euclideanBall (latticePoint z₀) (2 * S)) (ENNReal.ofReal (2 * (d : ℝ))) φ ≤ 1 →
        (∀ x ∈ fillBalls st.labels 3.6, φ x = 0) →
        ∃ tp : TestPair p st σ S C z,
          tp.V = (fun _ => 0) ∧
          tp.a = (euclideanBall (latticePoint z₀) (2 * S)).indicator
            (fun x => (volume (euclideanBall (latticePoint z₀) (2 * S))).toReal⁻¹ * φ x) ∧
          ∀ {Q : Set (Vec d)}, Q ⊆ euclideanBall (latticePoint z) (6 * S) → ∀ i,
            integralAverage Q (fun y => tp.F y i) =
              σ⁻¹ * integralAverage (euclideanBall (latticePoint z₀) (2 * S))
                (fun x => φ x * greenCellWeight (latticePoint z) (6 * S) Q i x) := by
  obtain ⟨CG, hCG, hmass⟩ := exists_massTestPair_bounds d hd
  refine ⟨4 * d * CG, by positivity, fun p st S σ hS hσ z₀ z hz φ hφ hφ1 hφ0 => ?_⟩
  have hσ0 : 0 < σ := by linarith
  obtain ⟨F, ⟨Ψ, hΨ⟩, huniq, hF1, hF2, havg⟩ := hmass hS hσ0 (latticePoint z₀) (latticePoint z) hz hφ hφ1
  have hU : eBall (latticePoint z) (6 * S) = euclideanBall (latticePoint z) (6 * S) :=
    HarnackCore.eBall_eq_euclideanBall _ (by positivity)
  have hV2 : eBall (latticePoint z₀) (2 * S) = euclideanBall (latticePoint z₀) (2 * S) :=
    HarnackCore.eBall_eq_euclideanBall _ (by positivity)
  set V2 := euclideanBall (latticePoint z₀) (2 * S) with hV2d
  set a : Vec d → ℝ := V2.indicator (fun x => (volume V2).toReal⁻¹ * φ x) with ha
  have hV2m : MeasurableSet V2 := measurableSet_euclideanBall _ _
  have hVA : V2 ⊆ euclideanBall (latticePoint z) (6 * S) := by
    intro y hy
    have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp hy
    refine (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr ?_
    have htri := vecEuclideanNorm_add_le (y - latticePoint z₀) (-(latticePoint z - latticePoint z₀))
    rw [vecEuclideanNorm_neg, show y - latticePoint z₀ + -(latticePoint z - latticePoint z₀) =
      y - latticePoint z by abel, vecEuclideanNorm_sub_comm (latticePoint z) (latticePoint z₀)] at htri
    rw [vecEuclideanNorm_sub_comm] at hz
    linarith
  have h2d : ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  have hamem : MemLp a (2 * d : ℕ) (volume.restrict (euclideanBall (latticePoint z) (6 * S))) := by
    have h1 : MemLp (fun x => (volume V2).toReal⁻¹ * φ x) (2 * d : ℕ) (volume.restrict V2) := by
      rw [← h2d]; exact hφ.const_mul _
    exact ((memLp_indicator_iff_restrict hV2m).mpr h1).mono_measure Measure.restrict_le_self
  have hfin : IsFiniteMeasure (volume.restrict (euclideanBall (latticePoint z) (6 * S))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_euclideanBall_ne_top _ (by positivity)).lt_top⟩
  have ha2 : MemLp a 2 (volume.restrict (euclideanBall (latticePoint z) (6 * S))) :=
    hamem.mono_exponent (by exact_mod_cast (show 2 ≤ 2 * d by omega))
  have hΨ' : ∀ ψ : H10Function (euclideanBall (latticePoint z) (6 * S)),
      σ * (∫ y in euclideanBall (latticePoint z) (6 * S), vecDot (Ψ.grad y) (ψ.grad y)) =
        ∫ y in euclideanBall (latticePoint z) (6 * S), a y * ψ.toFun y := fun ψ => hΨ ψ
  have hsol := isDirichletSolution_of_h10 ha2 Ψ hΨ'
  have hzero : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hσi : σ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hσ0 (by norm_num)]; linarith
  have hS1 : 0 ≤ S ^ (1 - (d : ℝ)) := Real.rpow_nonneg hS.le _
  have hS2 : 0 ≤ S ^ (1 / 2 - (d : ℝ)) := Real.rpow_nonneg hS.le _
  have hSq : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 - (d : ℝ)) = S ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_add hS]; congr 1; ring
  have hB : ∀ x ∈ eBall (latticePoint z) (6 * S), x ∈ euclideanClosedBall (latticePoint z) (6 * S) :=
    fun x hx => by rw [hU] at hx; exact euclideanBall_subset_euclideanClosedBall _ _ hx
  refine ⟨{ a := a
            V := fun _ => 0
            psiBar := Ψ.toFun
            dpsiBar := Ψ.grad
            F := F
            a_memLp := (by rw [hU]; exact hamem)
            a_zero := ?_
            V_contDiff := contDiff_const
            V_compact := ?_
            V_support := ?_
            psiBar_solves := (by rw [hU]; exact hsol)
            F_eq := ?_
            bound := ?_ }, rfl, rfl, fun {Q} hQ i => havg hQ i⟩
  · refine Filter.Eventually.of_forall fun x hx => ?_
    obtain ⟨x', -, hx'⟩ := mem_iUnion₂.mp hx
    have hxc : x ∈ fillBalls st.labels 3.6 :=
      connectedComponentIn_subset _ _ hx'.1
    by_cases hxV : x ∈ V2
    · rw [ha, indicator_of_mem hxV, hφ0 x hxc, mul_zero]
    · rw [ha, indicator_of_notMem hxV]
  · exact HasCompactSupport.zero
  · simp
  · rw [hU]
    filter_upwards [huniq Ψ hΨ] with x hx
    simp [hx]
  · refine ⟨d * (CG * σ⁻¹ * S ^ (1 - (d : ℝ))), d * (CG * σ⁻¹ * S ^ (1 / 2 - (d : ℝ))), 0,
      by positivity, by positivity, le_rfl, fun x hx => ?_, fun x hx y hy => ?_, fun x => ?_, ?_⟩
    · exact vecEuclideanNorm_le_card_mul fun i => hF1 i x (hB x hx)
    · have := vecEuclideanNorm_le_card_mul (v := F y - F x) fun i => by
        simpa only [Pi.sub_apply] using hF2 i x (hB x hx) y (hB y hy)
      rw [mul_assoc] at this
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    · intro ξ
      have h0 : jacobianMat (fun _ : Vec d => (0 : Vec d)) x = 0 := by
        ext i j; simp [jacobianMat]
      rw [h0]
      simp [matVecMul, vecEuclideanNorm, vecNormSq, vecDot]
    · calc d * (CG * σ⁻¹ * S ^ (1 - (d : ℝ))) + S ^ (1 / 2 : ℝ) *
            (d * (CG * σ⁻¹ * S ^ (1 / 2 - (d : ℝ)))) + S * 0
          = 2 * d * CG * σ⁻¹ * S ^ (1 - (d : ℝ)) := by
            rw [mul_zero, add_zero, ← hSq]; ring
        _ ≤ 4 * d * CG * S ^ (1 - (d : ℝ)) := by
            have : 2 * (d : ℝ) * CG * σ⁻¹ ≤ 2 * d * CG * 2 := by gcongr
            nlinarith [mul_le_mul_of_nonneg_right this hS1]

end IsotropicDrift.UpdateOverlapDual

end
