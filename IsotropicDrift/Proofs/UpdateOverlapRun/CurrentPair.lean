/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Proofs.UpdateWeights.CurrentField
import IsotropicDrift.Proofs.UpdateWeights.CurrentIdentify
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The smooth-current test pairs `(0, S Φ_S(x - ·) e_i)` are test pairs

Section 11: for a mollifier `Φ` with `MollifierSpec Φ`, a centre `z` and a point
`x` with `|x - z| ≤ S/2`, the pair `(a, 𝐕) = (0, S Φ_S(x - ·) e_i)` together with any zero-datum
Dirichlet solution `(w, Dw)` of `-Δw = ∇·𝐕` on `U = B_{6S}(z)` is a `TestPair` for every
reference scalar `σ`, with a constant `C = C(d, Φ)`.  The field is the Green field
`currentField` (`currentField_ae_eq_of_isDirichletSolution`).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.UpdateOverlapRun

open IsotropicDrift IsotropicDrift.Construction PDE Foundations.NewtonGreen Foundations.NewtonForms

variable {d : ℕ}

/-- A zero-datum Dirichlet solution for the coefficient `1` and the flux `𝐕` is one for the
coefficient `σ • 1` and the flux `σ • 𝐕`. -/
theorem ovrun_dirichlet_smul {B : Set (Vec d)} {V : Vec d → Vec d} {w : Vec d → ℝ}
    {Dw : Vec d → Vec d} (σ : ℝ)
    (h : IsDirichletSolution B (fun _ => 1) V (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw) :
    IsDirichletSolution B (fun _ => σ • (1 : Mat d)) (fun x => σ • V x) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) w Dw := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ψ => ?_⟩
  obtain ⟨i1, i2, e⟩ := h8 ψ
  have key : ∀ x, vecDot (matVecMul (σ • (1 : Mat d)) (Dw x) + σ • V x) (ψ.grad x) =
      σ * vecDot (matVecMul (1 : Mat d) (Dw x) + V x) (ψ.grad x) := by
    intro x
    have : matVecMul (σ • (1 : Mat d)) (Dw x) = σ • matVecMul (1 : Mat d) (Dw x) := by
      funext k
      simp only [matVecMul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, ← smul_add]
    simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨?_, i2, ?_⟩
  · simp_rw [key]
    exact i1.const_mul σ
  · simp_rw [key]
    rw [integral_const_mul, e]
    simp

private theorem ovrun_norm_le_card_mul {v : Vec d} {b : ℝ} (h : ∀ i, |v i| ≤ b) :
    vecEuclideanNorm v ≤ d * b := by
  refine (vecEuclideanNorm_le_sum_abs v).trans ?_
  calc ∑ i, |v i| ≤ ∑ _i : Fin d, b := Finset.sum_le_sum fun i _ => h i
    _ = d * b := by simp

private theorem ovrun_jac_entry_le {Φ : Vec d → ℝ} (S : ℝ) (i : Fin d) (x : Vec d) {c : ℝ}
    (hc : ∀ j y, |fderiv ℝ (fun w => S * mollifierScaled Φ S (x - w)) y (basisVec j)| ≤ c)
    (x' : Vec d) (k j : Fin d) :
    |jacobianMat (currentTest Φ S i x) x' k j| ≤ c := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc j x')
  by_cases hk : k = i
  · subst hk
    have : (fun y => currentTest Φ S k x y k) = fun w => S * mollifierScaled Φ S (x - w) := by
      funext y; simp [currentTest]
    simp only [jacobianMat, Matrix.of_apply, this]
    exact hc j x'
  · have : (fun y => currentTest Φ S i x y k) = fun _ => 0 := by
      funext y; simp [currentTest, Pi.single_eq_of_ne hk]
    simp only [jacobianMat, Matrix.of_apply, this, fderiv_const_apply, zero_apply, abs_zero]
    exact hc0

private theorem ovrun_opNormLe_jac {Φ : Vec d → ℝ} (S : ℝ) (i : Fin d) (x : Vec d) {c : ℝ}
    (hc : ∀ j y, |fderiv ℝ (fun w => S * mollifierScaled Φ S (x - w)) y (basisVec j)| ≤ c)
    (x' : Vec d) : OpNormLe (jacobianMat (currentTest Φ S i x) x') (d * (d * c)) := by
  intro ξ
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc i x)
  have hξ : ∀ j, |ξ j| ≤ vecEuclideanNorm ξ := fun j => abs_apply_le_vecEuclideanNorm ξ j
  have h1 : ∀ k, |matVecMul (jacobianMat (currentTest Φ S i x) x') ξ k| ≤
      d * c * vecEuclideanNorm ξ := by
    intro k
    change |∑ j, jacobianMat (currentTest Φ S i x) x' k j * ξ j| ≤ _
    calc |∑ j, jacobianMat (currentTest Φ S i x) x' k j * ξ j|
        ≤ ∑ j, |jacobianMat (currentTest Φ S i x) x' k j * ξ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, c * vecEuclideanNorm ξ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (ovrun_jac_entry_le S i x hc x' k j) (hξ j) (abs_nonneg _) hc0
      _ = d * c * vecEuclideanNorm ξ := by simp; ring
  have := ovrun_norm_le_card_mul h1
  calc vecEuclideanNorm (matVecMul (jacobianMat (currentTest Φ S i x) x') ξ)
      ≤ d * (d * c * vecEuclideanNorm ξ) := this
    _ = d * (d * c) * vecEuclideanNorm ξ := by ring

private theorem ovrun_currentTest_contDiff {Φ : Vec d → ℝ} (hΦ : MollifierSpec Φ) (S : ℝ)
    (i : Fin d) (x : Vec d) : ContDiff ℝ 1 (currentTest Φ S i x) := by
  have h : ContDiff ℝ 1 fun y : Vec d => S * mollifierScaled Φ S (x - y) :=
    contDiff_const.mul (((contDiff_mollifierScaled hΦ S).of_le (by simp)).comp
      (contDiff_const.sub contDiff_id))
  have e : currentTest Φ S i x = fun y => (S * mollifierScaled Φ S (x - y)) •
      (Pi.single i (1 : ℝ) : Vec d) := funext fun y => currentTest_eq_smul S i x y
  rw [e]
  exact h.smul contDiff_const

private theorem ovrun_currentTest_tsupport {Φ : Vec d → ℝ} (hΦ : MollifierSpec Φ) {S : ℝ}
    (hS : 0 < S) (i : Fin d) (x : Vec d) :
    tsupport (currentTest Φ S i x) ⊆ euclideanClosedBall x S := by
  refine closure_minimal (fun y hy => ?_) (isClosed_euclideanClosedBall _ _)
  rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le]
  by_contra hn
  refine hy ?_
  have : mollifierScaled Φ S (x - y) = 0 := by
    refine Foundations.UpdateKernel.mollifierScaled_eq_zero hΦ hS ?_
    rw [vecEuclideanNorm_sub_comm]
    exact (not_le.mp hn).le
  simp [currentTest, this]

/-- **The smooth-current test pair** (Section 11). -/
theorem ovrun_current_testPair (hd : 3 ≤ d) {Φ : Vec d → ℝ} (hΦ : MollifierSpec Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ConstructionParams d) (st : State d) {S : ℝ} (σ : ℝ), 0 < S →
      ∀ (zc : Fin d → ℤ) (i : Fin d) (x : Vec d),
      vecEuclideanNorm (x - latticePoint zc) ≤ S / 2 →
      ∀ (w : Vec d → ℝ) (Dw : Vec d → Vec d),
      IsDirichletSolution (eBall (latticePoint zc) (6 * S)) (fun _ => 1)
        (currentTest Φ S i x) (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw →
      ∃ tp : TestPair p st σ S C zc, tp.V = currentTest Φ S i x ∧ tp.a = (fun _ => 0) ∧
        ∀ᵐ y ∂volume.restrict (eBall (latticePoint zc) (6 * S)),
          tp.F y = currentTest Φ S i x y + Dw y := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_currentField_bounds hΦ hd
  refine ⟨(2 * d + d * d) * C₀, by positivity, fun p st S σ hS zc i x hx w Dw hw => ?_⟩
  set z := latticePoint zc with hz
  have hxball : x ∈ euclideanClosedBall z (2 * S) := by
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)]
    linarith only [hx, hS]
  obtain ⟨hF1, hF2, hF3, -⟩ := hb hS z i x hxball
  have hU : eBall z (6 * S) = euclideanBall z (6 * S) := eBall_eq_euclideanBall (by positivity)
  have hmem : ∀ y ∈ eBall z (6 * S), y ∈ euclideanClosedBall z (6 * S) := fun y hy => by
    rw [hU] at hy
    exact euclideanBall_subset_euclideanClosedBall _ _ hy
  have hid : ∀ᵐ y ∂volume.restrict (eBall z (6 * S)),
      currentField Φ S z i x y = currentTest Φ S i x y + Dw y := by
    rw [hU] at hw ⊢
    exact currentField_ae_eq_of_isDirichletSolution hΦ hd hS z i hxball hw
  have hS1 : 0 ≤ S ^ (1 - (d : ℝ)) := Real.rpow_nonneg hS.le _
  have hSq : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 - (d : ℝ)) = S ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_add hS]; congr 1; ring
  have hSd : S * S ^ (-(d : ℝ)) = S ^ (1 - (d : ℝ)) := by
    rw [show 1 - (d : ℝ) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hS.ne', mul_comm]
  have hsupp : tsupport (currentTest Φ S i x) ⊆ eBall z (2 * S) := by
    intro y hy
    have h1 := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mp
      (ovrun_currentTest_tsupport hΦ hS i x hy)
    change vecEuclideanNorm (y - z) < 2 * S
    have htri := vecEuclideanNorm_add_le (y - x) (x - z)
    rw [show y - x + (x - z) = y - z by abel] at htri
    linarith only [htri, h1, hx, hS]
  refine ⟨{ a := fun _ => 0
            V := currentTest Φ S i x
            psiBar := w
            dpsiBar := Dw
            F := currentField Φ S z i x
            a_memLp := MemLp.zero
            a_zero := Filter.Eventually.of_forall fun _ _ => rfl
            V_contDiff := ovrun_currentTest_contDiff hΦ S i x
            V_compact := ?_
            V_support := hsupp
            psiBar_solves := ovrun_dirichlet_smul σ hw
            F_eq := hid
            bound := ?_ }, rfl, rfl, hid⟩
  · exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_euclideanClosedBall x hS.le) ((subset_tsupport _).trans
        (ovrun_currentTest_tsupport hΦ hS i x))
  · refine ⟨d * (C₀ * S ^ (1 - (d : ℝ))), d * (C₀ * S ^ (1 / 2 - (d : ℝ))),
      d * (d * (C₀ * S ^ (-(d : ℝ)))), by positivity, by positivity, by positivity,
      fun y hy => ?_, fun y hy y' hy' => ?_, fun x' => ?_, ?_⟩
    · exact ovrun_norm_le_card_mul fun k => hF1 k y (hmem y hy)
    · have := ovrun_norm_le_card_mul (v := currentField Φ S z i x y' - currentField Φ S z i x y)
        fun k => by simpa only [Pi.sub_apply] using hF2 k y (hmem y hy) y' (hmem y' hy')
      rw [mul_assoc] at this
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    · exact ovrun_opNormLe_jac S i x (fun j y => hF3 j y) x'
    · refine le_of_eq ?_
      linear_combination (d * C₀) * hSq + (d * d * C₀) * hSd

end IsotropicDrift.UpdateOverlapRun

end
