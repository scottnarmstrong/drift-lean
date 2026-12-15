/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs
public import IsotropicDrift.Proofs.UpdateWeights.CurrentField
import IsotropicDrift.Proofs.UpdateWeights.CurrentIdentify
import IsotropicDrift.Proofs.UpdateWeights.CurrentMollifier
import IsotropicDrift.Proofs.UpdateTestPair.Basic
import IsotropicDrift.Proofs.UpdateTestPair.Dirichlet
import IsotropicDrift.Foundations.UpdateKernel.Distribution

/-!
# `(0, 𝐕)`, `𝐕 = S Φ_S(x - ·) e_i`, is a test pair (Section 11)

For `|x - z₀| ≤ S/2` and a zero-data Dirichlet solution `(w, Dw)` of `-Δw = ∇·𝐕` on `B_{6S}(z₀)`
the data `(a, 𝐕, Ψ̄, F) = (0, 𝐕, w, 𝐕 + Dw)` form a test pair of `d.update`, Step 5, with a
constant `C = C(d, Φ)`: the bounds on `F` and `∇𝐕` are those of `exists_currentField_bounds`
(Schauder estimate on the ball).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations Foundations.NewtonGreen Foundations.NewtonForms Foundations.RoughDrift

variable {d : ℕ} {Φ : Vec d → ℝ}

private theorem newres_matVecMul_smul_one (σ : ℝ) (ξ : Vec d) :
    matVecMul (σ • (1 : Mat d)) ξ = σ • ξ := by
  change (σ • (1 : Mat d)).mulVec ξ = σ • ξ
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem newres_matVecMul_one (ξ : Vec d) : matVecMul (1 : Mat d) ξ = ξ := by
  change (1 : Mat d).mulVec ξ = ξ
  rw [Matrix.one_mulVec]

private theorem newres_vecDot_smul_left (c : ℝ) (u v : Vec d) :
    vecDot (c • u) v = c * vecDot u v := by
  simp [vecDot, Finset.mul_sum, mul_assoc]

/-- **The smooth currents give test pairs** (Section 11). -/
theorem newres_testPair_current (hΦ : MollifierSpec Φ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ConstructionParams d) (st : State d) {σ S : ℝ}, 0 < σ → 0 < S →
      ∀ (z₀ : Fin d → ℤ) (x : Vec d) (i : Fin d),
      vecEuclideanNorm (x - latticePoint z₀) ≤ S / 2 →
      ∀ (w : Vec d → ℝ) (Dw : Vec d → Vec d),
      IsDirichletSolution (eBall (latticePoint z₀) (6 * S)) (fun _ => 1) (currentTest Φ S i x)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw →
      ∃ tp : TestPair p st σ S C z₀, tp.V = currentTest Φ S i x ∧ tp.a = (fun _ => 0) ∧
        ∀ᵐ y ∂volume.restrict (eBall (latticePoint z₀) (6 * S)),
          tp.F y = currentTest Φ S i x y + Dw y := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_currentField_bounds hΦ hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨3 * d * C₀, by positivity, ?_⟩
  intro p st σ S hσ hS z₀ x i hx w Dw hsol
  set V := currentTest Φ S i x with hVdef
  have hxc : x ∈ euclideanClosedBall (latticePoint z₀) (2 * S) :=
    (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr
      (by linarith only [hx, hS])
  obtain ⟨hF1, hF2, hF3, -⟩ := hbd hS (latticePoint z₀) i x hxc
  -- the support of `V`
  have hsuppV : ∀ y, y ∉ euclideanClosedBall x S → V y = 0 := by
    intro y hy
    have h0 : mollifierScaled Φ S (x - y) = 0 := by
      refine UpdateKernel.mollifierScaled_eq_zero hΦ hS ?_
      rw [vecEuclideanNorm_sub_comm]
      have := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).not.mp hy
      exact (not_le.mp this).le
    simp [hVdef, currentTest, h0]
  have hVsub : tsupport V ⊆ eBall (latticePoint z₀) (2 * S) := by
    have h1 : tsupport V ⊆ euclideanClosedBall x S :=
      closure_minimal (fun y hy => by_contra fun hn => hy (hsuppV y hn))
        (isClosed_euclideanClosedBall x S)
    intro y hy
    have := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le).mp (h1 hy)
    change vecEuclideanNorm (y - latticePoint z₀) < 2 * S
    have h2 := vecEuclideanNorm_add_le (y - x) (x - latticePoint z₀)
    rw [sub_add_sub_cancel] at h2
    linarith only [h2, this, hx, hS]
  have hVcont : ContDiff ℝ 1 V := by
    have hf : ContDiff ℝ 1 (fun y : Vec d => S * mollifierScaled Φ S (x - y)) :=
      (contDiff_const.mul ((contDiff_mollifierScaled hΦ S).comp
        (contDiff_const.sub contDiff_id))).of_le (by exact_mod_cast le_top)
    refine contDiff_pi.mpr fun k => ?_
    by_cases hk : k = i
    · subst hk
      simpa [hVdef, currentTest] using hf
    · simpa [hVdef, currentTest, Pi.single_eq_of_ne hk] using contDiff_const
  have hVcs : HasCompactSupport V := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_euclideanClosedBall x hS.le) ?_
    intro y hy
    by_contra hn
    exact hy (hsuppV y hn)
  have hsol' := hsol
  rw [eBall_eq_euclideanBall (by positivity)] at hsol'
  have hFae := currentField_ae_eq_of_isDirichletSolution hΦ hd hS (latticePoint z₀) i hxc hsol'
  rw [← eBall_eq_euclideanBall (by positivity)] at hFae
  refine ⟨⟨(fun _ => 0), V, w, Dw, currentField Φ S (latticePoint z₀) i x, ?_, ?_, hVcont,
    hVcs, hVsub, ?_, ?_, ?_⟩,
    rfl, rfl, hFae⟩
  · exact MemLp.zero
  · exact Filter.Eventually.of_forall fun _ _ => rfl
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hsol
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ψ => ?_⟩
    obtain ⟨i1, i2, i3⟩ := h8 ψ
    have hsc : (fun y => vecDot (matVecMul (σ • (1 : Mat d)) (Dw y) + σ • V y) (ψ.grad y))
        = fun y => σ * vecDot (matVecMul (1 : Mat d) (Dw y) + V y) (ψ.grad y) := by
      funext y
      rw [newres_matVecMul_smul_one, newres_matVecMul_one, ← smul_add, newres_vecDot_smul_left]
    refine ⟨?_, i2, ?_⟩
    · rw [hsc]; exact i1.const_mul σ
    · rw [hsc, integral_const_mul, i3]
      simp
  · exact hFae
  · -- the bounds on `F` and `∇V`
    refine ⟨d * C₀ * S ^ (1 - (d : ℝ)), d * C₀ * S ^ (1 / 2 - (d : ℝ)), d * C₀ * S ^ (-(d : ℝ)),
      by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
    · intro y hy
      have hy' : y ∈ euclideanClosedBall (latticePoint z₀) (6 * S) :=
        (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr (le_of_lt hy)
      refine (vecEuclideanNorm_le_sum_abs _).trans ?_
      refine (Finset.sum_le_sum fun k _ => hF1 k y hy').trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    · intro y hy y' hy'
      have h1 : y ∈ euclideanClosedBall (latticePoint z₀) (6 * S) :=
        (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr (le_of_lt hy)
      have h2 : y' ∈ euclideanClosedBall (latticePoint z₀) (6 * S) :=
        (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by positivity)).mpr (le_of_lt hy')
      refine (vecEuclideanNorm_le_sum_abs _).trans
        ((Finset.sum_le_sum fun k _ => hF2 k y h1 y' h2).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    · intro y ξ
      have hent : ∀ a b, a ≠ i → jacobianMat V y a b = 0 := by
        intro a b ha
        simp only [jacobianMat, Matrix.of_apply]
        have : (fun y => V y a) = fun _ => (0 : ℝ) := by
          funext y; simp [hVdef, currentTest, Pi.single_eq_of_ne ha]
        rw [this]; simp
      have hmain : ∀ b, |jacobianMat V y i b| ≤ C₀ * S ^ (-(d : ℝ)) := by
        intro b
        have h := hF3 b y
        simpa [jacobianMat, Matrix.of_apply, hVdef, currentTest] using h
      have hcomp : ∀ a, |matVecMul (jacobianMat V y) ξ a| ≤ if a = i then
          ∑ _b : Fin d, C₀ * S ^ (-(d : ℝ)) * vecEuclideanNorm ξ else 0 := by
        intro a
        by_cases ha : a = i
        · subst ha
          simp only [ite_true]
          have : matVecMul (jacobianMat V y) ξ a = ∑ b, jacobianMat V y a b * ξ b := by
            simp [matVecMul_apply]
          rw [this]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (hmain b) (abs_apply_le_vecEuclideanNorm ξ b) (abs_nonneg _)
            (by positivity)
        · simp only [ha, ite_false]
          have : matVecMul (jacobianMat V y) ξ a = 0 := by
            simp [matVecMul_apply, hent a _ ha]
          rw [this]; simp
      refine (vecEuclideanNorm_le_sum_abs _).trans ((Finset.sum_le_sum fun a _ => hcomp a).trans ?_)
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    · have h1 : S ^ (1 / 2 : ℝ) * S ^ (1 / 2 - (d : ℝ)) = S ^ (1 - (d : ℝ)) := by
        rw [← Real.rpow_add hS]; congr 1; ring
      have h2 : S * S ^ (-(d : ℝ)) = S ^ (1 - (d : ℝ)) := by
        calc S * S ^ (-(d : ℝ)) = S ^ (1 : ℝ) * S ^ (-(d : ℝ)) := by rw [Real.rpow_one]
          _ = S ^ (1 + -(d : ℝ)) := (Real.rpow_add hS _ _).symm
          _ = _ := by congr 1
      have : (d : ℝ) * C₀ * S ^ (1 - (d : ℝ)) + S ^ (1 / 2 : ℝ) * (d * C₀ * S ^ (1 / 2 - (d : ℝ))) +
          S * (d * C₀ * S ^ (-(d : ℝ))) = 3 * d * C₀ * S ^ (1 - (d : ℝ)) := by
        calc _ = d * C₀ * S ^ (1 - (d : ℝ)) + d * C₀ * (S ^ (1 / 2 : ℝ) * S ^ (1 / 2 - (d : ℝ))) +
              d * C₀ * (S * S ^ (-(d : ℝ))) := by ring
          _ = _ := by rw [h1, h2]; ring
      exact le_of_eq this

/-- **Existence of the Dirichlet solution of the current problem** (Section 11). -/
theorem newres_current_exists (hΦ : MollifierSpec Φ) (hd : 3 ≤ d) {S : ℝ} (hS : 0 < S)
    (z : Fin d → ℤ) (i : Fin d) (x : Vec d) :
    ∃ (w : Vec d → ℝ) (Dw : Vec d → Vec d),
      IsDirichletSolution (eBall (latticePoint z) (6 * S)) (fun _ => 1) (currentTest Φ S i x)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw := by
  have hBo := testPair_isOpen_eBall (latticePoint z) (6 * S)
  have hBb := testPair_isBounded_eBall (latticePoint z) (6 * S)
  have hA : IsBoundedCoercive (fun _ : Vec d => (1 : Mat d)) (eBall (latticePoint z) (6 * S)) 1 1 :=
    ⟨fun _ _ => aestronglyMeasurable_const, zero_le_one,
      Filter.Eventually.of_forall fun _ ξ => by rw [newres_matVecMul_one, one_mul],
      Filter.Eventually.of_forall fun _ ξ => by
        rw [newres_matVecMul_one, one_mul]
        exact le_of_eq rfl⟩
  have hG := memVectorL2_currentTest hΦ hS i x (eBall (latticePoint z) (6 * S))
  exact testPair_exists_isDirichletSolution hd hBo hBb one_pos hA hG MemLp.zero

end IsotropicDrift.Construction

end
