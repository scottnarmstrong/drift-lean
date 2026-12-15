/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Proofs.UpdateTrialCap.GradientBound
import IsotropicDrift.Proofs.UpdateTrialCap.Norms
import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# The gradient bound of the trials on `B_{4S}(z)`

Section 11: "on `C` balls of radius `S`". The one-ball bound is summed over a
covering of `B_{4S}(z)` by a number of balls of radius `S` that depends on `d` only, whose
doubles lie in `Ω = B_{6S}(z)`; this bounds
`‖1_{V_ext} q*‖_{L̲^{2d}(B_{4S}(z))}` by `C ‖f‖_{L̲^{2d}(Ω)}`.

The theorem `t.gradient`(i) (Section 8) is an explicit hypothesis here.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations RoughDrift

variable {d : ℕ}

/-- **The gradient bound on `B_{4S}(z)`** (Section 11): "on `C` balls of radius
`S`", with `C` depending on `d` only. -/
theorem trialCap_gradient_bound
    (hGradient :
    ∃ κ : KitConstants d, ∀ p : ConstructionParams d, κ.Standing p → ∀ (y : PDE.Vec d) (R : ℝ),
      0 < R → ∀ (a : PDE.Vec d → PDE.Mat d) (F : PDE.Vec d → PDE.Vec d)
        (u : PDE.H1Function (eBall y (2 * R))),
        (∀ ψ : PDE.H10Function (eBall y (2 * R)),
          ∫ x in eBall y (2 * R),
            PDE.vecDot (PDE.matVecMul (a x) (u.grad x) + F x) (ψ.grad x) = 0) →
        (∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
          NearIdentityOff p (eBall y (2 * R)) (obstacleSet Bs₁) a →
          ∀ q ∈ ({((2 * d : ℕ) : ℝ≥0∞), ((4 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
            VecMemLp q (eBall y (2 * R)) F →
            VecMemLp q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ∧
            vecAvgLpNorm q (eBall y R) (vecIndicator (obstacleSet Bs₂)ᶜ u.grad) ≤
              ENNReal.ofReal κ.C *
                (vecAvgLpNorm 2 (eBall y (2 * R)) (vecIndicator (obstacleSet Bs₁)ᶜ u.grad) +
                  avgLpNorm q (eBall y (2 * R)) (sourceSize a F)))) (hd : 0 < d) :
    ∃ (κ : KitConstants d) (C : ℝ), 0 < C ∧ ∀ p : ConstructionParams d, κ.Standing p →
      ∀ (n : ℕ) (Bs₁ Bs₂ : Set (Label d)), IsAdmissiblePairBalls p n Bs₁ Bs₂ →
      ∀ U : Set (Vec d), U ⊆ obstacleSet Bs₁ → obstacleSet Bs₁ ⊆ obstacleSet Bs₂ →
      ∀ (z : Vec d) (S : ℝ), 0 < S →
      ∀ (A : Vec d → Mat d) (μ M : ℝ), 0 < μ → IsBoundedCoercive A (eBall z (6 * S)) μ M →
      (∀ᵐ x ∂volume.restrict (eBall z (6 * S)), x ∉ U → OpNormLe (A x - 1) (2 * p.K.cEff)) →
      ∀ F : Vec d → Vec d, VecMemLp (2 * d : ℕ) (eBall z (6 * S)) F →
      (∀ᵐ x ∂volume.restrict (eBall z (6 * S)), x ∈ obstacleSet Bs₂ → F x = 0) →
      ∀ (φ : Vec d → ℝ) (dφ : Vec d → Vec d),
        IsDirichletSolution (eBall z (6 * S)) A F (fun _ => 0) (fun _ => 0) (fun _ => 0) φ dφ →
        vecAvgLpNorm (2 * d : ℕ) (eBall z (4 * S))
            (vecIndicator (obstacleSet Bs₂)ᶜ (fun x => F x + matVecMul (A x) (dφ x))) ≤
          ENNReal.ofReal C * vecAvgLpNorm (2 * d : ℕ) (eBall z (6 * S)) F := by
  obtain ⟨κ, C, hC, hball⟩ := trialCap_gradient_ball hGradient hd
  obtain ⟨t, ht, hcover⟩ := trialCap_unit_cover d
  have hcard : (0 : ℝ) < t.card + 1 := by positivity
  refine ⟨κ, (t.card + 1) * C, mul_pos hcard hC, ?_⟩
  intro p hp n Bs₁ Bs₂ hpair U hU1 h12 z S hS A μ M hμ hA hnear F hF hFz φ dφ hsol
  have hsub : ∀ w ∈ t, eBall (z + S • w) (2 * S) ⊆ eBall z (6 * S) := by
    intro w hw x hx
    have h1 : vecEuclideanNorm (x - (z + S • w)) < 2 * S := hx
    have h2 : vecEuclideanNorm (S • w) ≤ S * 4 := by
      rw [vecEuclideanNorm_smul, abs_of_pos hS]
      exact mul_le_mul_of_nonneg_left (ht w hw) hS.le
    have he : x - z = (x - (z + S • w)) + S • w := by abel
    change vecEuclideanNorm (x - z) < 6 * S
    rw [he]
    refine (vecEuclideanNorm_add_le _ _).trans_lt ?_
    linarith only [h1, h2]
  have h := fun w (hw : w ∈ t) => hball p hp n Bs₁ Bs₂ hpair U hU1 h12 z (z + S • w) S hS
    (hsub w hw) A μ M hμ hA hnear F hF hFz φ dφ hsol
  have hcov : eBall z (4 * S) ⊆ ⋃ w ∈ t, eBall (z + S • w) S := by
    intro x hx
    have hx' : vecEuclideanNorm (x - z) < 4 * S := hx
    have hn : vecEuclideanNorm (S⁻¹ • (x - z)) < 4 := by
      rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hS), inv_mul_lt_iff₀ hS, mul_comm]
      exact hx'
    obtain ⟨w, hw, hxw⟩ := hcover _ hn
    refine mem_iUnion₂.mpr ⟨w, hw, ?_⟩
    have he : x - (z + S • w) = S • (S⁻¹ • (x - z) - w) := by
      rw [smul_sub, smul_inv_smul₀ hS.ne', sub_sub]
    change vecEuclideanNorm (x - (z + S • w)) < S
    rw [he, vecEuclideanNorm_smul, abs_of_pos hS]
    exact mul_lt_of_lt_one_right hS hxw
  have hvol : ∀ w ∈ t, volume (eBall (z + S • w) S) ≤ volume (eBall z (4 * S)) := by
    intro w _
    rw [volume_eBall_scale z (z + S • w) (show 0 < 4 * S by positivity) hS]
    refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr ?_)
    refine pow_le_one₀ (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith only [hS]
  have hopen : ∀ (x : Vec d) (r : ℝ), IsOpen (eBall x r) := fun x r =>
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  have hsum := trialCap_avgLpNorm_le_sum t (W := fun w => eBall (z + S • w) S)
    (B := eBall z (4 * S)) (hopen _ _).measurableSet
    (fun w _ => (hopen _ _).measurableSet) hcov hvol
    (q := ((2 * d : ℕ) : ℝ≥0∞)) (by exact_mod_cast (show 1 ≤ 2 * d by omega))
    (v := fun x => vecEuclideanNorm
      (vecIndicator (obstacleSet Bs₂)ᶜ (fun x => F x + matVecMul (A x) (dφ x)) x))
    (fun w hw => (h w hw).1)
  refine hsum.trans ((Finset.sum_le_sum fun w hw => (h w hw).2).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul hcard.le, mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith only [])

end IsotropicDrift.Construction

end
