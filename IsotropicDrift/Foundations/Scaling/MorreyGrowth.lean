/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Scaling.Affine
public import Ch4Statements.ExistsMorreyGrowthConstant

/-! # Morrey growth on balls

The normalized radius in EllipticRegularityLean's Morrey growth theorem is removed, with the
same Hölder constant in physical coordinates.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.Scaling

open PDE MeasureTheory
open scoped ENNReal

variable {d : ℕ}

private theorem morrey_growth_scale {R s α : ℝ} (hR : 0 < R) (hs : 0 < s) :
    (R ^ d)⁻¹ * (R * s) ^ ((d : ℝ) - 2 + 2 * α) =
      (R ^ (α - 1)) ^ 2 * s ^ ((d : ℝ) - 2 + 2 * α) := by
  rw [Real.mul_rpow hR.le hs.le, ← mul_assoc, ← Real.rpow_natCast,
    ← Real.rpow_neg hR.le, ← Real.rpow_add hR, ← Real.rpow_natCast,
    ← Real.rpow_mul hR.le]
  congr 2
  ring

/-- Dirichlet growth on all interior balls of radii at most half the outer
radius implies a Euclidean Hölder representative on the half ball. -/
theorem exists_morrey_growth_on_ball (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α K : ℝ), 0 < α → α ≤ 1 → 0 ≤ K →
      ∀ (c : Vec d) (R : ℝ), 0 < R →
      ∀ u : H1Function (euclideanBall c R),
      (∀ x ∈ euclideanBall c (R / 2), ∀ s : ℝ, 0 < s → s ≤ R / 2 →
        ∫ y in euclideanBall x s, vecNormSq (u.grad y) ≤ K * s ^ ((d : ℝ) - 2 + 2 * α)) →
        ∃ (v : Vec d → ℝ) (M : ℝ), v =ᵐ[volumeOn (euclideanBall c (R / 2))] u.toFun ∧
          0 ≤ M ∧ EuclideanHolderSeminormLE (euclideanBall c (R / 2)) v α M ∧
          M ≤ C * α⁻¹ * Real.sqrt K := by
  obtain ⟨C, hC, hunit⟩ := exists_morrey_growth_constant d hd
  refine ⟨C, hC, ?_⟩
  intro α K hα hα₁ hK c R hR u hg
  let q := R⁻¹
  let b := -(q • c)
  have hq : 0 < q := inv_pos.mpr hR
  have hD : affineDomain b q (euclideanBall c R) = euclideanBall (0 : Vec d) 1 := by
    rw [← translateSet_smul_unitBall c hR]
    exact affineDomain_inverse _ c hR
  let w := castH1 hD (affineH1 u b hq)
  have hT (x : Vec d) : q⁻¹ • (x - b) = R • x + c := by
    dsimp only [b, q]
    rw [inv_inv, sub_neg_eq_add, smul_add, smul_inv_smul₀ hR.ne']
  have hhalf : affineDomain c R (euclideanBall (0 : Vec d) (1 / 2)) =
      euclideanBall c (R / 2) := by
    rw [affineDomain_ball c 0 hR (by norm_num), smul_zero, zero_add, mul_one_div]
  have hKh : 0 ≤ K * (R ^ (α - 1)) ^ 2 := mul_nonneg hK (sq_nonneg _)
  obtain ⟨v, M, hvae, hM, hv, hMC⟩ := hunit α _ hα hα₁ hKh w (by
    intro x hx s hs hsr
    have hx' : R • x + c ∈ euclideanBall c (R / 2) := by
      rw [← hhalf, mem_affineDomain_iff hR.ne', add_sub_cancel_right,
        inv_smul_smul₀ hR.ne']
      exact hx
    have hphys := hg (R • x + c) hx' (R * s) (mul_pos hR hs) (by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left hsr hR.le)
    simp only [w, castH1_grad, affineH1_grad, hT]
    rw [setIntegral_comp_affine c hR (fun y => vecNormSq (u.grad y)),
      affineDomain_ball c x hR hs]
    calc
      _ ≤ (R ^ d)⁻¹ * (K * (R * s) ^ ((d : ℝ) - 2 + 2 * α)) :=
        mul_le_mul_of_nonneg_left hphys (by positivity)
      _ = _ := by
        rw [mul_left_comm, morrey_growth_scale hR hs]
        ring)
  have haff := measurePreserving_affineInv c hR (euclideanBall (0 : Vec d) (1 / 2))
  have hsmall : v =ᵐ[ENNReal.ofReal (R ^ d) •
      volumeOn (euclideanBall (0 : Vec d) (1 / 2))] w.toFun :=
    Measure.ae_smul_measure hvae _
  have hback := haff.quasiMeasurePreserving.ae_eq_comp hsmall
  rw [hhalf] at hback
  let N := R ^ (1 - α) * M
  refine ⟨fun x => R * v (R⁻¹ • (x - c)), N, ?_, by positivity, ?_, ?_⟩
  · filter_upwards [hback] with x hx
    change v (R⁻¹ • (x - c)) = w.toFun (R⁻¹ • (x - c)) at hx
    rw [hx]
    simp only [w, castH1_toFun, affineH1_toFun, hT]
    rw [smul_inv_smul₀ hR.ne',
      sub_add_cancel, show q = R⁻¹ by rfl, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  · intro x hx y hy
    rw [← hhalf, mem_affineDomain_iff hR.ne'] at hx hy
    have hxy := hv _ hx _ hy
    have hs : R⁻¹ • (x - c) - R⁻¹ • (y - c) = R⁻¹ • (x - y) := by
      rw [← smul_sub]
      congr 1
      abel
    rw [hs, vecEuclideanNorm_smul, abs_of_pos hq,
      Real.mul_rpow hq.le (vecEuclideanNorm_nonneg _)] at hxy
    change |R * v (R⁻¹ • (x - c)) - R * v (R⁻¹ • (y - c))| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hR]
    calc
      _ ≤ R * (M * ((R⁻¹) ^ α * vecEuclideanNorm (x - y) ^ α)) :=
        mul_le_mul_of_nonneg_left hxy hR.le
      _ = _ := by
        have he : R * (R⁻¹) ^ α = R ^ (1 - α) := by
          rw [Real.inv_rpow hR.le, Real.rpow_sub hR, Real.rpow_one, div_eq_mul_inv]
        dsimp only [N]
        rw [← he]
        ring
  · have he : R ^ (1 - α) * R ^ (α - 1) = 1 := by
      rw [← Real.rpow_add hR, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
    rw [Real.sqrt_mul hK, Real.sqrt_sq (Real.rpow_nonneg hR.le _)] at hMC
    calc
      N ≤ R ^ (1 - α) * (C * α⁻¹ * (Real.sqrt K * R ^ (α - 1))) :=
        mul_le_mul_of_nonneg_left hMC (Real.rpow_nonneg hR.le _)
      _ = (R ^ (1 - α) * R ^ (α - 1)) * (C * α⁻¹ * Real.sqrt K) := by ring
      _ = _ := by rw [he, one_mul]

end IsotropicDrift.Foundations.Scaling
