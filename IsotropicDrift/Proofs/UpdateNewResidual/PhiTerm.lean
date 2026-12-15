/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.UpdatePartition.LatticeCurrent
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Proofs.UpdateNewResidual.Norms

/-!
# The term `a_n^{Z,t} Σ_z φ_z ∇η_z` of the new residual (Section 11)

Since `Σ_z ∇η_z = 0`, `Σ_z φ_z ∇η_z = Σ_z (φ_z - φ_{z₀}) ∇η_z`; with
`|φ_z - φ_{z₀}| ≤ b` on the support of the gradients, `Σ_z S|∇η_z| ≤ A` and `|a_n^{Z,t}| ≤ 2` there,
`S |a_n^{Z,t} Σ_z φ_z ∇η_z| ≤ 2 A b`.
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ} {ι : Type*}

/-- Elementary vector bound for the `φ`-term. -/
theorem newres_phi_term_le (M : Mat d) (S A b ϕ₀ : ℝ) (hS : 0 < S) (hb0 : 0 ≤ b)
    (ϕ : ι → ℝ) (D : ι → Vec d) (hfin : (Function.support D).Finite)
    (hsum0 : ∑ᶠ z, D z = 0) (hsumD : ∑ᶠ z, S * vecEuclideanNorm (D z) ≤ A)
    (hb : ∀ z, D z ≠ 0 → |ϕ z - ϕ₀| ≤ b) (hM : (∃ z, D z ≠ 0) → OpNormLe M 2) :
    S * vecEuclideanNorm (matVecMul M.transpose (∑ᶠ z, ϕ z • D z)) ≤ 2 * A * b := by
  classical
  have hsuppS : Function.support (fun z => S * vecEuclideanNorm (D z)) ⊆ Function.support D := by
    intro z hz hDz
    exact hz (by simp only [hDz, vecEuclideanNorm_eq_zero_iff.mpr rfl, mul_zero])
  have hsuppϕ : Function.support (fun z => ϕ z • D z) ⊆ Function.support D := by
    intro z hz hDz
    exact hz (by simp only [hDz, smul_zero])
  set t := hfin.toFinset with ht
  have hv : (∑ᶠ z, ϕ z • D z) = ∑ z ∈ t, (ϕ z - ϕ₀) • D z := by
    have h0 : ∑ z ∈ t, D z = 0 := by
      rw [← finsum_eq_sum_of_support_subset D (s := t) (fun z hz => hfin.mem_toFinset.mpr hz)]
      exact hsum0
    rw [finsum_eq_sum_of_support_subset _ (s := t) (fun z hz => hfin.mem_toFinset.mpr
      (hsuppϕ hz))]
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, h0, smul_zero, sub_zero]
  have hnorm : vecEuclideanNorm (∑ z ∈ t, (ϕ z - ϕ₀) • D z) ≤
      ∑ z ∈ t, b * vecEuclideanNorm (D z) := by
    refine (newres_norm_sum_le t _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [vecEuclideanNorm_smul]
    by_cases hz : D z = 0
    · simp [hz, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    · exact mul_le_mul_of_nonneg_right (hb z hz) (vecEuclideanNorm_nonneg _)
  have hsumt : ∑ z ∈ t, S * vecEuclideanNorm (D z) ≤ A := by
    rw [← finsum_eq_sum_of_support_subset (fun z => S * vecEuclideanNorm (D z)) (s := t)
      (fun z hz => hfin.mem_toFinset.mpr (hsuppS hz))]
    exact hsumD
  have hlast : S * vecEuclideanNorm (∑ z ∈ t, (ϕ z - ϕ₀) • D z) ≤ A * b := by
    calc _ ≤ S * ∑ z ∈ t, b * vecEuclideanNorm (D z) := mul_le_mul_of_nonneg_left hnorm hS.le
      _ = b * ∑ z ∈ t, S * vecEuclideanNorm (D z) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ b * A := mul_le_mul_of_nonneg_left hsumt hb0
      _ = _ := by ring
  rw [hv]
  by_cases hex : ∃ z, D z ≠ 0
  · have h2 := RoughGradient.vecEuclideanNorm_matVecMul_transpose_le (by norm_num) (hM hex)
      (∑ z ∈ t, (ϕ z - ϕ₀) • D z)
    calc _ ≤ S * (2 * vecEuclideanNorm (∑ z ∈ t, (ϕ z - ϕ₀) • D z)) :=
          mul_le_mul_of_nonneg_left h2 hS.le
      _ = 2 * (S * vecEuclideanNorm (∑ z ∈ t, (ϕ z - ϕ₀) • D z)) := by ring
      _ ≤ 2 * (A * b) := mul_le_mul_of_nonneg_left hlast (by norm_num)
      _ = _ := by ring
  · push Not at hex
    have h0 : ∑ z ∈ t, (ϕ z - ϕ₀) • D z = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [hex z, smul_zero]
    rw [h0, show matVecMul M.transpose 0 = 0 from Matrix.mulVec_zero _,
      vecEuclideanNorm_eq_zero_iff.mpr rfl, mul_zero]
    have hA0 : 0 ≤ A := by
      have : 0 ≤ ∑ᶠ z, S * vecEuclideanNorm (D z) :=
        finsum_nonneg fun z => mul_nonneg hS.le (vecEuclideanNorm_nonneg _)
      linarith only [this, hsumD]
    positivity

end IsotropicDrift.Construction

end
