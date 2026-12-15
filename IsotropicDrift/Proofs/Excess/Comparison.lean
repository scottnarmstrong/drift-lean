/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Foundations.CoarseGrained.Inversion
import IsotropicDrift.Foundations.CoarseGrainedMore.ReferenceScalar
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.EnergyCore.ExcessBudget
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Contraction.MeanProperties

/-! # Cube excess comparisons in Section 12 -/

public section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations Foundations.EnergyCore

variable {d : ℕ}

private theorem cube_coarseGrained_posDef {y : PDE.Vec d} {R : ℝ} (hR : 0 < R)
    {c : PDE.Vec d → PDE.Mat d} {A : Mat2 d} (hc : IsCGData (cube y R) c)
    (hA : IsCoarseGrainedMatrix (cube y R) c A) : A.PosDef := by
  obtain ⟨hO, hb, μ, M, hell⟩ := isCGData_iff_exists_ellipticOn.mp hc
  exact coarseGrained_posDef hO hb (Proofs.Contraction.cube_nonempty y hR) hell
    ((isCoarseGrainedMatrix_iff_isCoarseGrained A).mp hA)

private theorem abs_quadratic_le_of_ennreal_le {Aplus Aminus : Mat2 d} {σ B : ℝ}
    (hB : 0 ≤ B) {cost : ℝ≥0∞} {p q : PDE.Vec d}
    (hcost : cost ≤ ENNReal.ofReal B) (hD : 0 ≤ loadEnergy σ p q) {factor : ℝ}
    (hf : 0 ≤ factor)
    (h : ENNReal.ofReal |vec2 p q ⬝ᵥ ((Aplus - Aminus) *ᵥ vec2 p q)| ≤
      ENNReal.ofReal (factor * loadEnergy σ p q) * cost) :
    |vec2 p q ⬝ᵥ ((Aplus - Aminus) *ᵥ vec2 p q)| ≤ (factor * B) * loadEnergy σ p q := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hf hB) hD)).mp
  calc
    _ ≤ ENNReal.ofReal (factor * loadEnergy σ p q) * ENNReal.ofReal B :=
      h.trans (mul_le_mul_right hcost _)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hf hD), mul_right_comm]

private theorem load_energy_nonneg {σ : ℝ} (hσ : 0 < σ) (p q : PDE.Vec d) :
    0 ≤ loadEnergy σ p q := by
  rw [loadEnergy, vec2_eq_sumElim]
  change 0 ≤ Sum.elim p q ⬝ᵥ (Foundations.bSigma σ *ᵥ Sum.elim p q)
  rw [Foundations.dotProduct_bSigma_mulVec]
  exact add_nonneg (mul_nonneg hσ.le (Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)))
    (mul_nonneg (inv_nonneg.mpr hσ.le) (Finset.sum_nonneg fun i _ => mul_self_nonneg (q i)))

/-- The comparison at Section 12, from the extended-real gauge estimate to the new excess. -/
theorem next_side_excess_of_gauge_bound {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (n : ℕ) {y : PDE.Vec d} {R σ : ℝ}
    (hR : 0 < R) (hσ : 0 < σ) {aplus aminus : PDE.Vec d → PDE.Mat d}
    {Aplus : Mat2 d} (hplus : IsCGData (cube y R) aplus)
    (hAplus : IsCoarseGrainedMatrix (cube y R) aplus Aplus)
    (hminus : ExcessAtMost (cube y R) aminus σ (S.eps (n + 1) / 8))
    {factor B : ℝ} (hf : 0 ≤ factor) (hB : 0 ≤ B)
    (hbudget : factor * B ≤ S.eps (n + 1) / 2)
    {cost : ℝ≥0∞} (hcost : cost ≤ ENNReal.ofReal B)
    (h : ∀ Aminus, IsCoarseGrainedMatrix (cube y R) aminus Aminus →
      ∀ p q : PDE.Vec d,
        ENNReal.ofReal |vec2 p q ⬝ᵥ ((Aplus - Aminus) *ᵥ vec2 p q)| ≤
          ENNReal.ofReal (factor * loadEnergy σ p q) * cost) :
    ExcessAtMost (cube y R) aplus σ (S.eps (n + 1)) := by
  obtain ⟨hminus, Aminus, hAminus, hold⟩ := hminus
  exact ⟨hplus, Aplus, hAplus,
    matrixExcess_next_side S n (cube_coarseGrained_posDef hR hplus hAplus)
      (cube_coarseGrained_posDef hR hminus hAminus) hσ (mul_nonneg hf hB)
      hbudget hold (fun p q =>
        abs_quadratic_le_of_ennreal_le hB hcost (load_energy_nonneg hσ p q) hf
          (h Aminus hAminus p q))⟩

/-- The comparison at Section 12, including the change of reference scalar. -/
theorem previous_side_excess_of_gauge_bound (p : ConstructionParams d) (n k : ℕ)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) {y : PDE.Vec d} {R σ σ' : ℝ}
    (hR : 0 < R) (hσ : 0 < σ) (hσ' : 0 < σ')
    (hσshift : |Real.log (σ' / σ)| ≤ 4 * p.S.eps n)
    {aplus aminus : PDE.Vec d → PDE.Mat d} {Aplus : Mat2 d}
    (hplus : IsCGData (cube y R) aplus)
    (hAplus : IsCoarseGrainedMatrix (cube y R) aplus Aplus)
    (hminus : ExcessAtMost (cube y R) aminus σ (p.epsLadder n (k - 1)))
    {factor B : ℝ} (hf : 0 ≤ factor) (hB : 0 ≤ B)
    (hbudget : factor * B ≤ p.S.eps n / 2)
    {cost : ℝ≥0∞} (hcost : cost ≤ ENNReal.ofReal B)
    (h : ∀ Aminus, IsCoarseGrainedMatrix (cube y R) aminus Aminus →
      ∀ u v : PDE.Vec d,
        ENNReal.ofReal |vec2 u v ⬝ᵥ ((Aplus - Aminus) *ᵥ vec2 u v)| ≤
          ENNReal.ofReal (factor * loadEnergy σ u v) * cost) :
    ExcessAtMost (cube y R) aplus σ' (p.epsLadder (n + 1) k) := by
  obtain ⟨hminus, Aminus, hAminus, hold⟩ := hminus
  exact ⟨hplus, Aplus, hAplus,
    matrixExcess_previous_side p n k hk₁ hk₂ (cube_coarseGrained_posDef hR hplus hAplus)
      (cube_coarseGrained_posDef hR hminus hAminus) hσ hσ' (mul_nonneg hf hB)
      hbudget hσshift hold (fun u v =>
        abs_quadratic_le_of_ennreal_le hB hcost (load_energy_nonneg hσ u v) hf
          (h Aminus hAminus u v))⟩

end IsotropicDrift.Construction

end
