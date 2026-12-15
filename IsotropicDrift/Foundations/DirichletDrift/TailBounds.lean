/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletDrift.CutoffTail
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower

/-!
# The cutoff tail

The paper, Section 15. If `|z| ≤ 2Γ` and the cutoff `ψ` is one
off the fourfold cover, then `‖z ∇ψ‖` and `‖(1-ψ) z‖` are bounded by the volume of the cover.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Foundations.DirichletDrift

variable {d : ℕ} {U : Set (Vec d)}

/-- Bounds for `Y = ‖z ∇ψ‖` and for `‖z - ψ z‖` in terms of the cover radius `Θ`. -/
theorem cutoff_tail_bounds (z : H10Function U) {ψ : Vec d → ℝ} {rs : ℝ} (hrs : 0 < rs)
    (centers : Finset (Vec d)) (hψ : EucLip rs⁻¹ ψ) (hRange : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hgle : ∀ x, vecEuclideanNorm (classicalGradient ψ x) ≤ rs⁻¹)
    (hone : ∀ x ∉ (⋃ o ∈ centers, eBall o (4 * rs)), ψ x = 1)
    (hYm : AEStronglyMeasurable (fun x => |z.toFun x| * vecEuclideanNorm (classicalGradient ψ x))
      (volume.restrict U))
    {Γ : ℝ} (hΓ0 : 0 ≤ Γ)
    (hΓ : centers.Nonempty → ∀ᵐ x ∂volume.restrict U, |z.toFun x| ≤ 2 * Γ) :
    (eLpNorm (fun x => |z.toFun x| * vecEuclideanNorm (classicalGradient ψ x)) 2
        (volume.restrict U)).toReal ≤
      2 * Γ * (rs⁻¹ * Real.sqrt (centers.card * ((volume (eBall (0 : Vec d) 1)).toReal *
        (4 * rs) ^ d))) ∧
    (eLpNorm (fun x => z.toFun x - ψ x * z.toFun x) 2 (volume.restrict U)).toReal ≤
      2 * Γ * Real.sqrt (centers.card * ((volume (eBall (0 : Vec d) 1)).toReal *
        (4 * rs) ^ d)) := by
  have hinv : 0 ≤ rs⁻¹ := inv_nonneg.mpr hrs.le
  have hin (P : Vec d → Prop) (hP : ∀ x, x ∈ (⋃ o ∈ centers, eBall o (4 * rs)) → |z.toFun x| ≤ 2 * Γ → P x) :
      ∀ᵐ x ∂volume.restrict U, x ∈ (⋃ o ∈ centers, eBall o (4 * rs)) → P x := by
    by_cases hne : centers.Nonempty
    · filter_upwards [hΓ hne] with x hx hxB using hP x hxB hx
    · have : centers = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      exact Filter.Eventually.of_forall fun x hx => by simp [this] at hx
  constructor
  · have h := eLpNorm_cover_le centers hrs (U := U) (f := fun x => |z.toFun x| *
      vecEuclideanNorm (classicalGradient ψ x)) (γ := rs⁻¹ * (2 * Γ)) (mul_nonneg hinv (by linarith only [hΓ0])) hYm
      (Filter.Eventually.of_forall fun x hx => by
        have h1 := classicalGradient_eq_zero_of_eq_one (fun y => (hRange y).2) (hone x hx)
        simp [h1, vecEuclideanNorm_eq_zero_iff.mpr rfl])
      (hin _ fun x _ hz => by
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (vecEuclideanNorm_nonneg _))]
        calc _ ≤ (2 * Γ) * rs⁻¹ :=
              mul_le_mul hz (hgle x) (vecEuclideanNorm_nonneg _) (by linarith only [hΓ0])
          _ = _ := mul_comm _ _)
    calc _ ≤ _ := h
      _ = _ := by ring
  · have hm : AEStronglyMeasurable (fun x => z.toFun x - ψ x * z.toFun x) (volume.restrict U) :=
      z.toH1Function.memL2.aestronglyMeasurable.sub
        (((hψ.continuous hinv).aestronglyMeasurable).mul z.toH1Function.memL2.aestronglyMeasurable)
    exact eLpNorm_cover_le centers hrs (U := U) (f := fun x => z.toFun x - ψ x * z.toFun x)
      (γ := 2 * Γ) (by linarith only [hΓ0]) hm
      (Filter.Eventually.of_forall fun x hx => by simp [hone x hx])
      (hin _ fun x _ hz => by
        have h0 := hRange x
        have : z.toFun x - ψ x * z.toFun x = (1 - ψ x) * z.toFun x := by ring
        rw [this, abs_mul, abs_of_nonneg (by linarith only [h0.2])]
        calc _ ≤ 1 * |z.toFun x| :=
              mul_le_mul_of_nonneg_right (by linarith only [h0.1]) (abs_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact hz)

end IsotropicDrift.Foundations.DirichletDrift
