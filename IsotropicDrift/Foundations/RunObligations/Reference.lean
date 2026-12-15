/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic

/-!
# Uniqueness of the reference scalar of a mean (Section 3, Section 4)
-/

public section

open MeasureTheory Matrix

namespace IsotropicDrift.Construction

private theorem meanCoarseGrained_unique {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Set (PDE.Vec d)} {c : Ω → PDE.Vec d → PDE.Mat d} {X Y : Mat2 d}
    (hX : IsMeanCoarseGrained P Q c X) (hY : IsMeanCoarseGrained P Q c Y) : X = Y := by
  obtain ⟨A, hA, _, rfl⟩ := hX
  obtain ⟨B, hB, _, rfl⟩ := hY
  have heq : A =ᵐ[P] B := by
    filter_upwards [hA, hB] with ω ha hb
    exact (Foundations.isCoarseGrainedMatrix_iff_isCoarseGrained _).mp ha |>.unique
      ((Foundations.isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hb)
  ext i j
  exact integral_congr_ae (heq.mono fun ω h => congrArg (fun M : Mat2 d => M i j) h)

private theorem referenceScalar_unique {d : ℕ} (hd : 3 ≤ d) {X : Mat2 d} {σ σ' : ℝ}
    (h : IsReferenceScalar X σ) (h' : IsReferenceScalar X σ') : σ = σ' := by
  obtain ⟨a, b, _, _, ha, hb, rfl⟩ := h
  obtain ⟨a', b', _, _, ha', hb', rfl⟩ := h'
  let i : Fin d := ⟨0, by omega⟩
  have ea := congrArg (fun M : PDE.Mat d => M i i) (ha.symm.trans ha')
  have eb := congrArg (fun M : PDE.Mat d => M i i) (hb.symm.trans hb')
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at ea eb
  rw [ea, eb]

/-- The mean on a fixed cube determines at most one reference scalar (Section 3, Section 4). -/
theorem IsMeanReferenceScalar.unique {d : ℕ} (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Set (PDE.Vec d)} {c : Ω → PDE.Vec d → PDE.Mat d} {σ σ' : ℝ}
    (h : IsMeanReferenceScalar P Q c σ) (h' : IsMeanReferenceScalar P Q c σ') : σ = σ' := by
  obtain ⟨X, hX, hσ⟩ := h
  obtain ⟨Y, hY, hσ'⟩ := h'
  rw [← meanCoarseGrained_unique hX hY] at hσ'
  exact referenceScalar_unique hd hσ hσ'

end IsotropicDrift.Construction

end
