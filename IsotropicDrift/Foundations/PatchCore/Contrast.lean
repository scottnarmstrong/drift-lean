/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import IsotropicDrift.Foundations.RoughGradient.Algebra

/-!
# Small contrast of the ungauged coefficient

The normalized ellipticity premises of Section 11 give the
perturbative matrix estimate invoked at Section 11.
-/

public section

open MeasureTheory

namespace IsotropicDrift.Foundations.PatchCore

open Construction PDE Matrix

variable {d : ℕ}

private theorem patch_matrix_isUnit (a : Mat d)
    (h : ∀ x : Vec d, vecNormSq x ≤ vecDot x (matVecMul a x)) : IsUnit a := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  have hw : a *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
  have hxy := h (x - y)
  change vecNormSq (x - y) ≤ (x - y) ⬝ᵥ (a *ᵥ (x - y)) at hxy
  rw [hw, dotProduct_zero] at hxy
  exact sub_eq_zero.mp (vecNormSq_eq_zero (le_antisymm hxy (vecNormSq_nonneg _)))

/-- The two normalized quadratic-form bounds give the operator estimate
required in Section 11. The estimate `√c₀` implies the printed
allowance `2√c₀` from Appendix A. -/
theorem patch_matrix_opNormLe_sub_one (a : Mat d) {c₀ : ℝ} (hc : 0 ≤ c₀)
    (hc' : c₀ ≤ 1) (hl : ∀ x : Vec d, vecNormSq x ≤ vecDot x (matVecMul a x))
    (hu : ∀ x : Vec d, (1 + c₀)⁻¹ * vecNormSq x ≤ vecDot x (matVecMul a⁻¹ x)) :
    OpNormLe (a - 1) (Real.sqrt c₀) := by
  intro x
  let y := matVecMul a x
  have hh : IsUnit a.det := (Matrix.isUnit_iff_isUnit_det a).mp (patch_matrix_isUnit a hl)
  have hy : matVecMul a⁻¹ y = x := by
    change a⁻¹ *ᵥ (a *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hh, Matrix.one_mulVec]
  have h := hu y
  rw [hy, vecDot_comm y x, inv_mul_eq_div] at h
  have htop : vecNormSq y ≤ (1 + c₀) * vecDot x y := by
    have hc₁ : 0 < 1 + c₀ := by linarith only [hc]
    exact ((div_le_iff₀ hc₁).mp h).trans_eq (mul_comm _ _)
  have hsub : matVecMul (a - 1) x = y - x := by
    change (a - 1) *ᵥ x = a *ᵥ x - x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hexpand : vecNormSq (y - x) =
      vecNormSq y - 2 * vecDot x y + vecNormSq x := by
    change (y - x) ⬝ᵥ (y - x) = y ⬝ᵥ y - 2 * (x ⬝ᵥ y) + x ⬝ᵥ x
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x]
    ring
  have hsq : vecNormSq (y - x) ≤ c₀ * vecNormSq x := by
    rw [hexpand]
    calc
      _ ≤ (1 + c₀) * vecDot x y - 2 * vecDot x y + vecNormSq x := by
        linarith only [htop]
      _ = (c₀ - 1) * vecDot x y + vecNormSq x := by ring
      _ ≤ (c₀ - 1) * vecNormSq x + vecNormSq x :=
        add_le_add_left (mul_le_mul_of_nonpos_left (hl x) (sub_nonpos.mpr hc')) _
      _ = _ := by ring
  rw [hsub, vecEuclideanNorm, vecEuclideanNorm, ← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt hsq

/-- The transposed ungauged coefficient of Section 11 has the same
operator estimate on the patch ball. -/
theorem patch_ungauged_transpose_contrast {p : ConstructionParams d} {C : ℝ} {n tr : ℕ}
    {H : Set (Label d)} {D : Hole d} {a : Vec d → Mat d} {ρ : Vec d → ℝ}
    {Dρ : Vec d → Vec d} {h : Vec d → Mat d} {Dh : Fin d → Fin d → Vec d → Vec d}
    (hp : PatchHyp p C n H tr D a ρ Dρ h Dh) :
    ∀ᵐ x ∂volume.restrict (eBall D.rootCenter (1.8 * D.rootRadius)),
      OpNormLe ((a x).transpose - 1) (Real.sqrt p.K.c0) := by
  filter_upwards [hp.2.1] with x hx
  have hc' : p.K.c0 ≤ 1 := p.K.c0_le.trans (by norm_num)
  have h := patch_matrix_opNormLe_sub_one (a x) p.K.c0_pos.le hc'
    (fun v => (hx v).1) (fun v => (hx v).2)
  simpa only [OpNormLe, Matrix.transpose_sub, Matrix.transpose_one] using
    RoughGradient.vecEuclideanNorm_matVecMul_transpose_le (Real.sqrt_nonneg _) h

end IsotropicDrift.Foundations.PatchCore
