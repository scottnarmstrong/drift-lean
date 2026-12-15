/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletCore.FormEnergy
public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.RoughDrift.Defs
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower
import PDEFoundation.Ambient.EllipticNormalization
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The energy norm of the zero-trace difference

The paper, Section 15:
`‖s_c^{1/2} ∇(V - G)‖ ≤ E_c(V)^{1/2} + 2‖∇G‖`.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction IsotropicDrift.Foundations.DirichletCore
open IsotropicDrift.Foundations.Truncation

namespace IsotropicDrift.Foundations.DirichletDual

variable {d : ℕ} {U : Set (Vec d)}

private theorem formMagnitude_bound_two {S : Mat d} {v : Vec d}
    (h : vecEuclideanNorm (matVecMul S v) ≤ 2 * vecEuclideanNorm v) :
    formMagnitude S v ≤ 2 * vecEuclideanNorm v := by
  apply (Real.sqrt_le_left (mul_nonneg two_pos.le (vecEuclideanNorm_nonneg _))).mpr
  exact ((le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)).trans
    ((mul_le_mul_of_nonneg_left h (vecEuclideanNorm_nonneg _)).trans (by
      nlinarith only [sq_nonneg (vecEuclideanNorm v)]))

/-- The energy norm of the gradient of a lift is at most twice its Euclidean norm. -/
theorem eLpNorm_formMagnitude_lift_le {U : Set (Vec d)} (hU : IsOpen U) {P : Set (Vec d)}
    (hP : IsOpen P) {c : Vec d → Mat d} {k B : ℝ} (hk : 0 < k)
    (hc : RoughDrift.IsBoundedCoercive c U k B)
    (hOff : ∀ᵐ x ∂volume.restrict (U \ P),
      (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
        3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2)
    (G : H1Function U) (hG₀ : ∀ᵐ x ∂volume.restrict (U ∩ P), G.grad x = 0) :
    (eLpNorm (fun x => formMagnitude (symmPart (c x)) (G.grad x)) 2 (volume.restrict U)).toReal ≤
      2 * Real.sqrt (∫ x in U, vecNormSq (G.grad x)) := by
  have hOut : ∀ᵐ x ∂volume.restrict U, x ∈ U \ P →
      (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
        3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2 :=
    ae_restrict_of_ae ((ae_restrict_iff' (hU.measurableSet.diff hP.measurableSet)).mp hOff)
  have hZero : ∀ᵐ x ∂volume.restrict U, x ∈ U ∩ P → G.grad x = 0 :=
    ae_restrict_of_ae ((ae_restrict_iff' (hU.inter hP).measurableSet).mp hG₀)
  let A_G := fun x => formMagnitude (symmPart (c x)) (G.grad x)
  have hA_G := (memLp_formMagnitude_energy hc hk.le G.gradMemL2).1
  have hp : ∀ᵐ x ∂volume.restrict U, ‖A_G x‖ ≤ 2 * ‖vecEuclideanNorm (G.grad x)‖ := by
    filter_upwards [hOut, hZero, ae_restrict_mem hU.measurableSet] with x ho hz hx
    have hAG : 0 ≤ A_G x := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg hAG, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    by_cases hpx : x ∈ P
    · change formMagnitude (symmPart (c x)) (G.grad x) ≤ _
      rw [hz ⟨hx, hpx⟩]
      simp [formMagnitude, vecDot, vecEuclideanNorm, vecNormSq]
    · exact formMagnitude_bound_two ((ho ⟨hx, hpx⟩).2 _)
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hA_G.aestronglyMeasurable hp 2
  have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2))
    G.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_ne_top
  have ht := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at ht
  exact ht.trans_eq (congrArg (2 * ·)
    (euclideanFieldLpNormOn_two_eq_sqrt_setIntegral_vecNormSq G.gradMemL2))

/-- `‖s_c^{1/2} ∇(V - G)‖ ≤ E_c(V)^{1/2} + 2‖∇G‖`. -/
theorem eLpNorm_formMagnitude_diff_le {U : Set (Vec d)} (hU : IsOpen U) {P : Set (Vec d)}
    (hP : IsOpen P) {c : Vec d → Mat d} {k B : ℝ} (hk : 0 < k)
    (hc : RoughDrift.IsBoundedCoercive c U k B)
    (hOff : ∀ᵐ x ∂volume.restrict (U \ P),
      (∀ v : Vec d, vecEuclideanNorm v + vecEuclideanNorm (matVecMul (c x) v) ≤
        3 * formMagnitude (symmPart (c x)) v) ∧ OpNormLe (symmPart (c x)) 2)
    (G V w : H1Function U) (hG₀ : ∀ᵐ x ∂volume.restrict (U ∩ P), G.grad x = 0)
    (hwD : ∀ᵐ x ∂volume.restrict U, w.grad x = V.grad x - G.grad x) :
    MemLp (fun x => formMagnitude (symmPart (c x)) (w.grad x)) 2 (volume.restrict U) ∧
    (eLpNorm (fun x => formMagnitude (symmPart (c x)) (w.grad x)) 2 (volume.restrict U)).toReal ≤
      Real.sqrt (∫ x in U, vecDot (V.grad x) (matVecMul (symmPart (c x)) (V.grad x))) +
        2 * Real.sqrt (∫ x in U, vecNormSq (G.grad x)) := by
  have hA_G := (memLp_formMagnitude_energy hc hk.le G.gradMemL2).1
  have hVm := memLp_formMagnitude_energy hc hk.le V.gradMemL2
  have ha := (memLp_formMagnitude_energy hc hk.le w.gradMemL2).1
  refine ⟨ha, ?_⟩
  have hGb := eLpNorm_formMagnitude_lift_le hU hP hk hc hOff G hG₀
  have hneg : MemVectorL2On U (fun x => -G.grad x) := fun j => (G.gradMemL2 j).neg
  have hh := formMagnitude_eLpNorm_add_le hc hk V.gradMemL2 hneg
  have he : (fun x => formMagnitude (symmPart (c x)) (w.grad x)) =ᵐ[volume.restrict U]
      (fun x => formMagnitude (symmPart (c x)) (V.grad x + -G.grad x)) := by
    filter_upwards [hwD] with x hx
    rw [← sub_eq_add_neg, hx]
  have hnegF : (fun x => formMagnitude (symmPart (c x)) (-G.grad x)) =
      fun x => formMagnitude (symmPart (c x)) (G.grad x) := by
    funext x
    rw [← neg_one_smul ℝ (G.grad x), formMagnitude_smul, abs_neg, abs_one, one_mul]
  rw [← eLpNorm_congr_ae he, hnegF] at hh
  have hfin := ENNReal.add_ne_top.mpr ⟨hVm.1.eLpNorm_ne_top, hA_G.eLpNorm_ne_top⟩
  have ht := ENNReal.toReal_mono hfin hh
  rw [ENNReal.toReal_add hVm.1.eLpNorm_ne_top hA_G.eLpNorm_ne_top, hVm.2] at ht
  exact ht.trans (add_le_add le_rfl hGb)

end IsotropicDrift.Foundations.DirichletDual
