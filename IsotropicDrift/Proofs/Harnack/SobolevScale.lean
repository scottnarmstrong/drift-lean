/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
public import IsotropicDrift.Frozen.Defs.EBall
import IsotropicDrift.Foundations.Scaling.Affine
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# Scaling the compact-test Sobolev estimate

Both sides of Section 9 acquire the same Jacobian factor under
dilation. The exterior sets are pulled back from the physical coordinates.
-/

public section

open PDE Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.Scaling

variable {d : ℕ}

private theorem sobolev_scale_factor (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal s * ENNReal.ofReal (s ^ d) ^ (1 / (sobolevTwoStar d : ℝ≥0∞)).toReal =
      ENNReal.ofReal (s ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal := by
  have hexp : (1 / (sobolevTwoStar d : ℝ≥0∞)).toReal = ((d : ℝ) - 2) / (2 * d) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.coe_toReal, one_div,
      inv_sobolevTwoStar hd, NNReal.coe_inv, NNReal.coe_ofNat]
    field_simp
  have hid : 1 + (d : ℝ) * (((d : ℝ) - 2) / (2 * d)) = (d : ℝ) * (1 / 2) := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp
    ring
  rw [hexp, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_pos (pow_pos hs d), ENNReal.ofReal_rpow_of_pos (pow_pos hs d),
    ← ENNReal.ofReal_mul hs.le, ← Real.rpow_natCast_mul hs.le, ← Real.rpow_natCast_mul hs.le]
  congr 1
  nth_rw 1 [← Real.rpow_one s]
  rw [← Real.rpow_add hs, hid]

private theorem affineDomain_preimage_smul (V : Set (Vec d)) {s : ℝ} (hs : 0 < s) :
    affineDomain (0 : Vec d) s ((fun x : Vec d => s • x) ⁻¹' V) = V := by
  ext x
  rw [mem_affineDomain_iff hs.ne']
  change s • (s⁻¹ • (x - 0)) ∈ V ↔ x ∈ V
  rw [sub_zero, smul_inv_smul₀ hs.ne']

/-- The estimate in physical coordinates implies the unit-scale hypothesis
`hStep1Sobolev` of `harnack_core` with the same constant. -/
theorem harnack_unit_sobolev (hd : 3 ≤ d) {s CS : ℝ} (hs : 0 < s) {E F : Set (Vec d)}
    (hE : E ⊆ eBall 0 (2 * s)) (hF : F ⊆ eBall 0 (2 * s))
    (hSob : ∀ f : H1Function (eBall (0 : Vec d) (2 * s)),
      HasCompactSupport f.toFun → tsupport f.toFun ⊆ eBall 0 (2 * s) →
        eLpNorm f.toFun (sobolevTwoStar d) (volume.restrict E) ≤
          ENNReal.ofReal CS * euclideanFieldELpNormOn F 2 f.grad) :
    ∀ f : H1Function (eBall (0 : Vec d) 2), HasCompactSupport f.toFun → tsupport f.toFun ⊆ eBall 0 2 →
      eLpNorm f.toFun (sobolevTwoStar d) (volume.restrict ((fun x : Vec d => s • x) ⁻¹' E)) ≤
        ENNReal.ofReal CS * euclideanFieldELpNormOn ((fun x : Vec d => s • x) ⁻¹' F) 2 f.grad := by
  intro f hfc hfs
  let E₁ := (fun x : Vec d => s • x) ⁻¹' E
  let F₁ := (fun x : Vec d => s • x) ⁻¹' F
  have hU : affineDomain (0 : Vec d) s (eBall 0 2) = eBall 0 (2 * s) := by
    rw [Foundations.HarnackCore.eBall_eq_euclideanBall _ (by norm_num : (0 : ℝ) < 2),
      affineDomain_ball _ _ hs (by norm_num),
      Foundations.HarnackCore.eBall_eq_euclideanBall _ (by positivity : 0 < 2 * s)]
    simp only [smul_zero, add_zero, mul_comm s]
  have hsub (A : Set (Vec d)) (hA : A ⊆ eBall 0 (2 * s)) :
      (fun x : Vec d => s • x) ⁻¹' A ⊆ eBall 0 2 := by
    intro x hx
    have ha := hA hx
    change vecEuclideanNorm (s • x - 0) < 2 * s at ha
    change vecEuclideanNorm (x - 0) < 2
    rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos hs, mul_comm s] at ha
    rw [sub_zero]
    exact (mul_lt_mul_iff_left₀ hs).mp ha
  let w := castH1 hU (affineH1 f 0 hs)
  have hw : w.toFun = fun x => s * f.toFun (s⁻¹ • x) := by
    funext x
    rw [castH1_toFun, affineH1_toFun, sub_zero]
  have hDw : w.grad = fun x => f.grad (s⁻¹ • (x - 0)) := by
    funext x
    rw [castH1_grad, affineH1_grad]
  have hws : tsupport w.toFun ⊆ eBall 0 (2 * s) := by
    rw [hw, tsupport]
    have hc : IsClosed ((fun x : Vec d => s⁻¹ • x) ⁻¹' tsupport f.toFun) :=
      isClosed_closure.preimage (continuous_const_smul _)
    have hS : Function.support (fun x => s * f.toFun (s⁻¹ • x)) ⊆
        (fun x : Vec d => s⁻¹ • x) ⁻¹' tsupport f.toFun := by
      intro x hx
      apply subset_closure
      intro hz
      exact hx (mul_eq_zero_of_right _ hz)
    apply (closure_minimal hS hc).trans
    intro x hx
    have hh := hfs hx
    change vecEuclideanNorm (s⁻¹ • x - 0) < 2 at hh
    change vecEuclideanNorm (x - 0) < 2 * s
    rwa [sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul,
      div_lt_iff₀ hs, ← sub_zero x] at hh
  have hwc : HasCompactSupport w.toFun := by
    rw [hw]
    exact (hfc.comp_smul (inv_ne_zero hs.ne')).smul_left (f := fun _ => s)
  have hWe := (f.memL2.mono_measure (Measure.restrict_mono_set _ (hsub E hE))).aestronglyMeasurable
  have hWg := (f.gradMemL2.memLp_vecEuclideanNorm.mono_measure
    (Measure.restrict_mono_set _ (hsub F hF))).aestronglyMeasurable
  let J := ENNReal.ofReal (s ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hJ : J = ENNReal.ofReal ((s ^ d) ^ (1 / (2 : ℝ≥0∞)).toReal) :=
    ENNReal.ofReal_rpow_of_pos (pow_pos hs d)
  have hJ₀ : J ≠ 0 := by
    rw [hJ]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (pow_pos hs d) _))
  have hJtop : J ≠ ∞ := by
    rw [hJ]
    exact ENNReal.ofReal_ne_top
  have hscaled := hSob w hwc hws
  have hleft : eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict E) =
      J * eLpNorm f.toFun (sobolevTwoStar d) (volume.restrict E₁) := by
    have h : w.toFun = s • (fun x => f.toFun (s⁻¹ • (x - 0))) := by
      funext x
      simp only [hw, Pi.smul_apply, sub_zero, smul_eq_mul]
    rw [h, eLpNorm_const_smul, Real.enorm_eq_ofReal hs.le]
    have he := eLpNormOn_comp_affineInv (0 : Vec d) hs (sobolevTwoStar d) hWe
    rw [affineDomain_preimage_smul E hs] at he
    change eLpNorm _ _ (volume.restrict E) = _ at he
    rw [he, ← mul_assoc, sobolev_scale_factor hd hs]
    rfl
  have hright : euclideanFieldELpNormOn F 2 w.grad = J * euclideanFieldELpNormOn F₁ 2 f.grad := by
    rw [hDw]
    have he := eLpNormOn_comp_affineInv (0 : Vec d) hs 2 hWg
    rw [affineDomain_preimage_smul F hs] at he
    exact he
  rw [hleft, hright, mul_left_comm] at hscaled
  exact (ENNReal.mul_le_mul_iff_right hJ₀ hJtop).mp hscaled

end IsotropicDrift.Construction

end
