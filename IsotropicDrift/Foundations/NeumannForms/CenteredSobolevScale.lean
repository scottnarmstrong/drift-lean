/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.Affine
import PDEFoundation.Sobolev.W1p.EuclideanGradient
public import PDEFoundation.Measure.NormalizedLp
import PDEFoundation.Measure.DilationLp

/-!
# Scaling of the centered Sobolev–Poincaré estimate

Section 8 (`p.clearing`, tools): the Sobolev–Poincaré inequality on a ball or round shell is used
with normalized norms and a constant that grows linearly with the size `b` of the domain. This file
isolates the scaling: if the centered estimate holds on a template `W` with constant `K`, then it
holds on every translate of every positive dilate `R • W` with constant `R * K`.
-/

@[expose] public section

open MeasureTheory PDE Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.NeumannForms

variable {d : ℕ}

/-- The centered Sobolev–Poincaré estimate on `W` from exponent `r` to `t`, in normalized norms:
every `W^{1,r}` function is within `K ‖∇u‖_{𝕃^r}` of a constant in `𝕃^t`. -/
def CenteredSobolev (W : Set (Vec d)) (r t K : ℝ≥0∞) : Prop :=
  ∀ u : W1pFunction W r, ∃ c : ℝ,
    eLpMeanNormOn W t (fun x => u.toFun x - c) ≤ K * euclideanFieldELpMeanNormOn W r u.grad

theorem CenteredSobolev.mono {W : Set (Vec d)} {r t K K' : ℝ≥0∞} (h : CenteredSobolev W r t K)
    (hK : K ≤ K') : CenteredSobolev W r t K' := fun u => by
  obtain ⟨c, hc⟩ := h u
  exact ⟨c, hc.trans (mul_le_mul_left hK _)⟩

theorem aesm_normalized {U : Set (Vec d)} {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volumeOn U)) : AEStronglyMeasurable f (normalizedVolumeOn U) := by
  simpa only [normalizedVolumeOn] using hf.smul_measure (volume U)⁻¹

/-- Scaling: dilation by `R` and translation by `z` multiply the constant by `R`. -/
theorem CenteredSobolev.scale {W : Set (Vec d)} {r t K : ℝ≥0∞} (h : CenteredSobolev W r t K)
    (z : Vec d) {R : ℝ} (hR : 0 < R) :
    CenteredSobolev (translateSet z (R • W)) r t (ENNReal.ofReal R * K) := by
  intro u
  let U := translateSet z (R • W)
  have hU : U = translateSet z (R • W) := rfl
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  let u' : W1pFunction (translateSet (-z) U) r := u.translate (-z)
  let v := u'.dilate hRi
  have hset : R⁻¹ • translateSet (-z) U = W := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hRi.ne', mem_translateSet_iff_sub_mem, hU,
      mem_translateSet_iff_sub_mem, Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    simp only [inv_inv, sub_neg_eq_add, add_sub_cancel_right, inv_smul_smul₀ hR.ne']
  have h' : ∀ W₂ : Set (Vec d), W₂ = W → ∀ v : W1pFunction W₂ r, ∃ c : ℝ,
      eLpMeanNormOn W₂ t (fun x => v.toFun x - c) ≤ K * euclideanFieldELpMeanNormOn W₂ r v.grad := by
    intro W₂ hW₂
    subst hW₂
    exact h
  obtain ⟨c, hc⟩ := h' _ hset v
  refine ⟨R * c, ?_⟩
  have hv : v.toFun = fun x => R⁻¹ * u.toFun (R⁻¹⁻¹ • x - (-z)) := rfl
  have hvg : v.grad = fun x => u.grad (R⁻¹⁻¹ • x - (-z)) := rfl
  have hval : eLpMeanNormOn (R⁻¹ • translateSet (-z) U) t (fun x => v.toFun x - c) =
      ENNReal.ofReal R⁻¹ * eLpMeanNormOn U t (fun x => u.toFun x - R * c) := by
    have hf : AEStronglyMeasurable (fun y => u.toFun (y - (-z)) - R * c)
        (normalizedVolumeOn (translateSet (-z) U)) :=
      aesm_normalized (u'.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const)
    have h1 := eLpMeanNormOn_const_smul_comp_inv_smul_smul_set hRi R⁻¹ (translateSet (-z) U) t _ hf
    have h2 := eLpMeanNormOn_comp_subRight_translateSet (-z) U t (fun y => u.toFun y - R * c)
      (aesm_normalized (u.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const))
    have hfun : (fun x => v.toFun x - c) =
        fun x => R⁻¹ • (u.toFun (R⁻¹⁻¹ • x - -z) - R * c) := by
      funext x
      rw [hv]
      simp only [smul_eq_mul]
      field_simp
    rw [hfun, h1, h2, Real.enorm_eq_ofReal_abs, abs_of_pos hRi]
  have hgrad : euclideanFieldELpMeanNormOn (R⁻¹ • translateSet (-z) U) r v.grad =
      euclideanFieldELpMeanNormOn U r u.grad := by
    have hf : AEStronglyMeasurable (fun y => vecEuclideanNorm (u.grad (y - -z)))
        (normalizedVolumeOn (translateSet (-z) U)) :=
      aesm_normalized (GradMemLpOn.memLp_vecEuclideanNorm u'.gradMemLp).aestronglyMeasurable
    have h1 := eLpMeanNormOn_comp_inv_smul_smul_set hRi (translateSet (-z) U) r _ hf
    have h2 := eLpMeanNormOn_comp_subRight_translateSet (-z) U r
      (fun y => vecEuclideanNorm (u.grad y))
      (aesm_normalized (GradMemLpOn.memLp_vecEuclideanNorm u.gradMemLp).aestronglyMeasurable)
    unfold euclideanFieldELpMeanNormOn
    rw [hvg]
    exact h1.trans h2
  rw [hval, hgrad] at hc
  calc eLpMeanNormOn U t (fun x => u.toFun x - R * c)
      = ENNReal.ofReal R * (ENNReal.ofReal R⁻¹ * eLpMeanNormOn U t (fun x => u.toFun x - R * c)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hR.le, mul_inv_cancel₀ hR.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ ENNReal.ofReal R * (K * euclideanFieldELpMeanNormOn U r u.grad) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

end IsotropicDrift.Foundations.NeumannForms
