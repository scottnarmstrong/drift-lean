/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.InversionLp
public import IsotropicDrift.Foundations.Bogovskii.InversionGradient
public import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-!
# Sobolev gradient bounds for spherical reflection

The reflected Euclidean gradient has the same estimate as
scalar pullback because the differential is a contraction on the
outer collar.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- A measurable native field stays measurable after reflection to
the outer collar, even when only given almost everywhere. -/
theorem aemeasurable_comp_sphereInversion_outer {d : ℕ} {b : ℝ} (hb : 1 < b)
    {E : Type*} [MeasurableSpace E] {F : Vec d → E}
    (hF : AEMeasurable F (volumeOn (innerSphereCollar b))) :
    AEMeasurable (fun x => F (sphereInversion x)) (volumeOn (outerSphereCollar b)) :=
  (hF.mono_ac (Measure.absolutelyContinuous_of_le_smul (map_sphereInversion_outer_le hb))).comp_aemeasurable
    measurable_sphereInversion.aemeasurable

/-- The reflected gradient is almost-everywhere measurable on the
exterior collar. -/
theorem aemeasurable_inversionGradient_outer {d : ℕ} {b : ℝ} (hb : 1 < b) {F : Vec d → Vec d}
    (hF : AEMeasurable F (volumeOn (innerSphereCollar b))) :
    AEMeasurable (inversionGradient F) (volumeOn (outerSphereCollar b)) := by
  have hq : Measurable (vecNormSq (d := d)) := by
    unfold vecNormSq vecDot
    fun_prop
  have hM (i j : Fin d) : Measurable (fun x : Vec d => radialReflectionMatrix x i j) := by
    simp only [radialReflectionMatrix, Matrix.sub_apply, Matrix.smul_apply, radialProjectionMatrix_apply]
    fun_prop
  have h := aemeasurable_comp_sphereInversion_outer hb hF
  apply AEMeasurable.of_eval
  intro i
  simp only [inversionGradient, Pi.smul_apply, smul_eq_mul, matVecMul_apply]
  apply (hq.inv.neg.aemeasurable).mul
  rw [← Finset.sum_fn]
  exact Finset.aemeasurable_sum _ (fun j _ => (hM i j).aemeasurable.mul (h.eval j))

/-- The vector differential of inversion is bounded in (L^p) on
the outer collar, with the same factor as scalar pullback. -/
theorem eLpNorm_inversionGradient_outer_le {d : ℕ} {b : ℝ} (hb : 1 < b)
    {p : ℝ≥0∞} {F : Vec d → Vec d} (hF : AEMeasurable F (volumeOn (innerSphereCollar b))) :
    eLpNorm (fun x => vecEuclideanNorm (inversionGradient F x)) p (volumeOn (outerSphereCollar b)) ≤
      ENNReal.ofReal (b ^ d) ^ (1 / p).toReal *
        eLpNorm (fun x => vecEuclideanNorm (F x)) p (volumeOn (innerSphereCollar b)) := by
  refine (eLpNorm_mono_ae
    (continuous_vecEuclideanNorm.comp_aestronglyMeasurable (aemeasurable_inversionGradient_outer hb hF).aestronglyMeasurable)
      ?_).trans (eLpNorm_comp_sphereInversion_outer_le hb
      (continuous_vecEuclideanNorm.comp_aestronglyMeasurable hF.aestronglyMeasurable))
  filter_upwards [ae_restrict_mem (isOpen_outerSphereCollar b).measurableSet] with x hx
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
    vecEuclideanNorm_inversionGradient]
  have hq : (1 : ℝ) < vecNormSq x := hx.1
  exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _)
    (inv_le_one_of_one_le₀ hq.le)

/-- The weak-gradient candidate of the reflected function belongs
to the same Lebesgue exponent as the original gradient. -/
theorem gradMemLpOn_inversionGradient_outer {d : ℕ} {b : ℝ} (hb : 1 < b)
    {p : ℝ≥0∞} {F : Vec d → Vec d} (hF : GradMemLpOn (innerSphereCollar b) p F) :
    GradMemLpOn (outerSphereCollar b) p (inversionGradient F) := by
  have hM : AEMeasurable F (volumeOn (innerSphereCollar b)) :=
    AEMeasurable.of_eval fun i => (hF i).aestronglyMeasurable.aemeasurable
  have hL : MemLp (fun x => vecEuclideanNorm (F x)) p (volumeOn (innerSphereCollar b)) := by
    have h := gradMemLpOn_iff_memLp_toHilbertVecField.mp hF
    have he : (fun x => vecEuclideanNorm (F x)) = fun x => ‖toHilbertVecField F x‖ := by
      funext x
      rw [HilbertVec.norm_eq_vecEuclideanNorm]
      rfl
    rw [he]
    exact h.norm
  have hm := aemeasurable_inversionGradient_outer hb hM
  have hB := eLpNorm_inversionGradient_outer_le (p := p) hb hM
  have htop : ENNReal.ofReal (b ^ d) ^ (1 / p).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hg : MemLp (fun x => vecEuclideanNorm (inversionGradient F x)) p (volumeOn (outerSphereCollar b)) :=
    hB.trans_lt (ENNReal.mul_lt_top htop.lt_top hL.eLpNorm_lt_top)
  intro i
  exact hg.mono (hm.eval i).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact abs_apply_le_vecEuclideanNorm _ _)

end IsotropicDrift.Foundations.Bogovskii
