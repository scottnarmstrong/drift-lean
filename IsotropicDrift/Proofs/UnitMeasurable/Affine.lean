/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
import PDEFoundation.Geometry.EuclideanBall.Topology
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The affine map onto a ball and the change of variables (Section 13)

`affMap z s : y ↦ z + s • y` (`s > 0`) maps the unit ball onto `B_s(z)`.  The image measure of
`volume.restrict B_1(0)` is `(s ^ d)⁻¹ • volume.restrict B_s(z)`; from this follow the transfer of
almost-everywhere statements (both ways), of integrals, of integrability and of `L^p`
membership between the two balls.  This is the change of variables used to pull the unit-trace
problem on the random ball `B_{2R}(x_γ)` back to the fixed ball `B_1(0)`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Proofs.UnitMeasurable

variable {d : ℕ}

theorem unitMeas_isOpen_eBall (z : Vec d) (r : ℝ) : IsOpen (eBall z r) :=
  isOpen_lt (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

/-- The affine map `y ↦ z + s • y`. -/
@[expose] def affMap (z : Vec d) (s : ℝ) : Vec d → Vec d := fun y => z + s • y

theorem affMap_apply (z : Vec d) (s : ℝ) (y : Vec d) : affMap z s y = z + s • y := rfl

theorem measurableEmbedding_affMap (z : Vec d) {s : ℝ} (hs : s ≠ 0) :
    MeasurableEmbedding (affMap z s) :=
  ((Homeomorph.smulOfNeZero s hs).trans (Homeomorph.addLeft z)).measurableEmbedding

theorem map_affMap_volume (z : Vec d) {s : ℝ} (hs : s ≠ 0) :
    Measure.map (affMap z s) (volume : Measure (Vec d)) =
      ENNReal.ofReal |(s ^ d)⁻¹| • volume := by
  have hcomp : affMap z s = (fun y => z + y) ∘ fun x => s • x := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add z) (measurable_const_smul s),
    Measure.map_addHaar_smul volume hs, Measure.map_smul,
    (measurePreserving_add_left volume z).map_eq]
  · simp only [Module.finrank_fin_fun]
  · exact (measurable_const_add z).aemeasurable

/-- `affMap z s` maps `B_1(0)` onto `B_s(z)`, as a preimage. -/
theorem affMap_preimage_eBall (z : Vec d) {s : ℝ} (hs : 0 < s) :
    affMap z s ⁻¹' eBall z s = eBall 0 1 := by
  ext y
  simp only [mem_preimage, eBall, mem_ofPred_eq, affMap, add_sub_cancel_left, sub_zero,
    vecEuclideanNorm_smul, abs_of_pos hs]
  rw [mul_lt_iff_lt_one_right hs]

/-- The image measure of the unit ball. -/
theorem map_affMap_restrict (z : Vec d) {s : ℝ} (hs : 0 < s) :
    Measure.map (affMap z s) (volume.restrict (eBall (0 : Vec d) 1)) =
      ENNReal.ofReal (s ^ d)⁻¹ • volume.restrict (eBall z s) := by
  have hemb := measurableEmbedding_affMap z hs.ne'
  have hm : MeasurableSet (eBall z s) := (unitMeas_isOpen_eBall z s).measurableSet
  rw [← affMap_preimage_eBall z hs, ← hemb.restrict_map, map_affMap_volume z hs.ne',
    Measure.restrict_smul, abs_of_nonneg (by positivity)]

theorem ofReal_inv_pow_ne_zero {s : ℝ} (hs : 0 < s) : ENNReal.ofReal (s ^ d)⁻¹ ≠ 0 := by
  simp [hs]

/-- Almost-everywhere statements transfer between the unit ball and `B_s(z)`, both ways. -/
theorem ae_affMap_iff {P : Vec d → Prop} (z : Vec d) {s : ℝ} (hs : 0 < s) :
    (∀ᵐ y ∂(volume.restrict (eBall (0 : Vec d) 1)), P (affMap z s y)) ↔
      ∀ᵐ x ∂(volume.restrict (eBall z s)), P x := by
  rw [← (measurableEmbedding_affMap z hs.ne').ae_map_iff, map_affMap_restrict z hs,
    Measure.ae_ennreal_smul_measure_iff (ofReal_inv_pow_ne_zero hs)]

theorem integral_affMap (z : Vec d) {s : ℝ} (hs : 0 < s) (f : Vec d → ℝ) :
    ∫ y in eBall (0 : Vec d) 1, f (affMap z s y) = (s ^ d)⁻¹ * ∫ x in eBall z s, f x := by
  have h := (measurableEmbedding_affMap z hs.ne').integral_map (μ := volume.restrict
    (eBall (0 : Vec d) 1)) f
  rw [map_affMap_restrict z hs, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    at h
  rw [← h, smul_eq_mul]

theorem integrableOn_affMap_iff (z : Vec d) {s : ℝ} (hs : 0 < s) {E : Type*}
    [NormedAddCommGroup E] (f : Vec d → E) :
    IntegrableOn (fun y => f (affMap z s y)) (eBall (0 : Vec d) 1) ↔
      IntegrableOn f (eBall z s) := by
  have h := (measurableEmbedding_affMap z hs.ne').integrable_map_iff (μ := volume.restrict
    (eBall (0 : Vec d) 1)) (g := f)
  rw [map_affMap_restrict z hs, integrable_smul_measure (ofReal_inv_pow_ne_zero hs)
    ENNReal.ofReal_ne_top] at h
  exact h.symm

theorem memLp_comp_affMap (z : Vec d) {s : ℝ} (hs : 0 < s) {E : Type*}
    [NormedAddCommGroup E] {f : Vec d → E} {q : ℝ≥0∞}
    (hf : MemLp f q (volume.restrict (eBall z s))) :
    MemLp (fun y => f (affMap z s y)) q (volume.restrict (eBall (0 : Vec d) 1)) := by
  have h := (measurableEmbedding_affMap z hs.ne').memLp_map_measure_iff (μ := volume.restrict
    (eBall (0 : Vec d) 1)) (g := f) (p := q)
  rw [map_affMap_restrict z hs] at h
  exact h.1 (hf.smul_measure ENNReal.ofReal_ne_top)

theorem quasiMeasurePreserving_affMap (z : Vec d) {s : ℝ} (hs : 0 < s) :
    Measure.QuasiMeasurePreserving (affMap z s) (volume.restrict (eBall (0 : Vec d) 1))
      (volume.restrict (eBall z s)) := by
  refine ⟨(measurableEmbedding_affMap z hs.ne').measurable, ?_⟩
  rw [map_affMap_restrict z hs]
  exact Measure.smul_absolutelyContinuous

end IsotropicDrift.Proofs.UnitMeasurable

end
