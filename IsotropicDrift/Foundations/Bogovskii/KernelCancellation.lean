/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Analysis.Newtonian.WeakType.HormanderIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Off-support cancellation for a scalar variable kernel

The kernel need not be translation invariant. Its difference in the
source variable is enough to bound the integral outside a ball
containing a mean-zero source. The radial integral is the one already
proved for the Newtonian weak-type estimate.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE PDE.NewtonWeakType

/-- Apply a scalar kernel to a source supported in the integration set. -/
@[expose] noncomputable def kernelIntegral {d : ℕ} (V : Set (Vec d))
    (K : Vec d → Vec d → ℝ) (b : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ z in V, K x z * b z

/-- A measurable bounded kernel on the product of the integration set
with itself can be paired with any integrable source there. -/
theorem integrableOn_kernel_mul {d : ℕ} {V : Set (Vec d)} {K : Vec d → Vec d → ℝ}
    (hV : MeasurableSet V) (hK : Measurable (Function.uncurry K)) {M : ℝ}
    (hM : ∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M) {b : Vec d → ℝ} (hb : IntegrableOn b V)
    {x : Vec d} (hx : x ∈ V) :
    IntegrableOn (fun z => K x z * b z) V :=
  hb.bdd_mul (hK.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_restrict_of_forall_mem hV (fun z hz => by simpa only [Real.norm_eq_abs] using hM x hx z hz))

/-- Pointwise decay of the response to a localized, mean-zero source. -/
theorem abs_kernelIntegral_le_of_cancel {d : ℕ} {V : Set (Vec d)} {K : Vec d → Vec d → ℝ}
    (hV : MeasurableSet V) (hK : Measurable (Function.uncurry K)) {M A : ℝ}
    (hM : ∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M) (hA : 0 ≤ A)
    (hdiff : ∀ x ∈ V, ∀ c ∈ V, ∀ z ∈ V,
      0 < vecEuclideanNorm (x - c) →
      2 * vecEuclideanNorm (z - c) ≤ vecEuclideanNorm (x - c) →
      |K x z - K x c| ≤ A * vecEuclideanNorm (z - c) / vecEuclideanNorm (x - c) ^ (d + 1))
    {b : Vec d → ℝ} (hb : IntegrableOn b V) (hbzero : ∫ z in V, b z = 0)
    {c x : Vec d} (hc : c ∈ V) (hx : x ∈ V)
    {r : ℝ} (hr : 0 < r) (hxs : 2 * r ≤ vecEuclideanNorm (x - c))
    (hbs : ∀ z ∈ V, r < vecEuclideanNorm (z - c) → b z = 0) :
    |kernelIntegral V K b x| ≤
      (A * r / vecEuclideanNorm (x - c) ^ (d + 1)) * ∫ z in V, |b z| := by
  have h0 : 0 < vecEuclideanNorm (x - c) := by linarith
  have hInt := integrableOn_kernel_mul hV hK hM hb hx
  have hInt' : IntegrableOn (fun z => K x c * b z) V := hb.const_mul _
  have he : (∫ z in V, (K x z - K x c) * b z) = kernelIntegral V K b x := by
    simp_rw [sub_mul]
    rw [integral_sub hInt hInt', integral_const_mul, hbzero, mul_zero, sub_zero]
    rfl
  rw [← he]
  have hb' : IntegrableOn (fun z => |b z|) V := hb.abs
  have hBound (z : Vec d) (hz : z ∈ V) :
      |(K x z - K x c) * b z| ≤
        (A * r / vecEuclideanNorm (x - c) ^ (d + 1)) * |b z| := by
    by_cases hz' : vecEuclideanNorm (z - c) ≤ r
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ((hdiff x hx c hc z hz h0 (by linarith)).trans ?_)
        (abs_nonneg _)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz' hA) (pow_nonneg h0.le _)
    · simp only [hbs z hz (lt_of_not_ge hz'), mul_zero, abs_zero, le_refl]
  have hIntDiff : IntegrableOn (fun z => (K x z - K x c) * b z) V := by
    simp_rw [sub_mul]
    change IntegrableOn ((fun z => K x z * b z) - (fun z => K x c * b z)) V
    exact hInt.sub hInt'
  calc
    _ ≤ ∫ z in V, |(K x z - K x c) * b z| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := volumeOn V) (fun z => (K x z - K x c) * b z)
    _ ≤ ∫ z in V, (A * r / vecEuclideanNorm (x - c) ^ (d + 1)) * |b z| :=
      setIntegral_mono_on hIntDiff.abs (hb'.const_mul _) hV hBound
    _ = _ := integral_const_mul _ _

/-- The exterior response to a mean-zero piece has an (L^1) bound
independent of the support radius and the cutoff bound of the kernel. -/
theorem lintegral_kernelIntegral_exterior_le {d : ℕ} [NeZero d]
    {V : Set (Vec d)} {K : Vec d → Vec d → ℝ}
    (hV : MeasurableSet V) (hK : Measurable (Function.uncurry K)) {M A : ℝ}
    (hM : ∀ x ∈ V, ∀ z ∈ V, |K x z| ≤ M) (hA : 0 ≤ A)
    (hdiff : ∀ x ∈ V, ∀ c ∈ V, ∀ z ∈ V,
      0 < vecEuclideanNorm (x - c) →
      2 * vecEuclideanNorm (z - c) ≤ vecEuclideanNorm (x - c) →
      |K x z - K x c| ≤ A * vecEuclideanNorm (z - c) / vecEuclideanNorm (x - c) ^ (d + 1))
    {b : Vec d → ℝ} (hb : IntegrableOn b V) (hbzero : ∫ z in V, b z = 0)
    {c : Vec d} (hc : c ∈ V) {r : ℝ} (hr : 0 < r)
    (hbs : ∀ z ∈ V, r < vecEuclideanNorm (z - c) → b z = 0) :
    ∫⁻ x in V \ euclideanBall c (2 * r), ‖kernelIntegral V K b x‖ₑ ≤
      ENNReal.ofReal (hormanderConst d * A) * ∫⁻ z in V, ‖b z‖ₑ := by
  let B := ∫ z in V, |b z|
  have hB : 0 ≤ B := integral_nonneg fun _ => abs_nonneg _
  have hB' : ENNReal.ofReal B = ∫⁻ z in V, ‖b z‖ₑ := by
    dsimp only [B]
    rw [ofReal_integral_eq_lintegral_ofReal hb.abs (ae_of_all _ fun _ => abs_nonneg _)]
    simp only [← Real.norm_eq_abs, ofReal_norm]
  have hr2 : 0 < 2 * r := by positivity
  let E := (euclideanBall c (2 * r))ᶜ
  let G (x : Vec d) := ENNReal.ofReal (A * r * B) *
    ENNReal.ofReal (vecEuclideanNorm (x - c) ^ (-((d : ℝ) + 1)))
  have hpt (x : Vec d) (hx : x ∈ V \ euclideanBall c (2 * r)) :
      ‖kernelIntegral V K b x‖ₑ ≤ G x := by
    have hxs : 2 * r ≤ vecEuclideanNorm (x - c) :=
      not_lt.mp (fun h => hx.2 ((mem_euclideanBall_iff_vecEuclideanNorm_lt hr2).mpr h))
    have h := abs_kernelIntegral_le_of_cancel hV hK hM hA hdiff hb hbzero hc hx.1 hr hxs hbs
    have hzpos : 0 < vecEuclideanNorm (x - c) := by linarith
    rw [← ofReal_norm, Real.norm_eq_abs]
    unfold G
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine h.trans_eq ?_
    rw [Real.rpow_neg hzpos.le, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    change A * r / _ * B = A * r * B * _
    ring
  calc
    _ ≤ ∫⁻ x in V \ euclideanBall c (2 * r), G x :=
      setLIntegral_mono' (hV.diff (measurableSet_euclideanBall c _)) hpt
    _ ≤ ∫⁻ x in E, G x := lintegral_mono_set (fun _ hx => hx.2)
    _ = ENNReal.ofReal (A * r * B) * ENNReal.ofReal
        ((d : ℝ) * (volume (euclideanBall (0 : Vec d) 1)).toReal * (2 * r)⁻¹) := by
      dsimp only [G, E]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_compl_euclideanBall_comp_sub c (2 * r)
          (fun t => ENNReal.ofReal (t ^ (-((d : ℝ) + 1)))),
        lintegral_compl_euclideanBall_tail hr2]
    _ = ENNReal.ofReal (hormanderConst d * A) * ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (hormanderConst_nonneg d) hA)]
      congr 1
      unfold hormanderConst
      field_simp
    _ = _ := by rw [hB']

end IsotropicDrift.Foundations.Bogovskii
