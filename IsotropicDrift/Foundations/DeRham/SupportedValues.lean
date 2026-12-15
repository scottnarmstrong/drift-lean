/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.WeakInverse
public import IsotropicDrift.Foundations.DeRham.ValueEstimate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Supported inversion with the value estimate

Combine the averaged weak column identity with compact support and
the strong value estimate. The hypotheses describe the averaging set of a
star-shaped patch. Taking two concentric balls gives the round case.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Every nonempty open averaging set admits a nonnegative smooth compactly
supported probability density. -/
theorem exists_smooth_probability_density {d : ℕ} {B : Set (Vec d)}
    (hB : IsOpen B) (hne : B.Nonempty) :
    ∃ θ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ B ∧ (∀ y, 0 ≤ θ y) ∧ (∫ y, θ y) = 1 := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨f, hfB, hfc, hf, hfr, hfc1⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hB.mem_nhds hc)
  have hfn (y : Vec d) : 0 ≤ f y := (hfr (mem_range_self y)).1
  let m := ∫ y, f y
  have hm : 0 < m :=
    hf.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc hfn (hfc1 ▸ one_ne_zero)
  let θ : Vec d → ℝ := fun y => m⁻¹ * f y
  have ht : tsupport θ ⊆ tsupport f := tsupport_mul_subset_right
  refine ⟨θ, contDiff_const.mul hf, hfc.mul_left, ht.trans hfB,
    fun y => mul_nonneg (inv_nonneg.mpr hm.le) (hfn y), ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hm.ne']

/-- An Lp vector field of compact support has integrable coordinates. -/
theorem integrable_coordinate_of_memLp_compact {d : ℕ} {p : ℝ}
    {J : Vec d → Vec d} (hp : 1 ≤ p) (hJm : Measurable J) (hJc : HasCompactSupport J)
    (hJ : MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume)
    (i : Fin d) :
    Integrable (fun z => J z i) := by
  have hm : AEStronglyMeasurable (fun z => J z i) volume :=
    ((measurable_pi_apply i).comp hJm).aestronglyMeasurable
  have hi : MemLp (fun z => J z i) (ENNReal.ofReal p) volume :=
    hJ.mono hm (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact abs_apply_le_vecEuclideanNorm _ _)
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  exact memLp_one_iff_integrable.mp (hi.mono_exponent_of_measure_support_ne_top
    (s := tsupport J) (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, Pi.zero_apply])
    hJc.measure_lt_top.ne h1)

/-- A fixed normalized density has the supported weak inverse and its
strong value estimate on an enclosing ball. -/
theorem supported_skewHomotopy_value_bound_of_density {d : ℕ} (hd : 2 ≤ d)
    {B U : Set (Vec d)} (hBU : B ⊆ U)
    (hseg : ∀ y ∈ B, ∀ z ∈ U, segment ℝ y z ⊆ U)
    {c : Vec d} {R : ℝ} (hR : 0 < R) (hUB : U ⊆ euclideanBall c R)
    {θ : Vec d → ℝ} (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hθB : tsupport θ ⊆ B) (hθone : ∫ y, θ y = 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {p : ℝ}, 1 ≤ p → ∀ {J : Vec d → Vec d}, Measurable J →
        HasCompactSupport J → tsupport J ⊆ U → is_solenoidal J →
        MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume →
        has_column_divergence (skewHomotopy θ J) J ∧
        HasCompactSupport (skewHomotopy θ J) ∧ tsupport (skewHomotopy θ J) ⊆ U ∧
        ∀ i j, MemLp (fun x => skewHomotopy θ J x i j) (ENNReal.ofReal p) volume ∧
          eLpNorm (fun x => skewHomotopy θ J x i j) (ENNReal.ofReal p) volume ≤
            C * eLpNorm (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume := by
  obtain ⟨M, hM⟩ := hθ.bounded_above_of_compact_support hθc
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let C := ENNReal.ofReal (2 * (M * (2 * R)^2 * (4 * R)^(d - 2))) *
    eLpNorm (truncatedRayMajorant (d := d) (3 * R)) 1 volume
  have hK : MemLp (truncatedRayMajorant (d := d) (3 * R)) 1 volume := by
    have hdim : 0 < d := by omega
    simpa only [ENNReal.ofReal_one] using
      memLp_truncatedRayMajorant hdim (r := 3 * R) (q := 1) (by positivity) zero_lt_one
        (by rw [mul_one]; linarith)
  refine ⟨C, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.eLpNorm_lt_top, ?_⟩
  intro p hp J hJm hJc hJU hdiv hJ
  have hθi : Integrable θ := hθ.integrable_of_hasCompactSupport hθc
  have hinv := has_column_divergence_skewHomotopy hd hθi hθ.measurable hθc hθone
    (integrable_coordinate_of_memLp_compact hp hJm hJc hJ) hJm hJc hdiv
  obtain ⟨hHc, hHU⟩ := tsupport_skewHomotopy_subset hθc hJc
    (fun y hy z hz => hseg y (hθB hy) z (hJU hz))
  refine ⟨hinv, hHc, hHU, fun i j => ?_⟩
  simpa only [C, mul_assoc] using memLp_skewHomotopy_and_eLpNorm_le hd hp hR hM₀
    hθ.measurable hJm ((subset_tsupport θ).trans (hθB.trans (hBU.trans hUB)))
    (fun y => by simpa only [Real.norm_eq_abs] using hM y)
    ((subset_tsupport J).trans (hJU.trans hUB)) hJ i j

/-- A bounded patch star-shaped about an open averaging set has a compactly
supported skew weak inverse with a uniform bound on its values in finite Lp. -/
theorem exists_supported_skewHomotopy_value_bound {d : ℕ} (hd : 2 ≤ d)
    {B U : Set (Vec d)} (hB : IsOpen B) (hne : B.Nonempty) (hBU : B ⊆ U)
    (hseg : ∀ y ∈ B, ∀ z ∈ U, segment ℝ y z ⊆ U)
    {c : Vec d} {R : ℝ} (hR : 0 < R) (hUB : U ⊆ euclideanBall c R) :
    ∃ θ : Vec d → ℝ, ∃ C : ℝ≥0∞, C < ⊤ ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ B ∧
      (∫ y, θ y) = 1 ∧
      ∀ {p : ℝ}, 1 ≤ p → ∀ {J : Vec d → Vec d}, Measurable J →
        HasCompactSupport J → tsupport J ⊆ U → is_solenoidal J →
        MemLp (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume →
        has_column_divergence (skewHomotopy θ J) J ∧
        HasCompactSupport (skewHomotopy θ J) ∧ tsupport (skewHomotopy θ J) ⊆ U ∧
        ∀ i j, MemLp (fun x => skewHomotopy θ J x i j) (ENNReal.ofReal p) volume ∧
          eLpNorm (fun x => skewHomotopy θ J x i j) (ENNReal.ofReal p) volume ≤
            C * eLpNorm (fun z => vecEuclideanNorm (J z)) (ENNReal.ofReal p) volume := by
  obtain ⟨θ, hθ, hθc, hθB, _, hθone⟩ := exists_smooth_probability_density hB hne
  obtain ⟨C, hC, h⟩ := supported_skewHomotopy_value_bound_of_density hd hBU hseg hR hUB
    hθ.continuous hθc hθB hθone
  exact ⟨θ, C, hC, hθ, hθc, hθB, hθone, h⟩

end IsotropicDrift.Foundations.DeRham
