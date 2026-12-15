/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.W1pGraphBound
public import IsotropicDrift.Foundations.Bogovskii.RoundLift

/-!
# Scale-sensitive value bounds on zero-boundary solutions

Including the annular current estimates used in
Section 10 of an earlier version. Extension of the smooth approximants to
the enclosing ball preserves each derivative norm.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem tendsto_eLpNorm_of_tendsto_sub {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : ℕ → Vec d → ℝ} {u : Vec d → ℝ}
    (hf : ∀ n, MemLp (f n) p (volumeOn U)) (hu : MemLp u p (volumeOn U))
    (h : Tendsto (fun n => eLpNorm (f n - u) p (volumeOn U)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) p (volumeOn U)) atTop (𝓝 (eLpNorm u p (volumeOn U))) := by
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf u hu).mpr h
  have hnorm := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (continuous_norm.continuousAt.tendsto.comp hLp)
  have he {v : Vec d → ℝ} (hv : MemLp v p (volumeOn U)) :
      ENNReal.ofReal ‖hv.toLp v‖ = eLpNorm v p (volumeOn U) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hv.coeFn_toLp, ENNReal.ofReal_toReal hv.eLpNorm_ne_top]
  change Tendsto (fun n => ENNReal.ofReal ‖(hf n).toLp (f n)‖) atTop
    (𝓝 (ENNReal.ofReal ‖hu.toLp u‖)) at hnorm
  simpa only [he] using hnorm

private theorem eLpNorm_restrict_eq_of_tsupport {d : ℕ} {U V : Set (Vec d)}
    (hU : MeasurableSet U) (hUV : U ⊆ V) {f : Vec d → ℝ} (hf : tsupport f ⊆ U)
    (p : ℝ≥0∞) : eLpNorm f p (volumeOn V) = eLpNorm f p (volumeOn U) := by
  have he : U.indicator f = f := by
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun ht => hx (hf ht))]
  calc
    _ = eLpNorm (U.indicator f) p (volumeOn V) := by rw [he]
    _ = _ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hU, volumeOn, Measure.restrict_restrict hU,
        inter_eq_left.mpr hUV]

/-- A zero-boundary field on an open subset of a bounded convex set
has a value bound with exactly one power of the diameter. -/
theorem eLpNorm_le_diameter_mul_sum_gradient_of_supported {d : ℕ} (hd : 0 < d)
    {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V)
    {D q : ℝ} (hD : 0 ≤ D) (hdiam : HasEuclideanDiameterLE V D) (hq : 1 < q)
    {w : W1pFunction U (ENNReal.ofReal q)} (hw : w.HasSupportedSmoothApproximation) :
    eLpNorm w (ENNReal.ofReal q) (volumeOn U) ≤ ENNReal.ofReal (((2 : ℝ) ^ d + 1) * D) *
      ∑ i : Fin d, eLpNorm (fun x => w.grad x i) (ENNReal.ofReal q) (volumeOn U) := by
  let p := ENNReal.ofReal q
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  obtain ⟨A⟩ := hw
  let φ (n : ℕ) : WeakTestFunction V :=
    ⟨A.approx n, A.approx_smooth n, A.approx_hasCompactSupport n, (A.approx_tsupport_subset n).trans hUV⟩
  let g (n : ℕ) := classicalGradient (A.approx n)
  have hf (n : ℕ) : MemLp (A.approx n) p (volumeOn U) :=
    ((A.approx_smooth n).continuous.memLp_of_hasCompactSupport (A.approx_hasCompactSupport n)).restrict U
  have hgC (n : ℕ) (i : Fin d) : Continuous (fun x => g n x i) :=
    ((A.approx_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const
  have hg (n : ℕ) (i : Fin d) : MemLp (fun x => g n x i) p (volumeOn U) :=
    ((hgC n i).memLp_of_hasCompactSupport ((A.approx_hasCompactSupport n).fderiv_apply (𝕜 := ℝ) (basisVec i))).restrict U
  have ht := tendsto_eLpNorm_of_tendsto_sub hf w.memLp A.tendsto_value
  have htG (i : Fin d) := tendsto_eLpNorm_of_tendsto_sub (fun n => hg n i) (w.gradMemLp i) (A.tendsto_grad i)
  have htS := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => htG i)
  refine le_of_tendsto_of_tendsto' ht (ENNReal.Tendsto.const_mul htS (Or.inr ENNReal.ofReal_ne_top))
    fun n => ?_
  have hineq := eLpNormOn_testFunction_le_two_pow_add_one_mul_diameter_grad hd hV hdiam hD hq (φ n)
  change eLpNorm (A.approx n) p (volumeOn V) ≤ ENNReal.ofReal _ *
    eLpNorm (fun x => vecEuclideanNorm (g n x)) p (volumeOn V) at hineq
  rw [eLpNorm_restrict_eq_of_tsupport hU.measurableSet hUV (A.approx_tsupport_subset n)] at hineq
  refine hineq.trans (mul_le_mul_right ((eLpNorm_vecEuclideanNorm_le_sum Fact.out
    (fun i => (hgC n i).aestronglyMeasurable)).trans ?_) _)
  apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (eLpNorm_restrict_eq_of_tsupport hU.measurableSet hUV
    ((tsupport_fderiv_apply_subset ℝ (basisVec i)).trans (A.approx_tsupport_subset n)) p)

end IsotropicDrift.Foundations.Bogovskii
