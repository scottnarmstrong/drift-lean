/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DeRham.PotentialAssembly
public import PDEFoundation.Sobolev.W1p.ZeroBoundary
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceDensity
import PDEFoundation.Sobolev.Trace.Density.Glue
import PDEFoundation.Sobolev.WeakDerivative.Congruence
public import PDEFoundation.Sobolev.W1p.Product

/-!
# Zero boundary values for compactly supported potentials

The outer components in Section 4 of an earlier version have a fixed compact interior source.
Their constructed potential gives an element of the EllipticRegularityLean zero-boundary
Sobolev graph on the outer open domain, by density and a fixed cutoff.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.DeRham

open PDE

/-- Multiplying a whole-space Sobolev representative by a smooth compact
interior cutoff gives a supported smooth approximation on the open set. -/
theorem hasSupportedSmoothApproximation_cutoff_restrict {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) [Fact (1 ≤ p)] {U : Set (Vec d)} (hU : IsOpen U)
    (u : W1pFunction (univ : Set (Vec d)) p) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    ((u.restrict hU (subset_univ U)).mulContDiffHasCompactSupport hχ hχc).HasSupportedSmoothApproximation := by
  obtain ⟨a⟩ := u.hasSupportedSmoothApproximation_univ hp hpTop
  let v := u.restrict hU (subset_univ U)
  let vN (n : ℕ) := W1pFunction.ofContDiff hU ((a.approx_smooth n).of_le (by simp))
    (a.approx_hasCompactSupport n) p
  let D (i : Fin d) := fun x => classicalGradient χ x i
  have hχp : MemLpOn U ⊤ χ := (hχ.continuous.memLp_of_hasCompactSupport hχc).restrict U
  have hDp (i : Fin d) : MemLpOn U ⊤ (D i) := by
    have hDc : Continuous (D i) := (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hDc.memLp_of_hasCompactSupport (hχc.fderiv_apply ℝ (basisVec i))).restrict U
  let δ (n : ℕ) := vN n - v
  have hμ : volumeOn U ≤ volumeOn (univ : Set (Vec d)) := by
    rw [volumeOn, volumeOn, Measure.restrict_univ]
    exact Measure.restrict_le_self
  have hV : Tendsto (fun n => eLpNormOn U p (δ n).toFun) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a.tendsto_value
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)
  have hG (i : Fin d) : Tendsto (fun n => eLpNormOn U p (fun x => (δ n).grad x i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (a.tendsto_grad i)
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hμ)
  have hVχ : Tendsto (fun n => eLpNormOn U p (δ n |>.mulContDiffHasCompactSupport hχ hχc).toFun)
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hV (Or.inr hχp.eLpNorm_lt_top.ne)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) (fun n => (δ n).eLpNormOn_mulContDiffMemLpTop_toFun_le hχ hχp hDp)
  have hGχ (i : Fin d) : Tendsto
      (fun n => eLpNormOn U p (fun x => ((δ n).mulContDiffHasCompactSupport hχ hχc).grad x i))
      atTop (𝓝 0) := by
    have h := (ENNReal.Tendsto.const_mul (hG i) (Or.inr hχp.eLpNorm_lt_top.ne)).add
      (ENNReal.Tendsto.const_mul hV (Or.inr (hDp i).eLpNorm_lt_top.ne))
    rw [mul_zero, mul_zero, add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) (fun n => (δ n).eLpNormOn_mulContDiffMemLpTop_grad_coord_le hχ hχp hDp i)
  refine ⟨{ approx := fun n => χ * a.approx n
            approx_smooth := fun n => hχ.mul (a.approx_smooth n)
            approx_hasCompactSupport := fun n => hχc.mul_right
            approx_tsupport_subset := fun _ => tsupport_mul_subset_left.trans hχU
            tendsto_value := ?_
            tendsto_grad := ?_ }⟩
  · apply hVχ.congr
    intro n
    apply congrArg (fun f => eLpNorm f p (volumeOn U))
    funext x
    change χ x * (a.approx n x - u.toFun x) = χ x * a.approx n x - χ x * u.toFun x
    exact mul_sub _ _ _
  · intro i
    apply (hGχ i).congr
    intro n
    apply congrArg (fun f => eLpNorm f p (volumeOn U))
    funext x
    change χ x * ((fderiv ℝ (a.approx n) x) (basisVec i) - u.grad x i) +
      (a.approx n x - u.toFun x) * classicalGradient χ x i =
        (fderiv ℝ (χ * a.approx n) x) (basisVec i) -
          (χ x * u.grad x i + u.toFun x * classicalGradient χ x i)
    rw [fderiv_mul (hχ.differentiable (by simp) x) ((a.approx_smooth n).differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul, classicalGradient_apply]
    ring

/-- An ambient Sobolev representative with compact support inside
an open set gives the same value representative in its zero-boundary graph. -/
theorem exists_zeroBoundary_restriction_of_compact_support {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) [Fact (1 ≤ p)] {U : Set (Vec d)} (hU : IsOpen U)
    (u : W1pFunction (univ : Set (Vec d)) p) (huc : HasCompactSupport u.toFun)
    (huU : tsupport u.toFun ⊆ U) :
    ∃ v : W1pFunction U p, v.toFun = u.toFun ∧
      v.toW1pGraph ∈ (w10pGraphClosedSubmodule (p := p) hU).toSubmodule := by
  obtain ⟨χ, hχ, hχc, hχU, hχone⟩ := TraceLane.exists_cutoff_near_compact huc hU huU
  let v := (u.restrict hU (subset_univ U)).mulContDiffHasCompactSupport hχ hχc
  refine ⟨v, ?_, v.mem_w10pGraph_of_hasSupportedSmoothApproximation hU
    (hasSupportedSmoothApproximation_cutoff_restrict hp hpTop hU u hχ hχc hχU)⟩
  funext x
  change χ x * u.toFun x = u.toFun x
  by_cases h : x ∈ tsupport u.toFun
  · rw [(hχone x h).self_of_nhds, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

/-- The canonical restriction of a compact interior Sobolev representative
belongs to the zero-boundary graph. -/
theorem restrict_mem_w10pGraph_of_compact_support {d : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpTop : p ≠ ⊤) [Fact (1 ≤ p)] {U : Set (Vec d)} (hU : IsOpen U)
    (u : W1pFunction (univ : Set (Vec d)) p) (huc : HasCompactSupport u.toFun)
    (huU : tsupport u.toFun ⊆ U) :
    (u.restrict hU (subset_univ U)).toW1pGraph ∈ (w10pGraphClosedSubmodule (p := p) hU).toSubmodule := by
  let w := u.restrict hU (subset_univ U)
  obtain ⟨v, hv, hv₀⟩ := exists_zeroBoundary_restriction_of_compact_support hp hpTop hU u huc huU
  have hLoc {f : Vec d → ℝ} (h : LocallyIntegrable f (volumeOn U)) :
      LocallyIntegrableOn f U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict h
  have he (i : Fin d) : (fun x => w.grad x i) =ᵐ[volumeOn U] fun x => v.grad x i :=
    HasWeakPartialDerivOn.ae_eq_of_eqOn_value hU (hLoc w.locallyIntegrable_toFun)
      (hLoc v.locallyIntegrable_toFun) (hLoc (w.locallyIntegrable_grad i)) (hLoc (v.locallyIntegrable_grad i))
      (fun x _ => (congrFun hv x).symm) (w.hasWeakGradient i) (v.hasWeakGradient i)
  have hgraph : w.toW1pGraph = v.toW1pGraph := by
    apply Subtype.ext
    apply Prod.ext
    · apply Lp.ext
      have hval : w.toFun =ᵐ[volumeOn U] v.toFun := ae_of_all _ fun x => (congrFun hv x).symm
      exact w.coeFn_toW1pGraph_fst.trans (hval.trans v.coeFn_toW1pGraph_fst.symm)
    · apply Lp.ext
      have h : ∀ i : Fin d, ∀ᵐ x ∂volumeOn U, w.toW1pGraph.1.2 x i = v.toW1pGraph.1.2 x i :=
        fun i => (w.coeFn_toW1pGraph_snd_apply i).trans
          ((he i).trans (v.coeFn_toW1pGraph_snd_apply i).symm)
      exact (ae_all_iff.2 h).mono fun x hx => PiLp.ext hx
  exact hgraph.symm ▸ hv₀

end IsotropicDrift.Foundations.DeRham
