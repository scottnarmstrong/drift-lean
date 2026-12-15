/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.SmoothPullbackMeasure
public import PDEFoundation.Sobolev.Trace.Density.Atlas
import PDEFoundation.Sobolev.W1p.Closure
import PDEFoundation.Sobolev.W1p.Smooth
import PDEFoundation.Sobolev.ClassicalOnOpenWeakGradient

/-!
# Sobolev pullback by a smooth chart

The curved-wall step of Section 4 of an earlier version, needs the chain rule
for Sobolev representatives under the nonlinear boundary reflection.
We pass the classical chain rule to the weak gradient limit.
-/

@[expose] public section

open MeasureTheory PDE Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {U V : Set (Vec d)} {φ : Vec d → Vec d}

/-- Transposed action of the derivative on a field evaluated at the mapped point. -/
noncomputable def pullbackGradient (φ : Vec d → Vec d) (G : Vec d → Vec d) : Vec d → Vec d :=
  fun x i => vecDot (G (φ x)) (fderiv ℝ φ x (basisVec i))

private theorem pullbackGradient_sub (F G : Vec d → Vec d) :
    pullbackGradient φ (F - G) = pullbackGradient φ F - pullbackGradient φ G := by
  funext x i
  simp only [pullbackGradient, vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem aestronglyMeasurable_pullbackGradient {p : ℝ≥0∞}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) (hm : Measurable φ)
    {J : ℝ≥0∞} (hJ : J ≠ ∞) (hmap : Measure.map φ (volumeOn U) ≤ J • volumeOn V)
    {G : Vec d → Vec d} (hG : GradMemLpOn V p G) (i : Fin d) :
    AEStronglyMeasurable (fun x => pullbackGradient φ G x i) (volumeOn U) := by
  have hderiv := hφ.continuousOn_fderiv_of_isOpen hU le_rfl
  unfold pullbackGradient vecDot
  simp only [← Finset.sum_apply (g := fun j x => G (φ x) j * fderiv ℝ φ x (basisVec i) j)]
  apply Finset.aestronglyMeasurable_sum
  intro j _
  have hg := (memLp_comp_and_eLpNorm_le_of_map_volumeOn_le hJ hm hmap (hG j)).1
  have hF : ContinuousOn (fun x => (fderiv ℝ φ x (basisVec i)) j) U :=
    (continuous_apply j).comp_continuousOn (hderiv.clm_apply continuousOn_const)
  exact hg.aestronglyMeasurable.mul (hF.aestronglyMeasurable hU.measurableSet)

/-- The derivative bound of the chart controls each coordinate of the
pulled-back field in Lᵖ. -/
theorem gradMemLpOn_pullbackGradient {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) (hm : Measurable φ)
    {J : ℝ≥0∞} (hJ : J ≠ ∞) (hmap : Measure.map φ (volumeOn U) ≤ J • volumeOn V)
    {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ x ∈ U, ∀ i : Fin d, vecEuclideanNorm (fderiv ℝ φ x (basisVec i)) ≤ L)
    {G : Vec d → Vec d} (hG : GradMemLpOn V p G) :
    GradMemLpOn U p (pullbackGradient φ G) ∧
      ∀ i, eLpNorm (fun x => pullbackGradient φ G x i) p (volumeOn U) ≤
        ENNReal.ofReal L * (J ^ (1 / p.toReal) *
          eLpNorm (fun x => vecEuclideanNorm (G x)) p (volumeOn V)) := by
  have hg := memLp_comp_and_eLpNorm_le_of_map_volumeOn_le hJ hm hmap hG.memLp_vecEuclideanNorm
  have hmG (i : Fin d) := aestronglyMeasurable_pullbackGradient hU hφ hm hJ hmap hG i
  have hdom (i : Fin d) : ∀ᵐ x ∂volumeOn U, ‖pullbackGradient φ G x i‖ ≤
      L * vecEuclideanNorm (G (φ x)) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    rw [Real.norm_eq_abs, pullbackGradient, mul_comm L]
    exact (abs_vecDot_le_vecEuclideanNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hD x hx i) (vecEuclideanNorm_nonneg _))
  have hLmul : MemLp (fun x => L * vecEuclideanNorm (G (φ x))) p (volumeOn U) :=
    hg.1.const_mul L
  refine ⟨fun i => hLmul.mono' (hmG i) (hdom i), fun i => ?_⟩
  refine (eLpNorm_mono_ae_real (hmG i) (hdom i)).trans ?_
  change eLpNorm (L • ((fun x => vecEuclideanNorm (G x)) ∘ φ)) p (volumeOn U) ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hL]
  exact mul_le_mul_right hg.2 _

/-- On the chart domain, the classical chain rule agrees with the
representative-level pullback of the gradient. -/
theorem classicalGradient_comp_eqOn
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    EqOn (classicalGradient (f ∘ φ)) (pullbackGradient φ (classicalGradient f)) U := by
  intro x hx
  have hdf := (hf.differentiable (by simp) (φ x)).hasFDerivAt
  have hdφ := ((hφ.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  funext i
  rw [classicalGradient_apply, (hdf.comp x hdφ).fderiv, ContinuousLinearMap.comp_apply, pullbackGradient]
  exact ContinuousLinearMap.apply_eq_vecDot_basisValues
    (fderiv ℝ f (φ x)) (fderiv ℝ φ x (basisVec i))

/-- The pullback of a smooth scalar function has its classical chain-rule
gradient as a weak gradient on the source domain. -/
theorem hasWeakGradientOn_comp_contDiff (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 1 φ U) (hUV : MapsTo φ U V) {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    HasWeakGradientOn U (f ∘ φ) (pullbackGradient φ (classicalGradient f)) := by
  have hfn : ContDiffOn ℝ 1 (f) V := ((hf).of_le (by simp)).contDiffOn
  have hs := HasWeakGradientOn.of_contDiffOn hU (hfn.comp hφ hUV)
  intro i ψ hψ hsupp hsub
  rw [hs i ψ hψ hsupp hsub]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  exact congrArg (fun G : Vec d => G i * ψ x) (classicalGradient_comp_eqOn hU hφ (hf) hx)

/-- The chart transports scalar Lᵖ convergence and Euclidean vector Lᵖ
convergence to value and weak-gradient convergence on the source domain. -/
theorem tendsto_pullback_of_tendsto_pairNorm
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) (hm : Measurable φ)
    {J : ℝ≥0∞} (hJ : J ≠ ∞) (hmap : Measure.map φ (volumeOn U) ≤ J • volumeOn V)
    {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ x ∈ U, ∀ i : Fin d, vecEuclideanNorm (fderiv ℝ φ x (basisVec i)) ≤ L)
    {p : ℝ} (hp : 1 ≤ p) (u : W1pFunction V (ENNReal.ofReal p))
    (w : ℕ → W1pFunction V (ENNReal.ofReal p))
    (h : Tendsto (fun n => w1pPairNorm V p ((w n).toFun - u.toFun) ((w n).grad - u.grad))
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => w n (φ x) - u (φ x)) (ENNReal.ofReal p)
      (volumeOn U)) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun n => eLpNorm
      (fun x => pullbackGradient φ (w n).grad x i - pullbackGradient φ u.grad x i)
      (ENNReal.ofReal p) (volumeOn U)) atTop (𝓝 0) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  let q := ENNReal.ofReal p
  have hJq : J ^ (1 / q.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ
  constructor
  · have hc := ENNReal.Tendsto.const_mul h (Or.inr hJq)
    rw [mul_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) ?_
    intro n
    have hnorm := (memLp_comp_and_eLpNorm_le_of_map_volumeOn_le hJ hm hmap
      ((w n).memLp.sub u.memLp)).2
    exact hnorm.trans (mul_le_mul_right (le_add_right le_rfl) _)
  · intro i
    let A := ENNReal.ofReal L * J ^ (1 / q.toReal)
    have hA : A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJq
    have hc := ENNReal.Tendsto.const_mul h (Or.inr hA)
    rw [mul_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => bot_le) ?_
    intro n
    have hg : GradMemLpOn V q ((w n).grad - u.grad) := fun j =>
      ((w n).gradMemLp j).sub (u.gradMemLp j)
    have hh := (gradMemLpOn_pullbackGradient hU hφ hm hJ hmap hL hD hg).2 i
    rw [pullbackGradient_sub, ← mul_assoc] at hh
    exact hh.trans (mul_le_mul_right (le_add_left le_rfl) _)

/-- A smooth change of coordinates with bounded derivative and bounded
pushforward density satisfies the Sobolev chain rule for functions
approximable by smooth functions on the target. -/
theorem hasWeakGradientOn_pullback_of_smooth_density
    (hU : IsOpen U) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hφ : ContDiffOn ℝ 1 φ U) (hm : Measurable φ) (hUV : MapsTo φ U V)
    {J : ℝ≥0∞} (hJ : J ≠ ∞) (hmap : Measure.map φ (volumeOn U) ≤ J • volumeOn V)
    {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ x ∈ U, ∀ i : Fin d, vecEuclideanNorm (fderiv ℝ φ x (basisVec i)) ≤ L)
    {p : ℝ} (hp : 1 ≤ p) (u : W1pFunction V (ENNReal.ofReal p))
    (hu : TraceLane.ApproxW1p V p u) :
    HasWeakGradientOn U (u.toFun ∘ φ) (pullbackGradient φ u.grad) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  let q := ENNReal.ofReal p
  choose f hf hfclose using fun n : ℕ =>
    hu (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  let w (n : ℕ) : W1pFunction V q := W1pFunction.ofContDiffOnIsSobolevRegularDomain
    ⟨hV.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hVb⟩
      ((hf n).of_le (by simp) : ContDiff ℝ 1 (f n))
  have hwp (n : ℕ) : MemLp (f n) q (volumeOn V) := (w n).memLp
  have hwg (n : ℕ) : GradMemLpOn V q (classicalGradient (f n)) := (w n).gradMemLp
  have hsv : MemLp (u.toFun ∘ φ) q (volumeOn U) :=
    (memLp_comp_and_eLpNorm_le_of_map_volumeOn_le hJ hm hmap u.memLp).1
  have hsg := gradMemLpOn_pullbackGradient hU hφ hm hJ hmap hL hD u.gradMemLp
  have hsv' (n : ℕ) : MemLp (f n ∘ φ) q (volumeOn U) :=
    (memLp_comp_and_eLpNorm_le_of_map_volumeOn_le hJ hm hmap (hwp n)).1
  have hsg' (n : ℕ) := gradMemLpOn_pullbackGradient hU hφ hm hJ hmap hL hD (hwg n)
  have hClose : Tendsto (fun n => w1pPairNorm V p ((w n).toFun - u.toFun)
      ((w n).grad - u.grad)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
      (fun _ => bot_le) (fun n => (hfclose n).le)
  have hT := tendsto_pullback_of_tendsto_pairNorm hU hφ hm hJ hmap hL hD hp u w hClose
  apply HasWeakGradientOn.of_tendsto_eLpNorm hsv hsg.1 hsv' (fun n => (hsg' n).1)
  · exact fun n => hasWeakGradientOn_comp_contDiff hU hφ hUV (hf n)
  · exact hT.1
  · exact hT.2

end IsotropicDrift.Foundations.Neumann
