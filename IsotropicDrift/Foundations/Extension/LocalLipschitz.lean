/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.LipschitzWeak
public import PDEFoundation.Sobolev.Ch4.Local
public import PDEFoundation.Sobolev.ClassicalGradient
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.Compactness.Lindelof

/-!
# Weak gradients of locally Lipschitz fillings

Section 4 of an earlier version. A scalar fill with local Lipschitz
regularity has its classical gradient as weak gradient whenever the local
integrability conditions hold.
-/

public section

open Set PDE PDE.Ch4Infra MeasureTheory Filter Metric
open scoped NNReal Topology

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {U : Set (Vec d)}

/-- A Lipschitz function on an open set has its classical weak gradient there. -/
theorem hasWeakGradientOn_of_lipschitzOnWith {f : Vec d → ℝ} {K : ℝ≥0}
    (hU : IsOpen U) (hf : LipschitzOnWith K f U) :
    HasWeakGradientOn U f (classicalGradient f) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have hE : EucLip (K : ℝ) g :=
    EucLip.of_norm NNReal.zero_le_coe fun x y => by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hg.dist_le_mul x y
  intro i ψ hψ hψc hψU
  have h := (hE.hasWeakPartialDerivOn_univ NNReal.zero_le_coe i).restrict hU (subset_univ _)
    ψ hψ hψc hψU
  have hval : ∀ᵐ x ∂volumeOn U, f x = g x :=
    (ae_restrict_mem hU.measurableSet).mono fun x hx => hfg hx
  have hgrad : ∀ᵐ x ∂volumeOn U, classicalGradient f x i = fderiv ℝ g x (basisVec i) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec d))) hU.measurableSet] with x hx
    have hl : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
    have hloc : f =ᶠ[𝓝 x] g := hl.mono fun _ hy => hfg hy
    rw [classicalGradient, hloc.fderiv_eq]
  have hval' : (fun x => f x * fderiv ℝ ψ x (basisVec i)) =ᵐ[volumeOn U]
      (fun x => g x * fderiv ℝ ψ x (basisVec i)) :=
    hval.mono fun x hx => congrArg (· * fderiv ℝ ψ x (basisVec i)) hx
  have hgrad' : (fun x => classicalGradient f x i * ψ x) =ᵐ[volumeOn U]
      (fun x => fderiv ℝ g x (basisVec i) * ψ x) :=
    hgrad.mono fun x hx => congrArg (· * ψ x) hx
  rw [integral_congr_ae hval', integral_congr_ae hgrad']
  exact h

/-- Local Lipschitz regularity suffices to identify the weak gradient of an
integrable filling. Local integrability is needed for the locality theorem. -/
theorem hasWeakGradientOn_of_locally_lipschitz {f : Vec d → ℝ} (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U volume)
    (hg : ∀ i, LocallyIntegrableOn (fun x => classicalGradient f x i) U volume)
    (hlocal : ∀ x ∈ U, ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ LipschitzOnWith K f (ball x r)) :
    HasWeakGradientOn U f (classicalGradient f) := by
  apply Ch4Infra.hasWeakGradientOn_of_local hU hf hg
  intro x hx
  obtain ⟨r, K, hr, hlip⟩ := hlocal x hx
  refine ⟨U ∩ ball x r, hU.inter isOpen_ball, ⟨hx, mem_ball_self hr⟩, inter_subset_left, ?_⟩
  exact hasWeakGradientOn_of_lipschitzOnWith (hU.inter isOpen_ball) (hlip.mono inter_subset_right)

/-- Local Lipschitz neighborhoods give differentiability almost everywhere
on the open region they cover. -/
theorem ae_differentiableAt_of_locally_lipschitz {f : Vec d → ℝ}
    (hlocal : ∀ x ∈ U, ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ LipschitzOnWith K f (ball x r)) :
    ∀ᵐ x ∂volumeOn U, DifferentiableAt ℝ f x := by
  classical
  choose r K hr hK using fun x : U => hlocal x x.property
  let B (x : U) := ball (x : Vec d) (r x)
  have hcov : U ⊆ ⋃ x : U, B x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩
  obtain ⟨T, hT, heq⟩ := TopologicalSpace.isOpen_iUnion_countable B (fun _ => isOpen_ball)
  have hsub : U ⊆ ⋃ j ∈ T, B j := hcov.trans heq.symm.subset
  have : Countable T := hT.to_subtype
  have hall : ∀ᵐ x ∂volumeOn (⋃ j : T, B j.1), DifferentiableAt ℝ f x := by
    apply (ae_restrict_iUnion_iff _ _).2
    intro j
    obtain ⟨g, hg, he⟩ := (hK j.1).extend_real
    filter_upwards [ae_restrict_of_ae hg.ae_differentiableAt,
      ae_restrict_mem (μ := (volume : Measure (Vec d))) isOpen_ball.measurableSet] with x hx hxB
    have hmem : B j.1 ∈ 𝓝 x := isOpen_ball.mem_nhds hxB
    exact hx.congr_of_eventuallyEq (he.eventuallyEq_of_mem hmem)
  exact hall.filter_mono (ae_mono (Measure.restrict_mono
    (hsub.trans (by rw [biUnion_eq_iUnion])) le_rfl))

end IsotropicDrift.Foundations.Extension
