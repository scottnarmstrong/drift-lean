/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFlat
public import IsotropicDrift.Foundations.Flattening.Weights
import IsotropicDrift.Proofs.KitMisc.Cutoff

/-!
# Sampling families indexed by construction labels

The label data give the finite sampling family, with the same core union
and radius weight as the kit specification.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal BigOperators

namespace IsotropicDrift.Proofs.KitMisc

open Construction Foundations.Flattening

variable {d : ℕ} {Ω : Set (Vec d)} {Ls : Set (Label d)} {ζ : Label d → Vec d → ℝ}

private theorem euclideanBall_eq_eBall {x : Vec d} {r : ℝ} (hr : 0 < r) :
    euclideanBall x r = eBall x r :=
  Set.ext fun _ => mem_euclideanBall_iff_vecEuclideanNorm_lt hr

/-- The sampling family carried by the labels, with each core the one-level
set of its cutoff. -/
@[expose] noncomputable def samplingFamily (h : FlatHyp Ω Ls ζ) : SamplingFamily d Ls Ω 3 where
  center i := i.val.center
  radius i := i.val.radius
  generation i := i.val.generation
  cutoff i := ζ i.val
  core i := {x | ζ i.val x = 1}
  radius_pos i := (h.2.2.1 i i.property).1
  closure_subset i := by
    rw [euclideanBall_eq_eBall (h.2.2.1 i i.property).1]
    exact (h.2.2.1 i i.property).2
  disjoint_same {i j} hne hgen := by
    rw [euclideanBall_eq_eBall (h.2.2.1 i i.property).1,
      euclideanBall_eq_eBall (h.2.2.1 j j.property).1]
    exact h.2.2.2.1 i i.property j j.property (fun e => hne (Subtype.ext e)) hgen
  cutoff_nonneg i x := ((h.2.2.2.2 i i.property).1 x).1
  cutoff_le_one i x := ((h.2.2.2.2 i i.property).1 x).2
  support_subset i := by
    rw [euclideanBall_eq_eBall (h.2.2.1 i i.property).1]
    exact (h.2.2.2.2 i i.property).2.2.2.1
  compact_support i := (h.2.2.2.2 i i.property).2.2.1
  core_measurable i := by
    obtain ⟨L, hL⟩ := (h.2.2.2.2 i i.property).2.1
    exact (isClosed_eq hL.continuous continuous_const).measurableSet
  core_subset i := by
    rw [euclideanBall_eq_eBall (h.2.2.1 i i.property).1]
    intro x hx
    apply (h.2.2.2.2 i i.property).2.2.2.1
    exact subset_tsupport _ (show ζ i.val x ≠ 0 by rw [show ζ i.val x = 1 from hx]; exact one_ne_zero)
  cutoff_eq_one _ _ hx := hx
  cutoff_lipschitz i := by
    obtain ⟨_, ⟨L, hL⟩, hcompact, _, ⟨D, hD, hw, hbound⟩, _⟩ := h.2.2.2.2 i i.property
    apply abs_sub_le_of_weakGradient hL.continuous hcompact _ hw hbound
    intro j
    have hj := hD j
    rw [Measure.restrict_univ] at hj
    exact hj.locallyIntegrable le_top
  cutoff_const {i j} hgen := by
    rw [euclideanBall_eq_eBall (h.2.2.1 j j.property).1]
    exact (h.2.2.2.2 i i.property).2.2.2.2.2 j j.property hgen

/-- The foundation ball and the kit ball coincide for a sampling label. -/
theorem samplingFamily_ball (h : FlatHyp Ω Ls ζ) (i : Ls) :
    (samplingFamily h).ball i = eBall i.val.center i.val.radius :=
  euclideanBall_eq_eBall (h.2.2.1 i i.property).1

/-- The foundation core union is the kit's union of one-level sets. -/
theorem samplingFamily_coreUnion (h : FlatHyp Ω Ls ζ) :
    (samplingFamily h).coreUnion = flatK Ls ζ := by
  ext x
  simp only [SamplingFamily.coreUnion, samplingFamily, flatK, mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.property, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩

private theorem samplingFamily_weight [Fintype Ls] (h : FlatHyp Ω Ls ζ) (i : Ls) (x : Vec d) :
    (samplingFamily h).weight i x = flatOmega Ls ζ i.val x := by
  classical
  unfold SamplingFamily.weight flatOmega
  change ζ i.val x * (∏ j ∈ Finset.univ.filter (fun j : Ls => i.val.generation < j.val.generation),
    (1 - ζ j.val x)) = _
  congr 1
  have he (j : Label d) : (∏ᶠ _ : i.val.generation < j.generation, (1 - ζ j x)) =
      if i.val.generation < j.generation then 1 - ζ j x else 1 :=
    finprod_eq_if
  simp only [he]
  rw [← finprod_subtype_eq_finprod_cond (fun j => j ∈ Ls), finprod_eq_prod_of_fintype]
  rw [Finset.prod_filter]

/-- The two radius weights agree pointwise. -/
theorem samplingFamily_radiusWeight [Fintype Ls] (h : FlatHyp Ω Ls ζ) :
    (samplingFamily h).radiusWeight = flatLambda Ls ζ := by
  funext x
  simp only [SamplingFamily.radiusWeight, flatLambda, ← finsum_subtype_eq_finsum_cond
    (fun j => j ∈ Ls), finsum_eq_sum_of_fintype, samplingFamily_weight]
  rfl

end IsotropicDrift.Proofs.KitMisc
