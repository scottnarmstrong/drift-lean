/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.W1p.ZeroBoundary
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Density of supported smooth data in scalar (L^p)

This adapts
`Homogenization.exists_contDiff_scalarL2_tsupport_subset_eLpNorm_sub_le`
and `Homogenization.denseRange_h1WeakTestFunction_toScalarL2`
to finite exponents.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem exists_supported_cutoff_Lp {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (hUf : volume U ≠ ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {g : Vec d → ℝ} (hg : MemLp g p (volumeOn U)) (hgs : ContDiff ℝ (⊤ : ℕ∞) g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : WeakTestFunction U,
      eLpNorm (g - φ.toFun) p (volumeOn U) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hδLe⟩ := hg.eLpNorm_indicator_le hp
    hpt (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨K, hKU, hKc, hKcl, hμK⟩ :=
    hU.measurableSet.exists_isCompact_isClosed_sdiff_lt (μ := volume) hUf hδ.ne'
  obtain ⟨L, hLc, hLcl, hKL, hLU⟩ := exists_compact_closed_between hKc hU hKU
  obtain ⟨η, hηone, hηzero, hηrng⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (I := 𝓘(ℝ, Vec d)) hKcl hKL
  let ψ : Vec d → ℝ := fun x => η x * g x
  have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ := η.contMDiff.contDiff.mul hgs
  have hψsupp : Function.support ψ ⊆ L := by
    intro x hx
    by_contra h
    exact hx (by simp [ψ, hηzero x h])
  let φ : WeakTestFunction U :=
    ⟨ψ, hψs, HasCompactSupport.of_support_subset_isCompact hLc hψsupp,
      (closure_minimal hψsupp hLcl).trans hLU⟩
  refine ⟨φ, ?_⟩
  have hμsmall : volumeOn U (U \ K) ≤ δ := by
    rw [volumeOn, Measure.restrict_apply (hU.measurableSet.diff hKcl.measurableSet),
      inter_eq_self_of_subset_left sdiff_subset]
    exact hμK.le
  have hbound := hδLe (U \ K) (hU.measurableSet.diff hKcl.measurableSet) hμsmall
  refine (eLpNorm_mono_ae (hg.aestronglyMeasurable.sub (φ.memLp_toFun p).aestronglyMeasurable) ?_).trans hbound
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  by_cases hxK : x ∈ K
  · have hηx : η x = 1 := hηone.self_of_nhdsSet x hxK
    simp [φ, ψ, hηx, hxK]
  · have hD : x ∈ U \ K := ⟨hx, hxK⟩
    rw [indicator_of_mem hD]
    change ‖g x - η x * g x‖ ≤ ‖g x‖
    rw [← one_sub_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hηrng x).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 (hηrng x).1)

/-- Smooth compactly supported tests in the open solve set are dense
in scalar (L^p) at every finite exponent at least one. -/
theorem denseRange_weakTest_toScalarLp {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (hUf : volume U ≠ ⊤) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    DenseRange (fun φ : WeakTestFunction U => φ.toScalarLp p) := by
  have hp : 1 ≤ p := Fact.out
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  obtain ⟨g, hgc, hgs, hErr⟩ := MemLp.exist_eLpNorm_sub_le (μ := volumeOn U)
    hpt hp (Lp.memLp f) (half_pos hε)
  have hg : MemLp g p (volumeOn U) := (hgs.continuous.memLp_of_hasCompactSupport hgc).restrict U
  obtain ⟨φ, hφ⟩ := exists_supported_cutoff_Lp hU hUf hp hpt hg hgs (half_pos hε)
  refine ⟨φ.toScalarLp p, ⟨φ, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_comm, Lp.dist_def]
  have hE : eLpNorm (⇑f - ⇑(φ.toScalarLp p)) p (volumeOn U) = eLpNorm (⇑f - φ.toFun) p (volumeOn U) :=
    eLpNorm_congr_ae (by
      filter_upwards [φ.coeFn_toScalarLp p] with x hx
      simp only [Pi.sub_apply, hx])
  rw [hE]
  have hsum : (⇑f - φ.toFun) = (⇑f - g) + (g - φ.toFun) := by abel
  rw [hsum]
  have h := (eLpNorm_add_le hp).trans (add_le_add hErr hφ)
  have h' : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
    congr 1
    ring
  rw [h'] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hε.le)

end IsotropicDrift.Foundations.Bogovskii
