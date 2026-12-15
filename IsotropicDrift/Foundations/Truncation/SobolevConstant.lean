/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import IsotropicDrift.Foundations.Truncation.LevelSet
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Regular

/-!
# The Sobolev tests on a perforated domain

A test is constant almost everywhere on a neighborhood of each hole.
The Sobolev inequality implies that its real constant is nonnegative
whenever the observation set has positive measure.
-/

public section

open PDE MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Truncation

/-- Being almost everywhere constant on a neighborhood of each hole. -/
@[expose] def IsConstantNearHoles {d m : ℕ} (U : Set (Vec d)) (H : Fin m → Set (Vec d))
    (w : Vec d → ℝ) : Prop :=
  ∀ j, ∃ V : Set (Vec d), IsOpen V ∧ H j ⊆ V ∧ V ⊆ U ∧
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict V, w x = c

/-- The exterior of all the holes. -/
@[expose] def exterior {d m : ℕ} (U : Set (Vec d)) (H : Fin m → Set (Vec d)) :
    Set (Vec d) :=
  U \ ⋃ j, H j

/-- If the observation set has positive volume, an admissible smooth
cutoff has strictly positive critical seminorm there. -/
theorem exists_admissible_pos_norm {d m : ℕ} {U Z : Set (Vec d)} {H : Fin m → Set (Vec d)}
    (hU : IsOpen U) (hUB : Bornology.IsBounded U) (hH : ∀ j, IsCompact (H j))
    (hHU : ∀ j, H j ⊆ U) (hZ : MeasurableSet Z) (hsub : Z ⊆ exterior U H)
    (hvol : 0 < volume Z) (hd : 3 ≤ d) :
    ∃ w : H10Function U, IsConstantNearHoles U H w.toFun ∧
      0 < (eLpNorm w.toFun (sobolevTwoStar d) (volume.restrict Z)).toReal := by
  have hclosed : IsClosed (⋃ j, H j) := isClosed_iUnion_of_finite fun j => (hH j).isClosed
  have hExt : IsOpen (exterior U H) := hU.sdiff hclosed
  have hZfin : volume Z ≠ ∞ := ((measure_mono (hsub.trans sdiff_subset)).trans_lt
    hUB.measure_lt_top).ne
  obtain ⟨K, hKZ, hK, hμK⟩ := hZ.exists_lt_isCompact_of_ne_top hZfin hvol
  obtain ⟨V, hVo, hKV, hclV⟩ := hK.exists_isOpen_closure_subset
    (hExt.mem_nhdsSet.2 (hKZ.trans hsub))
  obtain ⟨ψ, hψ, -, hsupp, hψK⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hVo hK.isClosed hKV
  have hts : tsupport ψ = closure V := congrArg closure hsupp
  have htsU : tsupport ψ ⊆ U := hts ▸ hclV.trans sdiff_subset
  have hcomp : HasCompactSupport ψ :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (hUB.subset htsU)
  let w := H10Function.ofContDiff hU hψ hcomp htsU
  have hw : w.toFun = ψ := rfl
  refine ⟨w, ?_, ?_⟩
  · intro j
    refine ⟨U \ tsupport ψ, hU.sdiff isClosed_closure, ?_, sdiff_subset, 0, ?_⟩
    · intro x hx
      refine ⟨hHU j hx, fun hxψ => ?_⟩
      exact (hclV (hts ▸ hxψ)).2 (mem_iUnion.mpr ⟨j, hx⟩)
    · refine ae_restrict_of_forall_mem (hU.sdiff isClosed_closure).measurableSet ?_
      intro x hx
      rw [hw]
      exact image_eq_zero_of_notMem_tsupport hx.2
  · let p : ℝ≥0∞ := sobolevTwoStar d
    have hp : p ≠ 0 := by
      have h : (2 : ℝ≥0) < d := by exact_mod_cast (show 2 < d by omega)
      change (sobolevTwoStar d : ℝ≥0∞) ≠ 0
      rw [ENNReal.coe_ne_zero, sobolevTwoStar]
      exact div_ne_zero (by positivity) (tsub_pos_of_lt h).ne'
    let μ := volume.restrict Z
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hZfin
    have hμK' : 0 < μ K := by rwa [Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr hKZ]
    have hμKR : 0 < (μ K).toReal :=
      ENNReal.toReal_pos hμK'.ne' (measure_lt_top μ K).ne
    have hwLp : MemLp w.toFun p μ := by
      exact ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (hsub.trans sdiff_subset))).trans
        (eLpNormOn_sobolevTwoStar_le_euclideanFieldELpNormOn hd w)).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top
          w.toH1Function.gradMemL2.memLp_vecEuclideanNorm.eLpNorm_lt_top)
    have hnorm := const_mul_measure_rpow_le_toReal_eLpNorm hp ENNReal.coe_ne_top hwLp
      (k := 1) zero_le_one (ae_restrict_of_forall_mem hK.measurableSet fun x hx => by
        rw [hw, (hψK x).1 hx])
    simpa only [one_mul] using
      (mul_pos zero_lt_one (Real.rpow_pos_of_pos hμKR (1 / p.toReal))).trans_le hnorm

end IsotropicDrift.Foundations.Truncation
