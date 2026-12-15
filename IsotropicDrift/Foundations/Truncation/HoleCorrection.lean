/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.ZeroBoundaryCutoff
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.Sobolev.Ch4.Truncation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Filling one compact hole

A Sobolev function which is constant on a collar of a compact hole can be
filled by this constant. The correction has zero trace and vanishes off
the hole. Its gradient is the negative of the original gradient on the
hole and zero almost everywhere elsewhere.
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Truncation

/-- The correction for filling a compact hole across a constant collar. -/
theorem exists_hole_correction {d : ℕ} {U H O : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hH : IsCompact H) (hO : IsOpen O)
    (hHO : H ⊆ O) (hOU : O ⊆ U) (u : H1Function U) (c : ℝ)
    (hcollar : EqOn u.toFun (fun _ => c) (O \ H)) :
    ∃ (p : H10Function U) (V : Set (Vec d)), IsOpen V ∧ H ⊆ V ∧ V ⊆ O ∧
      EqOn (fun x => u x + p.toFun x) (fun _ => c) V ∧
      p.toFun = H.indicator (fun x => c - u x) ∧
      (∀ᵐ x ∂volume.restrict U, p.grad x = - H.indicator u.grad x) := by
  have hUb : Bornology.IsBounded U := hU.isBoundedDomain.isBounded
  have hfin : volume U ≠ ∞ := hUb.measure_lt_top.ne
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  obtain ⟨W, hWo, hHW, hclW⟩ := hH.exists_isOpen_closure_subset (hO.mem_nhdsSet.2 hHO)
  obtain ⟨V, hVo, hHV, hclV⟩ := hH.exists_isOpen_closure_subset (hWo.mem_nhdsSet.2 hHW)
  obtain ⟨η, hη, hη01, hsupp, hηone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) hWo isClosed_closure hclV
  have hts : tsupport η = closure W := congrArg closure hsupp
  have htsO : tsupport η ⊆ O := hts ▸ hclW
  have htsU := htsO.trans hOU
  have hηc : HasCompactSupport η :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (hUb.subset htsU)
  let z := H1Function.const (U := U) c - u
  let p := z.mulContDiffHasCompactSupportToH10 hU hη hηc htsU
  have hp (x : Vec d) : p.toFun x = η x * (c - u x) :=
    congrFun (z.mulContDiffHasCompactSupportToH10_toFun hU hη hηc htsU) x
  have hpgrad (x : Vec d) :
      p.grad x = η x • (-u.grad x) + (c - u x) • classicalGradient η x := by
    rw [z.mulContDiffHasCompactSupportToH10_grad hU hη hηc htsU]
    simp only [z, H1Function.sub_grad, H1Function.grad_const, zero_sub,
      H1Function.sub_toFun, H1Function.const_apply]
  have hVW := subset_closure.trans hclV
  have hVO : V ⊆ O := hVW.trans (subset_closure.trans hclW)
  refine ⟨p, V, hVo, hHV, hVO, ?_, ?_, ?_⟩
  · intro x hx
    change u x + p.toFun x = c
    rw [hp, (hηone x).1 (subset_closure hx), one_mul]
    abel
  · funext x
    rw [hp]
    by_cases hx : x ∈ H
    · rw [indicator_of_mem hx, (hηone x).1 (subset_closure (hHV hx)), one_mul]
    · rw [indicator_of_notMem hx]
      by_cases hxη : x ∈ tsupport η
      · rw [hcollar ⟨htsO hxη, hx⟩, sub_self, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hxη, zero_mul]
  · filter_upwards [grad_ae_zero_on_level_set hU.1 hfin u c] with x hxg
    rw [hpgrad]
    by_cases hx : x ∈ H
    · have hx1 := (hηone x).1 (subset_closure (hHV hx))
      have hηle (y : Vec d) : η y ≤ 1 := (hη01 (mem_range_self y)).2
      have hmax : IsMaxOn η univ x := fun y _ => hx1.symm ▸ hηle y
      have hdη : fderiv ℝ η x = 0 := hmax.isLocalMax (by simp) |>.fderiv_eq_zero
      have hgradη : classicalGradient η x = 0 := by
        funext i
        rw [classicalGradient_apply, hdη]
        rfl
      rw [indicator_of_mem hx, hx1, one_smul, hgradη, smul_zero, add_zero]
    · rw [indicator_of_notMem hx, neg_zero]
      by_cases hxη : x ∈ tsupport η
      · have hxc : u x = c := hcollar ⟨htsO hxη, hx⟩
        rw [hxg hxc, neg_zero, smul_zero, hxc, sub_self, zero_smul, add_zero]
      · have hgradη : classicalGradient η x = 0 := by
          funext i
          rw [classicalGradient_apply, fderiv_of_notMem_tsupport ℝ hxη]
          rfl
        rw [image_eq_zero_of_notMem_tsupport hxη, zero_smul, hgradη, smul_zero, add_zero]

end IsotropicDrift.Foundations.Truncation
