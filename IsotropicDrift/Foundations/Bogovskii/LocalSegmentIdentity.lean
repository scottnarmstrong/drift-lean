/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.SegmentPotentialApproximation
public import IsotropicDrift.Foundations.Bogovskii.CompactSmoothCutoff
import IsotropicDrift.Foundations.DeRham.RayKernel
import PDEFoundation.Sobolev.Ch4.Compact
import PDEFoundation.Sobolev.W1p.Product

/-!
# The scalar segment identity on star-shaped patches

Section 7 of an earlier version. Compactly many endpoint
segments lie in a common compact subset of the open patch. A single
cutoff reduces each such family to supported smooth approximation.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem mem_endpoint_segment {d : ℕ} (x y : Vec d) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    x + s • (y - x) ∈ segment ℝ y x := by
  rw [segment_symm, segment_eq_image_lineMap]
  exact ⟨s, ⟨hs.1.le, hs.2⟩, by rw [AffineMap.lineMap_apply_module]; module⟩

private theorem ae_segmentPotential_grad_on_compact {d : ℕ} (hd : 0 < d)
    {U A B V K : Set (Vec d)} (hU : IsOpen U) (hA : MeasurableSet A)
    (hB : IsCompact B) (hK : IsCompact K) (hAB : A ⊆ B) (hBU : B ⊆ U) (hKU : K ⊆ U)
    (hA₀ : volume A ≠ 0) (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V)
    {D : ℝ} (hVD : HasEuclideanDiameterLE V D) (hD : 0 < D)
    (hseg : ∀ x ∈ U, ∀ y ∈ B, segment ℝ y x ⊆ U)
    (u : H1Function U) :
    ∀ᵐ x ∂volumeOn K, segmentPotential U A u.grad x = integralAverage A u - u x := by
  let L := DeRham.segmentRegion B K ∪ (B ∪ K)
  have hL : IsCompact L := (DeRham.isCompact_segmentRegion hB hK).union (hB.union hK)
  have hLU : L ⊆ U := by
    apply union_subset _ (union_subset hBU hKU)
    rintro _ ⟨y, hy, z, hz, h⟩
    exact hseg z (hKU hz) y hy h
  obtain ⟨η, hη, hηc, hηU, hη₁⟩ := exists_compactSmoothCutoff_one_nhds hL hU hLU
  let w := (u.toW1pFunction.mulContDiffHasCompactSupport hη hηc).toH1Function
  have hW (x : Vec d) (hx : x ∈ L) : w x = u x ∧ w.grad x = u.grad x := by
    have hηx := hη₁.filter_mono (nhds_le_nhdsSet hx)
    have hDη : classicalGradient η x = 0 := by
      have he := (hasFDerivAt_const (𝕜 := ℝ) x (c := (1 : ℝ))).congr_of_eventuallyEq hηx
      ext i
      rw [classicalGradient_apply, he.fderiv]
      rfl
    have hto : w.toFun = fun x => η x * u x :=
      W1pFunction.mulContDiffHasCompactSupport_toFun _ hη hηc
    have hgr : w.grad = fun x => η x • u.grad x + u x • classicalGradient η x :=
      W1pFunction.mulContDiffHasCompactSupport_grad _ hη hηc
    constructor
    · rw [hto]
      simp only [hηx.self_of_nhds, one_mul]
    · rw [hgr]
      simp only [hηx.self_of_nhds, hDη, one_smul, smul_zero, add_zero]
  have hw0 (x : Vec d) (_ : x ∈ U) (hx : x ∉ tsupport η) : w.toFun x = 0 := by
    change (u.toW1pFunction.mulContDiffHasCompactSupport hη hηc).toFun x = 0
    rw [W1pFunction.mulContDiffHasCompactSupport_toFun]
    change η x * u x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  obtain ⟨hwA⟩ := Ch4Infra.nonempty_supportedSmoothApproximation_of_compact hU w hηU hηc hw0
  have hw := segmentPotential_grad_of_supportedApproximation hd hU hA (hAB.trans hBU)
    hA₀ hV hUV hVD hD (fun x hx y hy => hseg x hx y (hAB hy)) w hwA
  have he (x : Vec d) (hx : x ∈ K) : segmentPotential U A w.grad x = segmentPotential U A u.grad x := by
    unfold segmentPotential
    congr 1
    apply setIntegral_congr_fun hA
    intro y hy
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    let z := x + s • (y - x)
    have hz : z ∈ DeRham.segmentRegion B K :=
      ⟨y, hAB hy, x, hx, mem_endpoint_segment x y hs⟩
    have hwg := (hW z (Or.inl hz)).2
    change vecDot (U.indicator w.grad z) (y - x) = vecDot (U.indicator u.grad z) (y - x)
    rw [indicator_of_mem (hLU (Or.inl hz)), indicator_of_mem (hLU (Or.inl hz)), hwg]
  have hm : integralAverage A w = integralAverage A u := by
    unfold integralAverage
    congr 1
    apply setIntegral_congr_fun hA
    exact fun y hy => (hW y (Or.inr (Or.inl (hAB hy)))).1
  have hw' := hw.filter_mono (ae_mono (Measure.restrict_mono_set volume hKU))
  filter_upwards [hw', ae_restrict_mem hK.isClosed.measurableSet] with x hx hxK
  rw [← he x hxK, hx, hm, (hW x (Or.inr (Or.inr hxK))).1]

/-- On an open patch that is star-shaped about a compact set of
averaging centres, the segment primitive of a Sobolev gradient is
exactly the average difference. -/
theorem segmentPotential_h1_gradient {d : ℕ} (hd : 0 < d)
    {U A B V : Set (Vec d)} (hU : IsOpen U) (hA : MeasurableSet A)
    (hB : IsCompact B) (hAB : A ⊆ B) (hBU : B ⊆ U) (hA₀ : volume A ≠ 0)
    (hV : IsOpenBoundedConvexDomain V) (hUV : U ⊆ V) {D : ℝ}
    (hVD : HasEuclideanDiameterLE V D) (hD : 0 < D)
    (hseg : ∀ x ∈ U, ∀ y ∈ B, segment ℝ y x ⊆ U) (u : H1Function U) :
    segmentPotential U A u.grad =ᵐ[volumeOn U] fun x => integralAverage A u - u x := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K (n : ℕ) := Set.image Subtype.val (compactCovering U n)
  have hK (n : ℕ) : IsCompact (K n) := (isCompact_compactCovering U n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := fun _ ⟨x, _, he⟩ => he ▸ x.2
  have he : U = ⋃ n, K n := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
      exact mem_iUnion.mpr ⟨n, ⟨⟨x, hx⟩, hn, rfl⟩⟩
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hKU n hn
  change ∀ᵐ x ∂volume.restrict U, _
  rw [congrArg (fun S => (volume : Measure (Vec d)).restrict S) he]
  exact (ae_restrict_iUnion_iff K _).mpr fun n =>
    ae_segmentPotential_grad_on_compact hd hU hA hB (hK n) hAB hBU (hKU n) hA₀ hV hUV hVD hD hseg u

end IsotropicDrift.Foundations.Bogovskii
