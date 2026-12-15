/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CutFill
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower

/-!
# Gradient bound for the cut fill

This is the estimate for the filled test function in the source term,
with its original zero-trace representative retained
(Section 11 and Section 8).
-/

public section

open MeasureTheory Filter Set PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)} {kit : Kit d}

private theorem vecLpNorm_sq {D : Set (Vec d)} {v : Vec d → Vec d} (hv : MemVectorL2On D v) :
    (vecLpNorm 2 D v).toReal ^ 2 = ∫ x in D, vecNormSq (v x) := by
  rw [vecLpNorm, toReal_eLpNorm_two_sq_eq_integral_sq hv.memLp_vecEuclideanNorm]
  simp only [vecEuclideanNorm_sq]

private theorem nonneg_sq_le_sq_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs a, ← sq_abs b]
  exact sq_le_sq.mpr (by simpa only [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)] using hab)

/-- Estimate the cut fill of a zero-trace test by the test gradient off
`H(3.20)`, on the entire comparison window (Section 11). -/
theorem exists_cutFill_h10_grad_bound
    (hstand : κ.Standing p) (hfill : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S N H) (hU : IsFillWindow U)
    (hfin : (labelsInside H 3.6 (fillComponents H U)).Finite)
    (w : H10Function U) :
    ∃ W : H10Function U,
      W.toFun =ᵐ[volume.restrict U] cutFill kit H U w.toFun ∧
      (vecLpNorm 2 U W.grad).toReal ≤ (κ.C ^ (N + 1) + 1) *
        (vecLpNorm 2 (U \ fillBalls H 3.20) w.grad).toReal := by
  classical
  let C := fillComponents H U
  let D := U ∩ C
  let I := labelsInside H 3.6 C
  let K := fillBalls H 3.20
  let L := κ.C ^ (N + 1)
  have hD : IsOpen D := hU.1.inter isOpen_fillComponents
  have hDU : D ⊆ U := inter_subset_left
  obtain ⟨δ, Dw, hδ, hDδ, hDw, _, hnorm, _⟩ := exists_cutFill_change hstand hfill hH hU hfin
    w.toH1Function ⟨w.toH1Function.toW1pFunction, w.hasSupportedSmoothApproximation,
      EventuallyEq.rfl, EventuallyEq.rfl⟩
  let δU := δ.zeroExtend hU.1 hD hDU
  let W := h10Sub w (h10Sub (h10Sub δU δU) δU)
  have hval (x : Vec d) : W.toFun x = w x + δU x := by
    simp only [W, h10Sub_toH1Function, H1Function.sub_toFun]
    abel
  have hgradEq (x : Vec d) : W.grad x = w.grad x + δU.grad x := by
    simp only [W, h10Sub_toH1Function, H1Function.sub_grad]
    abel
  refine ⟨W, ?_, ?_⟩
  · filter_upwards [hδ] with x hx
    change δU.toFun x = cutFill kit H U w.toFun x - w x at hx
    rw [hval, hx]
    abel
  have hgrad (x : Vec d) : W.grad x = w.grad x + D.indicator δ.grad x := by
    rw [hgradEq, H10Function.zeroExtend_grad]
  have hDg : W.grad =ᵐ[volume.restrict D] Dw := by
    filter_upwards [hDδ, ae_restrict_mem hD.measurableSet] with x hx hxD
    rw [hgrad, indicator_of_mem hxD, hx]
    abel
  have hOg : W.grad =ᵐ[volume.restrict (U \ D)] w.grad := by
    filter_upwards [ae_restrict_mem (hU.1.measurableSet.diff hD.measurableSet)] with x hx
    rw [hgrad, indicator_of_notMem hx.2, add_zero]
  have hDK : D \ fillBalls I 3.20 ⊆ U \ K := by
    rintro x ⟨hxD, hx⟩
    refine ⟨hDU hxD, ?_⟩
    intro hxK
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hxK
    have h36 : x ∈ eBall β.center (3.6 * (cRad d * β.radius)) :=
      (show vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius) from hxβ).trans
        (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))
    have hxH : x ∈ fillBalls H 3.6 := mem_iUnion₂.mpr ⟨β, hβ, h36⟩
    exact hx (mem_iUnion₂.mpr ⟨β, ⟨hβ, fun y hy => mem_iUnion₂.mpr
      ⟨x, ⟨hxH, hxD.1⟩, ball_subset_component (by norm_num) hH hβ h36 hy⟩⟩, hxβ⟩)
  have hOK : U \ D ⊆ U \ K := by
    rintro x ⟨hxU, hxD⟩
    refine ⟨hxU, fun hxK => hxD (?_ : x ∈ D)⟩
    rw [show D = U ∩ fillBalls H 3.6 from inter_fillComponents]
    obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hxK
    exact ⟨hxU, mem_iUnion₂.mpr ⟨β, hβ,
      (show vecEuclideanNorm (x - β.center) < 3.20 * (cRad d * β.radius) from hxβ).trans
        (mul_lt_mul_of_pos_right (by norm_num) (expanded_radius_pos hH hβ))⟩⟩
  have hmono {A B : Set (Vec d)} (hs : A ⊆ B) : vecLpNorm 2 A w.grad ≤ vecLpNorm 2 B w.grad :=
    eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hs)
  let a := (vecLpNorm 2 (U \ K) w.grad).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hwa : MemVectorL2On (U \ K) w.grad := fun i =>
    (w.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume sdiff_subset)
  have htop : vecLpNorm 2 (U \ K) w.grad ≠ ∞ := hwa.memLp_vecEuclideanNorm.eLpNorm_ne_top
  have hL : 0 ≤ L := pow_nonneg (zero_le_one.trans κ.one_le_C) _
  have hDnorm : (vecLpNorm 2 D Dw).toReal ≤ L * a := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop)
      (hnorm.trans (mul_le_mul_right (hmono hDK) _))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] at h
  have hOnorm : (vecLpNorm 2 (U \ D) w.grad).toReal ≤ a :=
    ENNReal.toReal_mono htop (hmono hOK)
  have ho : MemVectorL2On (U \ D) w.grad := fun i =>
    (w.gradMemL2 i).mono_measure (Measure.restrict_mono_set volume sdiff_subset)
  have hInt := integrableOn_vecNormSq_of_memVectorL2On W.gradMemL2
  have hsplit : (vecLpNorm 2 U W.grad).toReal ^ 2 =
      (vecLpNorm 2 D Dw).toReal ^ 2 + (vecLpNorm 2 (U \ D) w.grad).toReal ^ 2 := by
    rw [vecLpNorm_sq W.gradMemL2, vecLpNorm_sq hDw, vecLpNorm_sq ho,
      ← integral_inter_add_sdiff hD.measurableSet hInt, inter_eq_right.mpr hDU,
      integral_congr_ae (hDg.mono fun _ hx => congrArg vecNormSq hx),
      integral_congr_ae (hOg.mono fun _ hx => congrArg vecNormSq hx)]
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) ha)
  rw [hsplit]
  refine (add_le_add (nonneg_sq_le_sq_of_le ENNReal.toReal_nonneg hDnorm)
    (nonneg_sq_le_sq_of_le ENNReal.toReal_nonneg hOnorm)).trans ?_
  nlinarith only [mul_nonneg (mul_nonneg hL ha) ha]

end IsotropicDrift.Foundations.ConstitutiveCore
