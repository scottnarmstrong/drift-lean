/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.CurrentGluing
import IsotropicDrift.Foundations.ConstitutiveCore.SamplingCutoff
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# The weak equation for the constitutive current

The sampling corrections preserve the weak equation on the comparison
window and pair to zero against any gradient on a union of whole components
(Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {κ : KitConstants d} {p : ConstructionParams d}
  {N : ℕ} {H : Set (Label d)} {U : Set (Vec d)} {kit : Kit d}

/-- The weak equation restricted to an open subset, using a zero-extended
test function. -/
theorem setIntegral_weak_current_restrict {q : Vec d → Vec d} {f : Vec d → ℝ}
    (hU : IsOpen U) {D : Set (Vec d)} (hD : IsOpen D) (hDU : D ⊆ U)
    (hEq : ∀ φ : H10Function U,
      ∫ x in U, vecDot (q x) (φ.grad x) = ∫ x in U, f x * φ x)
    (φ : H10Function D) :
    ∫ x in D, vecDot (q x) (φ.grad x) = ∫ x in D, f x * φ x := by
  classical
  have he := hEq (φ.zeroExtend hU hD hDU)
  rw [H10Function.zeroExtend_toFun, H10Function.zeroExtend_grad] at he
  have hJ : (fun x => vecDot (q x) (D.indicator φ.grad x)) =
      D.indicator (fun x => vecDot (q x) (φ.grad x)) := by
    funext x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hF : (fun x => f x * D.indicator φ.toFun x) =
      D.indicator (fun x => f x * φ x) := by
    funext x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  rw [hJ, hF, integral_indicator hD.measurableSet, integral_indicator hD.measurableSet,
    Measure.restrict_restrict hD.measurableSet, inter_eq_left.mpr hDU] at he
  exact he

/-- The exact current representative is in `L²(U)` and preserves the weak
equation. In a saturated subset of a cube its pairing against gradients
agrees with that of the original current (Section 11). -/
theorem constitutiveQhat_weak_and_local_pairing (hH : IsAdmissibleHierarchy p.S N H)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hsupp : ∀ β ∈ H, tsupport (sampCutoff H (sampLabel β)) ⊆
      closedEBall β.center (0.51 * (cRad d * β.radius)))
    (hflat : FlatSpec κ kit.currentRep) {q : Vec d → Vec d} {f : Vec d → ℝ}
    (hq : VecMemLp 2 U q) (hf : MemLp f 2 (volume.restrict U))
    (heq : ∀ φ : H10Function U,
      ∫ x in U, vecDot (q x) (φ.grad x) = ∫ x in U, f x * φ x) :
    let qhat := constitutiveQhat kit H U q f
    VecMemLp 2 U qhat ∧
    (∀ φ : H10Function U, ∫ x in U, vecDot (qhat x) (φ.grad x) = ∫ x in U, f x * φ x) ∧
    ∀ {E D : Set (Vec d)}, MeasurableSet E → E ⊆ U → E ⊆ D →
      (∀ x ∈ E, x ∈ fillBalls H 10 → closure (connectedComponentIn (fillBalls H 10) x) ⊆ U →
        connectedComponentIn (fillBalls H 10) x ⊆ E) →
      ∀ w : H1Function D,
        (∫ x in E, vecDot (qhat x) (w.grad x)) = ∫ x in E, vecDot (q x) (w.grad x) := by
  intro qhat
  obtain ⟨hm, hp⟩ := constitutiveQhat_memL2_and_pairing hH hU hUb kit hq (f := f) fun x _ hxU => by
    let C := connectedComponentIn (fillBalls H 10) x
    let Ls := sampLabel '' labelsInside H 10 C
    have hCU : C ⊆ U := subset_closure.trans hxU
    have ho : IsOpen C := (isOpen_biUnion fun β (_ : β ∈ H) =>
      isOpen_eBall β.center (10 * (cRad d * β.radius))).connectedComponentIn
    have hC := sampCutoff_flatHyp hH ho (hUb.subset hCU) hsupp
    have hres := (hflat C Ls (sampCutoff H) hC).1 q f
      ⟨fun i => (hq i).mono_measure (Measure.restrict_mono_set volume hCU),
        hf.mono_measure (Measure.restrict_mono_set volume hCU),
        setIntegral_weak_current_restrict hU ho hCU heq⟩
    obtain ⟨hqc, ⟨R, hR, hRp⟩, _⟩ := hres
    refine ⟨hqc, R, hR, fun β hβ => ?_⟩
    obtain ⟨hMem, hSupp, hOrt⟩ := hRp β hβ
    refine ⟨fun i => ?_, Eventually.of_forall hSupp, hOrt⟩
    exact (hMem i).mono_measure (Measure.restrict_mono_set volume (subset_univ C))
  refine ⟨hm, ?_, hp⟩
  intro φ
  refine (hp hU.measurableSet Subset.rfl Subset.rfl
    (fun x _ _ hx => subset_closure.trans hx) φ.toH1Function).trans (heq φ)

end IsotropicDrift.Foundations.ConstitutiveCore
