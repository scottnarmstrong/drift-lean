/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
public import PDEFoundation.Sobolev.H1.Pairing
import IsotropicDrift.Foundations.ConstitutiveCore.CurrentGluing
import IsotropicDrift.Foundations.ConstitutiveCore.ComponentEnclosure
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# Weak equation of the constitutive current

The paper, Section 15, via
Section 11 and Section 8.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ} {p : ConstructionParams d} {N : ℕ} {H : Set (Label d)}
variable {U : Set (Vec d)} {q : Vec d → Vec d} {F : Vec d → ℝ}

/-- A weak current equation restricts to an open subdomain by zero-extending
the H¹₀ test. -/
theorem current_equation_restrict (hU : IsOpen U) {C : Set (Vec d)}
    (hC : IsOpen C) (hCU : C ⊆ U)
    (heq : ∀ t : H10Function U, (∫ x in U, vecDot (q x) (t.grad x)) = ∫ x in U, F x * t x)
    (t : H10Function C) :
    (∫ x in C, vecDot (q x) (t.grad x)) = ∫ x in C, F x * t x := by
  have h := heq (t.zeroExtend hU hC hCU)
  have hdot : (fun x => vecDot (q x) (C.indicator t.grad x)) =
      C.indicator (fun x => vecDot (q x) (t.grad x)) := by
    funext x
    by_cases hx : x ∈ C
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hmul : (fun x => F x * C.indicator t.toFun x) =
      C.indicator (fun x => F x * t x) := by
    funext x
    by_cases hx : x ∈ C
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, mul_zero]
  change (∫ x in U, vecDot (q x) ((t.zeroExtend hU hC hCU).grad x)) =
    ∫ x in U, F x * (t.zeroExtend hU hC hCU).toFun x at h
  rw [H10Function.zeroExtend_grad, H10Function.zeroExtend_toFun, hdot, hmul,
    setIntegral_indicator hC.measurableSet, setIntegral_indicator hC.measurableSet,
    inter_eq_right.mpr hCU] at h
  exact h

/-- The source equation is preserved by the local current representatives of
`l.flattening(ii)` on the interior components, as used at Section 15.
The local admissibility premises here are those of `l.flattening(ii)` at Section 11. -/
theorem constitutiveQhat_weak_equation (hH : IsAdmissibleHierarchy p.S N H)
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) {κ : KitConstants d} {kit : Kit d}
    (hflat : FlatSpec κ kit.currentRep) (hq : MemVectorL2On U q)
    (hF : MemLp F 2 (volume.restrict U))
    (heq : ∀ t : H10Function U, (∫ x in U, vecDot (q x) (t.grad x)) = ∫ x in U, F x * t x)
    (hsamp : ∀ x ∈ fillBalls H 10, closure (connectedComponentIn (fillBalls H 10) x) ⊆ U →
      let C := connectedComponentIn (fillBalls H 10) x
      FlatHyp C (sampLabel '' labelsInside H 10 C) (sampCutoff H)) :
    let qhat := constitutiveQhat kit H U q F
    MemVectorL2On U qhat ∧
      ∀ t : H10Function U, (∫ x in U, vecDot (qhat x) (t.grad x)) = ∫ x in U, F x * t x := by
  have hlocal (x : Vec d) (hx : x ∈ fillBalls H 10)
      (hclosure : closure (connectedComponentIn (fillBalls H 10) x) ⊆ U) :=
    hsamp x hx hclosure
  obtain ⟨hm, hp⟩ := constitutiveQhat_memL2_and_pairing hH hU hUb kit hq (f := F) (by
    intro x hx hclosure C Ls qc
    have hs : FlatHyp C Ls (sampCutoff H) := hlocal x hx hclosure
    have hCU : C ⊆ U := subset_closure.trans hclosure
    have hle := Measure.restrict_mono_set volume hCU
    obtain ⟨hqc, ⟨R, hsum, hR⟩, _⟩ :=
      (hflat C Ls (sampCutoff H) hs).1 q F
        ⟨fun i => (hq i).mono_measure hle, hF.mono_measure hle,
          current_equation_restrict hU hs.1 hCU heq⟩
    refine ⟨hqc, R, hsum, ?_⟩
    intro β hβ
    obtain ⟨hMem, hSupp, hPair⟩ := hR β hβ
    exact ⟨fun i => (hMem i).mono_measure (Measure.restrict_mono_set volume (subset_univ C)),
      Filter.Eventually.of_forall hSupp, hPair⟩)
  refine ⟨hm, fun t => ?_⟩
  rw [hp hU.measurableSet Subset.rfl Subset.rfl
    (fun _ _ _ hc => subset_closure.trans hc) t.toH1Function]
  exact heq t

end IsotropicDrift.Foundations.DirichletCore
