/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.NeumannResponse
public import IsotropicDrift.Foundations.SweepCore.BorelLp
import IsotropicDrift.Foundations.DriftLimit.CubeNorm
import PDEFoundation.PDE.DGNM.ScalingMeasure

/-!
# Borel dependence of the Neumann contribution

For the solve in Section 8, changing the center and
radius is handled by conjugation by the physical affine map. The
fixed unit-ball Neumann map is continuous linear.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace IsotropicDrift.Foundations.SweepCore

open PDE

variable {A : Type*} [MeasurableSpace A] {d : ℕ}

/-- The membership relation for a measurable family of round balls. -/
theorem measurableSet_roundBall_family {c : A → Vec d} {R : A → ℝ}
    (hc : Measurable c) (hR : Measurable R) :
    MeasurableSet {q : A × Vec d | q.2 ∈ euclideanBall (c q.1) (R q.1)} := by
  have hm : Measurable (fun q : A × Vec d => q.2 - c q.1) :=
    measurable_snd.sub (hc.comp measurable_fst)
  have hn : Measurable (fun x : Vec d => vecNormSq x) := by
    have hh : (fun x : Vec d => vecNormSq x) = fun x => vecEuclideanNorm x ^ 2 :=
      funext fun x => (vecEuclideanNorm_sq x).symm
    rw [hh]
    exact continuous_vecEuclideanNorm.measurable.pow_const 2
  exact measurableSet_lt (hn.comp hm) ((hR.comp measurable_fst).pow_const 2)

private theorem measurable_scaled_source {c : A → Vec d} {R : A → ℝ}
    {s : A × Vec d → ℝ} (hc : Measurable c) (hR : Measurable R) (hs : Measurable s) :
    Measurable (fun q : A × Vec d => R q.1 * s (q.1, R q.1 • q.2 + c q.1)) := by
  have hm : Measurable (fun q : A × Vec d => R q.1 • q.2 + c q.1) :=
    ((hR.comp measurable_fst).smul measurable_snd).add (hc.comp measurable_fst)
  exact (hR.comp measurable_fst).mul (hs.comp (measurable_fst.prodMk hm))

private theorem exists_joint_response_positive {c : A → Vec d} {R : A → ℝ}
    {s : A × Vec d → ℝ} (hc : Measurable c) (hR : Measurable R) (hs : Measurable s)
    (hpos : ∀ a, 0 < R a)
    (hMem : ∀ a, MemL2On (euclideanBall (0 : Vec d) 1) (fun x => R a * s (a, R a • x + c a))) :
    ∃ G : A × Vec d → Vec d, Measurable G ∧
      ∀ a, (fun x => G (a, x)) =ᵐ[volume] sweepNeumannResponse (c a) (R a) (fun x => s (a, x)) := by
  let B := euclideanBall (0 : Vec d) 1
  let f (a : A) (x : Vec d) := R a * s (a, R a • x + c a)
  have hm : Measurable (Function.uncurry f) := measurable_scaled_source hc hR hs
  let P (a : A) := sweepUnitResponse d ((hMem a).toLp (f a))
  have hP : @Measurable A (HilbertVectorLp B 2) _ (borel _) P := by
    let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let : MeasurableSpace (ScalarLp B 2) := borel _
    let : MeasurableSpace (HilbertVectorLp B 2) := borel _
    let : BorelSpace (ScalarLp B 2) := ⟨rfl⟩
    let : BorelSpace (HilbertVectorLp B 2) := ⟨rfl⟩
    exact (sweepUnitResponse d).continuous.measurable.comp (measurable_sweepScalarLp hm hMem)
  obtain ⟨G, hG, hEq⟩ := exists_joint_sweepVectorLp_rep (isOpen_euclideanBall (0 : Vec d) 1)
    (volume_euclideanBall_ne_top (0 : Vec d) zero_le_one).lt_top P hP
  let good := {q : A × Vec d | q.2 ∈ euclideanBall (c q.1) (R q.1)}
  let Q : A × Vec d → Vec d :=
    good.indicator (fun q => G (q.1, (R q.1)⁻¹ • (q.2 - c q.1)))
  have hx : Measurable (fun q : A × Vec d => (R q.1)⁻¹ • (q.2 - c q.1)) :=
    ((hR.comp measurable_fst).inv).smul (measurable_snd.sub (hc.comp measurable_fst))
  refine ⟨Q, (hG.comp (measurable_fst.prodMk hx)).indicator (measurableSet_roundBall_family hc hR),
      ?_⟩
  intro a
  let U := euclideanBall (c a) (R a)
  have hposA := hpos a
  have hInv (x : Vec d) : (R a)⁻¹ • (R a • x + c a - c a) = x := by
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hposA.ne', one_smul]
  have h := (DGNM.ae_comp_affineScale_iff (V := B) (c a) hposA
    (P := fun x => G (a, (R a)⁻¹ • (x - c a)) = (P a ((R a)⁻¹ • (x - c a))).toVec)).mp
    (by
      filter_upwards [hEq a] with y hy
      rw [hInv]
      exact hy)
  rw [← euclideanBall_eq_translateSet_smul_unit_of_pos (c a) hposA] at h
  have hU : MeasurableSet U := measurableSet_euclideanBall _ _
  classical
  unfold sweepNeumannResponse
  rw [ite_eq_left hposA, dite_eq_left (hMem a)]
  change (fun x => Q (a, x)) =ᵐ[volume] U.indicator (fun x => (P a ((R a)⁻¹ • (x - c a))).toVec)
  filter_upwards [(ae_restrict_iff' hU).mp h] with x hx'
  by_cases hxU : x ∈ U
  · have hq : (a, x) ∈ good := hxU
    unfold Q
    rw [indicator_of_mem hq, indicator_of_mem hxU]
    exact hx' hxU
  · have hq : (a, x) ∉ good := hxU
    unfold Q
    rw [indicator_of_notMem hq, indicator_of_notMem hxU]

/-- Jointly measurable inputs to the scaled Neumann response give a
jointly measurable representative. The same zero convention as
`sweepNeumannResponse` applies outside its scalar (L^2) domain. -/
theorem exists_joint_sweepNeumannResponse {c : A → Vec d} {R : A → ℝ}
    {s : A × Vec d → ℝ} (hc : Measurable c) (hR : Measurable R) (hs : Measurable s) :
    ∃ G : A × Vec d → Vec d, Measurable G ∧
      ∀ a, (fun x => G (a, x)) =ᵐ[volume] sweepNeumannResponse (c a) (R a) (fun x => s (a, x)) := by
  let B := euclideanBall (0 : Vec d) 1
  let f (a : A) (x : Vec d) := R a * s (a, R a • x + c a)
  have hm : Measurable (Function.uncurry f) := measurable_scaled_source hc hR hs
  let S := {a | 0 < R a ∧ MemL2On B (f a)}
  have hS : MeasurableSet S := by
    have heq : S = {a | 0 < R a} ∩ {a | eLpNorm (f a) 2 (volumeOn B) < ∞} := by
      ext a
      change (0 < R a ∧ MemL2On B (f a)) ↔ (0 < R a ∧ eLpNorm (f a) 2 (volumeOn B) < ∞)
      exact and_congr_right (fun _ => memLp_iff)
    rw [heq]
    exact (measurableSet_lt measurable_const hR).inter
      (measurableSet_lt (IsotropicDrift.DriftLimit.measurable_eLpNorm_sections hm _
        (by norm_num) (by norm_num)) measurable_const)
  let c' : S → Vec d := c ∘ Subtype.val
  let R' : S → ℝ := R ∘ Subtype.val
  let s' : S × Vec d → ℝ := fun q => s (q.1.1, q.2)
  have hsm : Measurable s' := hs.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
      measurable_snd)
  obtain ⟨G, hG, hEq⟩ := exists_joint_response_positive
    (c := c') (R := R') (hc.comp measurable_subtype_coe) (hR.comp measurable_subtype_coe)
    hsm (fun a => a.2.1) (fun a => a.2.2)
  let D : Set (A × Vec d) := Prod.fst ⁻¹' S
  classical
  let Q (q : A × Vec d) : Vec d := if h : q.1 ∈ S then G (⟨q.1, h⟩, q.2) else 0
  have hQ : Measurable Q := by
    have hm' : Measurable (fun q : D => (⟨q.1.1, q.2⟩, q.1.2) : D → S × Vec d) :=
      (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe))
    have ht := (hG.comp hm').dite (g := fun _ : (Dᶜ : Set (A × Vec d)) =>
        (0 : Vec d)) measurable_const
      (hS.preimage measurable_fst)
    convert ht using 1
    funext q
    by_cases h : q.1 ∈ S
    · have hD : q ∈ D := h
      unfold Q
      rw [dite_eq_left h, dite_eq_left hD]
      rfl
    · have hD : q ∉ D := h
      unfold Q
      rw [dite_eq_right h, dite_eq_right hD]
  refine ⟨Q, hQ, fun a => ?_⟩
  by_cases ha : a ∈ S
  · unfold Q
    simp only [dite_eq_left ha]
    exact hEq ⟨a, ha⟩
  · unfold Q sweepNeumannResponse
    simp only [dite_eq_right ha]
    by_cases hr : 0 < R a
    · have hno : ¬ MemL2On B (f a) := fun h => ha ⟨hr, h⟩
      rw [ite_eq_left hr, dite_eq_right hno]
      exact Filter.EventuallyEq.rfl
    · rw [ite_eq_right hr]
      exact Filter.EventuallyEq.rfl

end IsotropicDrift.Foundations.SweepCore
