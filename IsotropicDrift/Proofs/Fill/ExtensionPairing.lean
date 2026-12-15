/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.LpRepresentative
public import IsotropicDrift.Proofs.Fill.HilbertAdjoint
import Mathlib.MeasureTheory.Function.Holder
import PDEFoundation.Sobolev.H1.GraphPairing

/-!
# Pairing of the lower-exponent extension

The explicit adjoint is identified on the Hilbert space by uniqueness.
Continuity of the Hölder pairing then extends the identity to the
entire lower-exponent domain.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)}

/-- The representative pairing uniquely determines the Hilbert adjoint. -/
theorem fillHilbertAdjoint_rep
    {L R : (Vec d → Vec d) → Vec d → Vec d} {T : HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2}
    (hT : ∀ Y : Vec d → Vec d, ∀ hY : GradMemLpOn U 2 Y,
      ⇑(T hY.toHilbertVectorLp) =ᵐ[volumeOn U] toHilbertVecField (L Y))
    (hPair : ∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z →
      (∫ x in U, vecDot (L Y x) (Z x)) = ∫ x in U, vecDot (Y x) (R Z x))
    (hR : ∀ Z, VecMemLp 2 U Z → VecMemLp 2 U (R Z))
    (Z : Vec d → Vec d) (hZ : GradMemLpOn U 2 Z) :
    ⇑(T.adjoint hZ.toHilbertVectorLp) =ᵐ[volumeOn U] toHilbertVecField (R Z) := by
  let A := T.adjoint hZ.toHilbertVectorLp
  let B := (show GradMemLpOn U 2 (R Z) from hR Z hZ).toHilbertVectorLp
  have he (v : HilbertVectorLp U 2) : inner ℝ v A = inner ℝ v B := by
    let V := fillNative v
    let hv := fillNative_memLp v
    have h1 := setIntegral_vecDot_eq_inner_of_ae_eq _ hZ.toHilbertVectorLp _ _
      (hT V hv) hZ.coeFn_toHilbertVectorLp
    have h2 := setIntegral_vecDot_eq_inner_of_ae_eq hv.toHilbertVectorLp B V (R Z)
      hv.coeFn_toHilbertVectorLp (GradMemLpOn.coeFn_toHilbertVectorLp (hR Z hZ))
    have h := h1.symm.trans ((hPair V Z hv hZ).trans h2)
    change inner ℝ (T hv.toHilbertVectorLp) hZ.toHilbertVectorLp =
      inner ℝ hv.toHilbertVectorLp B at h
    rw [show hv.toHilbertVectorLp = v from fillNative_toHilbertVectorLp v] at h
    exact (T.adjoint_inner_right _ _).trans h
  have hh : inner ℝ (A - B) (A - B) = 0 := by
    rw [inner_sub_right, he (A - B), sub_self]
  have hEq : A = B := sub_eq_zero.mp (inner_self_eq_zero.mp hh)
  change ⇑A =ᵐ[volumeOn U] toHilbertVecField (R Z)
  rw [hEq]
  exact GradMemLpOn.coeFn_toHilbertVectorLp (hR Z hZ)

/-- The Hilbert pairing of two classes can be read using any native
representatives for them. -/
theorem fillLp_pairing_repr {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (z : HilbertVectorLp U p) (y : HilbertVectorLp U q) {Y Z : Vec d → Vec d}
    (hy : ⇑y =ᵐ[volumeOn U] toHilbertVecField Y)
    (hz : ⇑z =ᵐ[volumeOn U] toHilbertVecField Z) :
    (innerSL ℝ).lpPairing (volumeOn U) p q z y = ∫ x in U, vecDot (Y x) (Z x) := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hy, hz] with x hx hy
  rw [innerSL_apply_apply, hx, hy]
  exact (inner_toHilbertVec_eq_vecDot (Z x) (Y x)).trans (vecDot_comm _ _)

/-- Extend the adjoint integral identity from (L²) by density in the
lower exponent, leaving the high-exponent argument unchanged. -/
theorem fillLp_extension_pair [IsFiniteMeasure (volumeOn U)]
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    (hq : q ≠ ⊤) (hq2 : q ≤ 2) (hp2 : 2 ≤ p)
    {L R : (Vec d → Vec d) → Vec d → Vec d}
    {T : HilbertVectorLp U 2 →L[ℝ] HilbertVectorLp U 2}
    (B : HilbertVectorLp U q →L[ℝ] HilbertVectorLp U q)
    (hB : ∀ u, B (fillLpInclusion hq2 u) = fillLpInclusion hq2 (T u))
    (hT : ∀ Y : Vec d → Vec d, ∀ hY : GradMemLpOn U 2 Y,
      ⇑(T hY.toHilbertVectorLp) =ᵐ[volumeOn U] toHilbertVecField (L Y))
    (hPair : ∀ Y Z, VecMemLp 2 U Y → VecMemLp 2 U Z →
      (∫ x in U, vecDot (L Y x) (Z x)) = ∫ x in U, vecDot (Y x) (R Z x))
    {Y Z : Vec d → Vec d} (hY : GradMemLpOn U q Y) (hZ : GradMemLpOn U p Z)
    (hRZ : GradMemLpOn U p (R Z)) :
    (∫ x in U, vecDot (fillLpApply B Y x) (Z x)) = ∫ x in U, vecDot (Y x) (R Z x) := by
  let pz := (innerSL ℝ).lpPairing (volumeOn U) p q hZ.toHilbertVectorLp
  let pr := (innerSL ℝ).lpPairing (volumeOn U) p q hRZ.toHilbertVectorLp
  have hEq (u : HilbertVectorLp U q) : pz (B u) = pr u := by
    refine (fillLpInclusion_denseRange (U := U) hq hq2).induction_on
      (p := fun u => pz (B u) = pr u) u (isClosed_eq (pz.continuous.comp B.continuous) pr.continuous) ?_
    intro v
    have h := hT (fillNative v) (fillNative_memLp v)
    rw [fillNative_toHilbertVectorLp] at h
    rw [hB]
    have hfun (w : HilbertVectorLp U 2) :
        ⇑(fillLpInclusion hq2 w) =ᵐ[volumeOn U] toHilbertVecField (fillNative w) :=
      (fillLpInclusion_coeFn hq2 w).trans (Eventually.of_forall fun x => (Vec.toHilbertVec_toVec (w x)).symm)
    change pz (fillLpInclusion hq2 (T v)) = pr (fillLpInclusion hq2 v)
    rw [show pz (fillLpInclusion hq2 (T v)) = _ from
      fillLp_pairing_repr _ _ ((fillLpInclusion_coeFn hq2 _).trans h) hZ.coeFn_toHilbertVectorLp,
      show pr (fillLpInclusion hq2 v) = _ from
        fillLp_pairing_repr _ _ (hfun v) hRZ.coeFn_toHilbertVectorLp]
    exact hPair (fillNative v) Z (fillNative_memLp v) (fun i => (hZ i).mono_exponent hp2)
  rw [fillLpApply, dite_eq_left hY]
  have hz : ⇑(B hY.toHilbertVectorLp) =ᵐ[volumeOn U]
      toHilbertVecField (fillNative (B hY.toHilbertVectorLp)) :=
    Eventually.of_forall fun x => (Vec.toHilbertVec_toVec _).symm
  have e₁ := fillLp_pairing_repr hZ.toHilbertVectorLp (B hY.toHilbertVectorLp) hz hZ.coeFn_toHilbertVectorLp
  have e₂ := fillLp_pairing_repr hRZ.toHilbertVectorLp hY.toHilbertVectorLp
    hY.coeFn_toHilbertVectorLp hRZ.coeFn_toHilbertVectorLp
  exact e₁.symm.trans ((hEq _).trans e₂)

end IsotropicDrift.Construction

end
