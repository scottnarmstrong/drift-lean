/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.ExtensionPairing
import IsotropicDrift.Proofs.Fill.ConjugateNorm
import PDEFoundation.Analysis.HilbertLpPairingNorm
import PDEFoundation.PDE.DGNM.Bridge

/-!
# Support from the conjugate pairing

Testing against fields localized to a measurable set identifies
where the operator vanishes or leaves the input unchanged.
-/

public section

open Set Filter MeasureTheory PDE PDE.DGNM
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U E : Set (Vec d)}

/-- Localizing a native vector field preserves its integrability. -/
theorem fillVecMemLp_indicator {p : ℝ≥0∞} (hE : MeasurableSet E)
    {Y : Vec d → Vec d} (hY : VecMemLp p U Y) : VecMemLp p U (E.indicator Y) := by
  intro i
  convert (hY i).indicator hE using 1
  funext x
  by_cases hx : x ∈ E <;> simp [hx]

/-- A native field with zero pairing against every conjugate test vanishes
almost everywhere on the domain. -/
theorem fill_ae_zero_of_pairing {p q : ℝ} (hpq : q.HolderConjugate p)
    {Y : Vec d → Vec d} (hY : GradMemLpOn U (ENNReal.ofReal q) Y)
    (hZero : ∀ Z : Vec d → Vec d, GradMemLpOn U (ENNReal.ofReal p) Z →
      (∫ x in U, vecDot (Y x) (Z x)) = 0) : Y =ᵐ[volumeOn U] 0 := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hpq.lt.le⟩
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) := hpq.ennrealOfReal
  let y := hY.toHilbertVectorLp
  let J := (innerSL ℝ).lpPairing (volumeOn U) (ENNReal.ofReal q) (ENNReal.ofReal p) y
  have hJ : J = 0 := by
    ext z
    let Z := fillNative z
    have hz : ⇑z =ᵐ[volumeOn U] toHilbertVecField Z :=
      Eventually.of_forall fun x => (Vec.toHilbertVec_toVec (z x)).symm
    rw [zero_apply]
    have h := fillLp_pairing_repr y z hz hY.coeFn_toHilbertVectorLp
    refine h.trans ((integral_congr_ae (Eventually.of_forall fun x => vecDot_comm (Z x) (Y x))).trans ?_)
    exact hZero Z (fillNative_memLp z)
  have hN : ‖J‖ = ‖y‖ := by
    have he : q / (q - 1) = p := hpq.conjExponent_eq
    subst p
    exact norm_hilbertLpPairing_eq hpq.lt y
  rw [hJ, norm_zero] at hN
  have he : y = 0 := norm_eq_zero.mp hN.symm
  have hrep := fillNative_ae_eq hY
  change fillNative y =ᵐ[volumeOn U] Y at hrep
  rw [he] at hrep
  exact hrep.symm.trans ((Lp.coeFn_zero (E := HilbertVec d) (p := ENNReal.ofReal q)
    (μ := volumeOn U)).mono fun x hx => by
      change ((0 : HilbertVectorLp U (ENNReal.ofReal q)) x).toVec = (0 : Vec d → Vec d) x
      rw [hx, Pi.zero_apply]
      rfl)

/-- Fields supported on a measurable set pair to zero with every field
vanishing there. -/
theorem fill_pair_zero_of_supported {Y Z : Vec d → Vec d}
    (hY : ∀ᵐ x ∂volumeOn U, x ∉ E → Y x = 0)
    (hZ : ∀ᵐ x ∂volumeOn U, x ∈ E → Z x = 0) :
    (∫ x in U, vecDot (Y x) (Z x)) = 0 := by
  rw [← integral_zero (α := Vec d) (G := ℝ) (μ := volumeOn U)]
  apply integral_congr_ae
  filter_upwards [hY, hZ] with x hy hz
  by_cases hx : x ∈ E
  · rw [hz hx, vecDot_zero_right]
  · rw [hy hx, vecDot_zero_left]

/-- A transpose that acts as a scalar multiplier on tests supported in
a set forces the lower-exponent operator to agree with the same scalar
multiplier almost everywhere on that set. -/
theorem fill_ae_eq_smul_on_of_transpose {p q : ℝ} (hpq : q.HolderConjugate p)
    (hE : MeasurableSet E)
    {L R : (Vec d → Vec d) → Vec d → Vec d} {Y : Vec d → Vec d} (c : ℝ)
    (hY : VecMemLp (ENNReal.ofReal q) U Y) (hL : VecMemLp (ENNReal.ofReal q) U (L Y))
    (hPair : ∀ Z, VecMemLp (ENNReal.ofReal p) U Z →
      (∫ x in U, vecDot (L Y x) (Z x)) = ∫ x in U, vecDot (Y x) (R Z x))
    (hR : ∀ Z, VecMemLp (ENNReal.ofReal p) U Z →
      (∀ᵐ x ∂volumeOn U, x ∉ E → Z x = 0) → R Z =ᵐ[volumeOn U] c • Z) :
    ∀ᵐ x ∂volumeOn U, x ∈ E → L Y x = c • Y x := by
  let W := E.indicator (L Y - c • Y)
  have hW : VecMemLp (ENNReal.ofReal q) U W :=
    fillVecMemLp_indicator hE (fun i => (hL i).sub ((hY i).const_mul c))
  have hz : W =ᵐ[volumeOn U] 0 := by
    apply fill_ae_zero_of_pairing hpq hW
    intro Z hZ
    let V := E.indicator Z
    have hV : VecMemLp (ENNReal.ofReal p) U V := fillVecMemLp_indicator hE hZ
    have hRet := hR V hV (Eventually.of_forall fun x hx => indicator_of_notMem hx Z)
    have h₁ := hPair V hV
    have hEq : (fun x => vecDot (W x) (Z x)) =ᵐ[volumeOn U]
        fun x => vecDot (L Y x) (V x) - vecDot (Y x) (R V x) := by
      filter_upwards [hRet] with x hx
      change R V x = c • V x at hx
      rw [hx]
      by_cases hm : x ∈ E
      · change vecDot (E.indicator (L Y - c • Y) x) (Z x) =
          vecDot (L Y x) (E.indicator Z x) - vecDot (Y x) (c • E.indicator Z x)
        rw [indicator_of_mem hm, indicator_of_mem hm, Pi.sub_apply, Pi.smul_apply]
        rw [sub_eq_add_neg, vecDot_add_left, vecDot_neg_left, vecDot_smul_left, vecDot_smul_right]
        exact sub_eq_add_neg _ _ |>.symm
      · change vecDot (E.indicator (L Y - c • Y) x) (Z x) =
          vecDot (L Y x) (E.indicator Z x) - vecDot (Y x) (c • E.indicator Z x)
        rw [indicator_of_notMem hm, indicator_of_notMem hm, smul_zero, vecDot_zero_left,
          vecDot_zero_right, vecDot_zero_right, sub_zero]
    have hRmem : VecMemLp (ENNReal.ofReal p) U (R V) := fun i =>
      MemLp.ae_eq (hRet.symm.mono fun x hx => congrArg (fun y : Vec d => y i) hx) ((hV i).const_mul c)
    rw [integral_congr_ae hEq, integral_sub (fill_vecDot_holder hpq hL hV).1
      (fill_vecDot_holder hpq hY hRmem).1, h₁, sub_self]
  filter_upwards [hz] with x hx hm
  change E.indicator (L Y - c • Y) x = (0 : Vec d → Vec d) x at hx
  rw [indicator_of_mem hm] at hx
  exact sub_eq_zero.mp hx

end IsotropicDrift.Construction

end
