/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.DualSupport
import IsotropicDrift.Proofs.Fill.ConjugateNorm
import PDEFoundation.PDE.DGNM.Bridge

/-!
# Transposing support and identity relations

A local multiplication relation transposes to the corresponding
relation on supported inputs. These formulations apply to both the
square-integrable and conjugate pairings.
-/

public section

open Set Filter MeasureTheory PDE PDE.DGNM
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U E : Set (Vec d)}

private theorem fill_dot_sub_right (a b c : Vec d) :
    vecDot a (b - c) = vecDot a b - vecDot a c := by
  simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- If the transpose is multiplication by a fixed scalar on a set,
the forward operator acts by that scalar on inputs supported there. -/
theorem fill_ae_eq_smul_of_transpose_on {p q : ℝ} (hpq : q.HolderConjugate p)
    {L R : (Vec d → Vec d) → Vec d → Vec d} {Y : Vec d → Vec d} (c : ℝ)
    (hY : VecMemLp (ENNReal.ofReal q) U Y) (hL : VecMemLp (ENNReal.ofReal q) U (L Y))
    (hPair : ∀ Z, VecMemLp (ENNReal.ofReal p) U Z →
      (∫ x in U, vecDot (L Y x) (Z x)) = ∫ x in U, vecDot (Y x) (R Z x))
    (hMem : ∀ Z, VecMemLp (ENNReal.ofReal p) U Z → VecMemLp (ENNReal.ofReal p) U (R Z))
    (hR : ∀ Z, VecMemLp (ENNReal.ofReal p) U Z →
      ∀ᵐ x ∂volumeOn U, x ∈ E → R Z x = c • Z x)
    (hSupp : ∀ᵐ x ∂volumeOn U, x ∉ E → Y x = 0) : L Y =ᵐ[volumeOn U] c • Y := by
  let V := L Y - c • Y
  have hv : VecMemLp (ENNReal.ofReal q) U V := fun i => (hL i).sub ((hY i).const_mul c)
  have he : V =ᵐ[volumeOn U] 0 := by
    apply fill_ae_zero_of_pairing hpq hv
    intro Z hZ
    have hZ' := hMem Z hZ
    have heq : (fun x => vecDot (V x) (Z x)) =ᵐ[volumeOn U]
        fun x => vecDot (L Y x) (Z x) - vecDot (Y x) (R Z x) := by
      filter_upwards [hR Z hZ, hSupp] with x hx hy
      change vecDot (L Y x - c • Y x) (Z x) = _
      rw [vecDot_comm (L Y x - c • Y x), fill_dot_sub_right, vecDot_comm (Z x) (L Y x)]
      by_cases hm : x ∈ E
      · rw [hx hm, vecDot_smul_right, vecDot_smul_right, vecDot_comm (Z x) (Y x)]
      · rw [hy hm, smul_zero, vecDot_zero_right, vecDot_zero_left]
    rw [integral_congr_ae heq, integral_sub (fill_vecDot_holder hpq hL hZ).1
      (fill_vecDot_holder hpq hY hZ').1, hPair Z hZ, sub_self]
  filter_upwards [he] with x hx
  exact sub_eq_zero.mp hx

/-- Two fields in (L²) with the same pairings against every (L²) test
are equal almost everywhere. -/
theorem fill_l2_ae_eq_of_pairings {X Y : Vec d → Vec d}
    (hX : VecMemLp 2 U X) (hY : VecMemLp 2 U Y)
    (hPair : ∀ Z, VecMemLp 2 U Z →
      (∫ x in U, vecDot (X x) (Z x)) = ∫ x in U, vecDot (Y x) (Z x)) :
    X =ᵐ[volumeOn U] Y := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have ht : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have hm : VecMemLp (ENNReal.ofReal 2) U (X - Y) := by
    rw [ht]
    exact fun i => (hX i).sub (hY i)
  have he : X - Y =ᵐ[volumeOn U] 0 := by
    apply fill_ae_zero_of_pairing hpq hm
    intro Z hz
    rw [ht] at hz
    have h : (fun x => vecDot ((X - Y) x) (Z x)) =
        fun x => vecDot (X x) (Z x) - vecDot (Y x) (Z x) := by
      funext x
      rw [Pi.sub_apply, vecDot_comm (X x - Y x), fill_dot_sub_right,
        vecDot_comm (Z x) (X x), vecDot_comm (Z x) (Y x)]
    rw [h, integral_sub (integrableOn_vecDot_of_memVectorL2On hX hz)
      (integrableOn_vecDot_of_memVectorL2On hY hz), hPair Z hz, sub_self]
  filter_upwards [he] with x hx
  exact sub_eq_zero.mp hx

end IsotropicDrift.Construction

end
