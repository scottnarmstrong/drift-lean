/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.FieldAction
public import IsotropicDrift.Proofs.Fill.TransposeSupport
import IsotropicDrift.Proofs.Fill.ConjugateNorm

/-!
# Transport of field pairings

Action on a field is onto each integrability class on the moved
domain. Pairings with moved tests therefore determine the moved
output at either conjugate exponent.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ} {O : Mat d}
variable (hO : Homogenization.IsSignedPermutationMatrix O) (z : Fin d → ℤ)

theorem exists_fillAction_field_symm {U : Set (Vec d)} {p : ℝ≥0∞}
    {Z : Vec d → Vec d} (hZ : VecMemLp p (fillAction hO z '' U) Z) :
    ∃ Y : Vec d → Vec d, VecMemLp p U Y ∧ actVec O z Y = Z := by
  let e := fillAction hO z
  let Y : Vec d → Vec d := fun x => matVecMul O.transpose (Z (e x))
  refine ⟨Y, ?_, ?_⟩
  · intro i
    change MemLp (fun x => ∑ j : Fin d, O.transpose i j * Z (e x) j) p (volumeOn U)
    exact memLp_finsetSum _ fun j _ => ((hZ j).comp_measurePreserving
      (fillAction_measurePreservingOn hO z U)).const_mul _
  · funext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [fillAction_actVec]
    change O *ᵥ (Oᵀ *ᵥ Z (e x)) = _
    rw [Matrix.mulVec_mulVec, show O * Oᵀ = 1 from hO.mul_transpose_self, Matrix.one_mulVec]

theorem fillAction_pair (U : Set (Vec d)) (Y Z : Vec d → Vec d) :
    (∫ x in fillAction hO z '' U, vecDot (actVec O z Y x) (actVec O z Z x)) =
      ∫ x in U, vecDot (Y x) (Z x) := by
  rw [(fillAction_measurePreserving hO z).setIntegral_image_emb
    (fillAction hO z).toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change vecDot (actVec O z Y (fillAction hO z x)) (actVec O z Z (fillAction hO z x)) = _
    rw [fillAction_actVec, fillAction_actVec, fillAction_dot hO]

theorem fillAction_field_ae_congr {U : Set (Vec d)} {Y Z : Vec d → Vec d}
    (h : Y =ᵐ[volumeOn U] Z) :
    actVec O z Y =ᵐ[volumeOn (fillAction hO z '' U)] actVec O z Z := by
  apply (fillAction_ae_iff hO z U _).mpr
  filter_upwards [h] with x hx
  rw [fillAction_actVec, fillAction_actVec, hx]

theorem fill_ae_eq_of_pairings {U : Set (Vec d)} {p q : ℝ} (hpq : q.HolderConjugate p)
    {Y Z : Vec d → Vec d}
    (hY : VecMemLp (ENNReal.ofReal q) U Y) (hZ : VecMemLp (ENNReal.ofReal q) U Z)
    (h : ∀ W, VecMemLp (ENNReal.ofReal p) U W →
      (∫ x in U, vecDot (Y x) (W x)) = ∫ x in U, vecDot (Z x) (W x)) :
    Y =ᵐ[volumeOn U] Z := by
  have he : Y - Z =ᵐ[volumeOn U] 0 := by
    apply fill_ae_zero_of_pairing hpq (fun i => (hY i).sub (hZ i))
    intro W hW
    have hh : (fun x => vecDot ((Y - Z) x) (W x)) =
        fun x => vecDot (Y x) (W x) - vecDot (Z x) (W x) := by
      funext x
      simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    change (∫ x in U, vecDot ((Y - Z) x) (W x)) = 0
    rw [hh, integral_sub (fill_vecDot_holder hpq hY hW).1
      (fill_vecDot_holder hpq hZ hW).1, h W hW, sub_self]
  exact he.mono fun _e he' => sub_eq_zero.mp he'

end IsotropicDrift.Construction

end
