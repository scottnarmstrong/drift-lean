/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Foundations.Gluing.BoxFold
public import IsotropicDrift.Foundations.PoincareForms.Reflection
import Mathlib.Algebra.Order.Floor.Ring

/-!
# The even reflection of the constitutive datum

On the tripled cube the construction's periodic fold is the adjacent-tile
reflection used by the Sobolev extension (Section 11).
-/

public section

open Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

private theorem foldInterval_eq_foldR {a b t : ℝ} (hab : a < b)
    (ha : 2 * a - b < t) (hb : t < 2 * b - a) :
    foldInterval a b t = Homogenization.foldR a b t := by
  have hd : 0 < 2 * (b - a) := by linarith only [hab]
  by_cases ht : t < a
  · have hf : ⌊(t - a) / (2 * (b - a))⌋ = -1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      refine ⟨(le_div_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_⟩ <;>
        linarith only [ha, hb, hab, ht]
    rw [foldInterval, hf, Homogenization.foldR, ite_eq_left ht]
    push_cast
    rw [min_eq_right (by linarith only [ha])]
    ring
  · have hf : ⌊(t - a) / (2 * (b - a))⌋ = 0 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      refine ⟨(le_div_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_⟩ <;>
        linarith only [ha, hb, hab, not_lt.mp ht]
    rw [foldInterval, hf, Homogenization.foldR, ite_eq_right ht]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    by_cases hbt : b < t
    · rw [min_eq_right (by linarith only [hbt]), ite_eq_left hbt]
      ring
    · rw [min_eq_left (by linarith only [not_lt.mp hbt]), ite_eq_right hbt]
      ring

variable {d : ℕ} {c : Vec d} {L : ℝ}

/-- The exact fold appearing in `freeFill` agrees with the adjacent-tile
reflection on the tripled cube. -/
theorem foldCube_eq_cubeFold (hL : 0 < L) {x : Vec d} (hx : x ∈ cube c (3 * L)) :
    foldCube c L x = PoincareForms.cubeFold c L x := by
  funext i
  obtain ⟨h₁, h₂⟩ := mem_univ_pi.mp hx i
  change foldInterval (c i - L / 2) (c i + L / 2) (x i) =
    Homogenization.foldR (c i - L / 2) (c i + L / 2) (x i)
  exact foldInterval_eq_foldR (by linarith only [hL]) (by linarith only [h₁])
    (by linarith only [h₂])

/-- The exact reflected datum in `freeFill` is an `H¹` representative on
the tripled cube (Section 11). -/
theorem exists_h1_foldCube (hd : 0 < d) (hL : 0 < L) (g : H1Function (cube c L)) :
    ∃ w : H1Function (cube c (3 * L)), w.toFun =ᵐ[MeasureTheory.volume.restrict (cube c (3 * L))]
      (fun x => g.toFun (foldCube c L x)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  let lo (i : Fin (n + 1)) := c i - L / 2
  let hi (i : Fin (n + 1)) := c i + L / 2
  have hlt (i : Fin (n + 1)) : lo i < hi i := by
    dsimp only [lo, hi]
    linarith only [hL]
  let hg : H1Function (Homogenization.Box lo hi) := g
  obtain ⟨w, hw, -⟩ := Gluing.exists_h1_even_fold lo hi hlt hg
  have ht : Homogenization.Box3 lo hi = cube c (3 * L) := by
    ext x
    simp only [Homogenization.Box3, cube, mem_univ_pi, lo, hi]
    have hleft (i : Fin (n + 1)) : 2 * (c i - L / 2) - (c i + L / 2) = c i - 3 * L / 2 := by ring
    have hright (i : Fin (n + 1)) : 2 * (c i + L / 2) - (c i - L / 2) = c i + 3 * L / 2 := by ring
    simp only [hleft, hright]
  refine ⟨ht ▸ w, ?_⟩
  have hEq : (ht ▸ w : H1Function (cube c (3 * L))).toFun = w.toFun := by
    clear hw
    revert ht
    generalize cube c (3 * L) = s
    intro he
    subst s
    rfl
  rw [hEq, hw]
  filter_upwards [MeasureTheory.ae_restrict_mem (PoincareForms.isOpen_cube c _).measurableSet]
    with x hx
  simp only [foldCube_eq_cubeFold hL hx]
  rfl

end IsotropicDrift.Foundations.ConstitutiveCore
