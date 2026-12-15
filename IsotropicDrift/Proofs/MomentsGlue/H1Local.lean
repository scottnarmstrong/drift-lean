/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import PDEFoundation.Sobolev.H1.Basic
import Mathlib.Tactic.Linarith

/-!
# `H¹` functions on a bounded open set from `W^{1,2d}_loc(ℝ^d)` (Section 14)

A function `u ∈ W^{1,2d}_loc(ℝ^d)` with weak gradient `Du` restricts to an `H¹(V)` function
(with the same representative and gradient) on every open `V` with compact closure, since `V` has
finite measure and `2d ≥ 2`. This is the object `v ∈ C(V̄) ∩ H¹(V)` to which the truncation lemma
is applied in Step 4.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `u ∈ W^{1,2d}_loc` is in `L^{2d}(V)` for `V` open with compact closure. -/
theorem momGlue_memLp_of_w1pLoc {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsW1pLocWithGrad (2 * d : ℕ) u Du) {V : Set (Vec d)} (hV : IsOpen V)
    (hK : IsCompact (closure V)) : MemLp u (2 * d : ℕ) (volume.restrict V) := by
  obtain ⟨w, hw⟩ := h.1 V hV hK (subset_univ _)
  exact w.memLp.ae_eq hw

/-- A gradient component of `u ∈ W^{1,2d}_loc` is in `L^{2d}(V)`. -/
theorem momGlue_memLp_grad_of_w1pLoc {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsW1pLocWithGrad (2 * d : ℕ) u Du) {V : Set (Vec d)} (hK : IsCompact (closure V))
    (i : Fin d) : MemLp (fun x => Du x i) (2 * d : ℕ) (volume.restrict V) :=
  (h.2.2 _ hK i).mono_measure (Measure.restrict_mono_set volume subset_closure)

/-- A bounded open set has finite volume. -/
theorem momGlue_isFiniteMeasure_restrict {V : Set (Vec d)} (hK : IsCompact (closure V)) :
    IsFiniteMeasure (volume.restrict V) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (hK.measure_lt_top.trans_le' (measure_mono subset_closure))⟩

/-- `W^{1,2d}_loc(ℝ^d)` restricts to `H¹(V)` for `V` open with compact closure, `d ≥ 1`. -/
@[expose] noncomputable def momGlue_h1Function (hd : 0 < d) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsW1pLocWithGrad (2 * d : ℕ) u Du) {V : Set (Vec d)} (hV : IsOpen V)
    (hK : IsCompact (closure V)) : H1Function V where
  toFun := u
  grad := Du
  memL2 := by
    have := momGlue_isFiniteMeasure_restrict (V := V) hK
    refine (momGlue_memLp_of_w1pLoc h hV hK).mono_exponent ?_
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  gradMemL2 := fun i => by
    have := momGlue_isFiniteMeasure_restrict (V := V) hK
    refine (momGlue_memLp_grad_of_w1pLoc h hK i).mono_exponent ?_
    exact_mod_cast (show 2 ≤ 2 * d by omega)
  hasWeakGradient := h.2.1.restrict hV (subset_univ _)

@[simp]
theorem momGlue_h1Function_toFun (hd : 0 < d) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsW1pLocWithGrad (2 * d : ℕ) u Du) {V : Set (Vec d)} (hV : IsOpen V)
    (hK : IsCompact (closure V)) : (momGlue_h1Function hd h hV hK).toFun = u := rfl

@[simp]
theorem momGlue_h1Function_grad (hd : 0 < d) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (h : IsW1pLocWithGrad (2 * d : ℕ) u Du) {V : Set (Vec d)} (hV : IsOpen V)
    (hK : IsCompact (closure V)) : (momGlue_h1Function hd h hV hK).grad = Du := rfl

end IsotropicDrift.Construction

end
