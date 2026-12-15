/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.H10Algebra
public import PDEFoundation.Sobolev.Ch4.ChainRule

/-! # Sobolev truncations on open sets

The truncations in the chain rule include upper caps, shifted positive
parts, and the scaled cap used to approximate a level-set indicator.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.SobolevAdapt

open MeasureTheory
open PDE
open PDE.Ch4Infra

variable {d : ℕ} {U : Set (Vec d)}

/-- The positive part `(u-c)₊` for a nonnegative level on any open set. -/
noncomputable def positivePart (hU : IsOpen U) (u : H1Function U) {c : ℝ} (hc : 0 ≤ c) :
    H1Function U :=
  positivePartOpen hU u c (memL2On_positivePart_of_nonneg u hc)

/-- The positive part `(u-c)₊` for an arbitrary level on a finite-measure open set. -/
noncomputable def positivePartOfFinite (hU : IsOpen U) (hfin : volume U ≠ ⊤)
    (u : H1Function U) (c : ℝ) : H1Function U :=
  positivePartOpen hU u c (memL2On_positivePart_of_finite u hfin c)

/-- The cap `min(u,c)`, for a nonnegative level on any open set. -/
noncomputable def minConst (hU : IsOpen U) (u : H1Function U) {c : ℝ} (hc : 0 ≤ c) :
    H1Function U :=
  u - positivePart hU u hc

/-- The value of the upper cap. -/
@[simp] theorem minConst_toFun (hU : IsOpen U) (u : H1Function U) {c : ℝ} (hc : 0 ≤ c)
    (x : Vec d) : (minConst hU u hc).toFun x = min (u.toFun x) c := by
  change u.toFun x - max (u.toFun x - c) 0 = _
  rcases le_total (u.toFun x) c with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
    ring

/-- A representative for the cap gradient, including at the cap level. -/
theorem minConst_grad (hU : IsOpen U) (u : H1Function U) {c : ℝ} (hc : 0 ≤ c)
    (x : Vec d) :
    (minConst hU u hc).grad x = if u.toFun x ≤ c then u.grad x else 0 := by
  classical
  change u.grad x - ({y | c < u.toFun y}.indicator u.grad x) = _
  by_cases h : u.toFun x ≤ c
  · rw [Set.indicator_of_notMem (show x ∉ {y | c < u.toFun y} from not_lt.mpr h), sub_zero, ite_eq_left h]
  · rw [Set.indicator_of_mem (show x ∈ {y | c < u.toFun y} from lt_of_not_ge h), sub_self, ite_eq_right h]

/-- The scaled cap `min(1,u/ε)` on any open set. -/
noncomputable def minOneDiv (hU : IsOpen U) (u : H1Function U) {ε : ℝ} (hε : 0 < ε) :
    H1Function U :=
  ε⁻¹ • minConst hU u hε.le

/-- The scaled cap has the pointwise value used in the test functions. -/
@[simp] theorem minOneDiv_toFun (hU : IsOpen U) (u : H1Function U) {ε : ℝ}
    (hε : 0 < ε) (x : Vec d) : (minOneDiv hU u hε).toFun x = min 1 (u.toFun x / ε) := by
  change ε⁻¹ * (minConst hU u hε.le).toFun x = _
  rw [minConst_toFun, mul_min_of_nonneg _ _ (inv_nonneg.mpr hε.le),
    inv_mul_cancel₀ hε.ne', min_comm, div_eq_mul_inv, mul_comm (u.toFun x)]

/-- A representative of the scaled cap gradient. -/
theorem minOneDiv_grad (hU : IsOpen U) (u : H1Function U) {ε : ℝ}
    (hε : 0 < ε) (x : Vec d) :
    (minOneDiv hU u hε).grad x = ε⁻¹ • (if u.toFun x ≤ ε then u.grad x else 0) := by
  change ε⁻¹ • (minConst hU u hε.le).grad x = _
  rw [minConst_grad]

/-- Level sets carry zero weak gradient on open sets of arbitrary measure. -/
theorem grad_ae_zero_on_level_set (hU : IsOpen U) (u : H1Function U) (c : ℝ) :
    ∀ᵐ x ∂volumeOn U, u.toFun x = c → u.grad x = 0 := by
  let V (n : ℕ) := U ∩ Metric.ball (0 : Vec d) n
  have hcover : (⋃ n, V n) = U := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.1
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : Vec d))
      exact ⟨n, hx, hn⟩
  have hm : volumeOn U = volume.restrict (⋃ n, V n) := congrArg volume.restrict hcover.symm
  rw [hm, ae_restrict_iUnion_iff]
  intro n
  have ho : IsOpen (V n) := hU.inter Metric.isOpen_ball
  have hf : volume (V n) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt
      (Metric.isBounded_ball.measure_lt_top : volume (Metric.ball (0 : Vec d) n) < ⊤)).ne
  exact PDE.Ch4Infra.grad_ae_zero_on_level_set ho hf
    (u.restrict ho Set.inter_subset_left) c

end IsotropicDrift.Foundations.SobolevAdapt
