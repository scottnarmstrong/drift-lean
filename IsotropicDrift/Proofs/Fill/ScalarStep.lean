/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.Ch4.H10
public import PDEFoundation.Sobolev.Mean
import PDEFoundation.Sobolev.H1.Mean
import Mathlib.Tactic.Ring

/-!
# The scalar step of the fill

A step interpolates with the mean on its sampling annulus. A cut ball uses
the same interpolation with target value zero. The following product rule
applies to either choice of target.
-/

public section

open Set MeasureTheory PDE PDE.Ch4Infra

namespace IsotropicDrift.Construction

variable {d : ℕ} {U A : Set (Vec d)}

/-- Interpolate the input against the prescribed replacement value. -/
@[expose] def fillScalarStep (ξ : Vec d → ℝ) (m : ℝ) (w : Vec d → ℝ) : Vec d → ℝ :=
  fun x => (1 - ξ x) * w x + ξ x * m

/-- One uncut step of the scalar fill, using the annular mean. -/
@[expose] noncomputable def fillAnnularStep
    (A : Set (Vec d)) (ξ w : Vec d → ℝ) : Vec d → ℝ :=
  fillScalarStep ξ (integralAverage A w) w

theorem fillScalarStep_eq_of_cutoff_eq_zero {ξ w : Vec d → ℝ} {m : ℝ} {x : Vec d}
    (hx : ξ x = 0) : fillScalarStep ξ m w x = w x := by
  simp only [fillScalarStep, hx, sub_zero, one_mul, zero_mul, add_zero]

theorem fillScalarStep_eq_of_cutoff_eq_one {ξ w : Vec d → ℝ} {m : ℝ} {x : Vec d}
    (hx : ξ x = 1) : fillScalarStep ξ m w x = m := by
  simp only [fillScalarStep, hx, sub_self, zero_mul, one_mul, zero_add]

/-- A step preserves any closed interval containing the old value and the
replacement value. -/
theorem fillScalarStep_mem_Icc {ξ w : Vec d → ℝ} {a b m : ℝ} {x : Vec d}
    (hξ₀ : 0 ≤ ξ x) (hξ₁ : ξ x ≤ 1) (hw : w x ∈ Icc a b) (hm : m ∈ Icc a b) :
    fillScalarStep ξ m w x ∈ Icc a b := by
  have h₀ := sub_nonneg.mpr hξ₁
  refine ⟨?_, ?_⟩
  · calc
      a = (1 - ξ x) * a + ξ x * a := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hw.1 h₀)
        (mul_le_mul_of_nonneg_left hm.1 hξ₀)
  · calc
      fillScalarStep ξ m w x ≤ (1 - ξ x) * b + ξ x * b :=
        add_le_add (mul_le_mul_of_nonneg_left hw.2 h₀)
          (mul_le_mul_of_nonneg_left hm.2 hξ₀)
      _ = b := by ring

/-- A bounded Lipschitz step has the product-rule weak gradient, and its
compactly supported correction belongs to the zero-trace Sobolev space. -/
theorem fillScalarStep_h1 [IsFiniteMeasure (volumeOn U)] (hU : IsOpen U)
    (w : H1Function U) (m : ℝ) {ξ : Vec d → ℝ} {L : ℝ} (hξ : EucLip L ξ)
    (hL : 0 ≤ L) (hRange : ∀ x, ξ x ∈ Icc (0 : ℝ) 1)
    (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ U) :
    ∃ v : H1Function U, v.toFun = fillScalarStep ξ m w ∧
      v.grad = (fun x => (1 - ξ x) • w.grad x +
        (m - w x) • classicalGradient ξ x) ∧
      ∃ c : H10Function U, c.toH1Function.toFun = (fun x => v x - w x) ∧
        c.toH1Function.grad = (fun x => v.grad x - w.grad x) := by
  have hM (x : Vec d) : |ξ x| ≤ 1 := (abs_of_nonneg (hRange x).1).trans_le (hRange x).2
  let u : H1Function U := H1Function.const m - w
  let c : H10Function U := mulLipH10 hU u hξ hL hM hξc hξU
  let v := w + c.toH1Function
  have hval (x : Vec d) : c x = ξ x * (m - w x) := by
    simp only [c, mulLipH10_toH1Function, mulLip_toFun, u, H1Function.sub_toFun,
      H1Function.const_apply]
  have hgrad (x : Vec d) :
      c.toH1Function.grad x = ξ x • (-w.grad x) + (m - w x) • classicalGradient ξ x := by
    simp only [c, mulLipH10_toH1Function, mulLip_grad, u, H1Function.sub_toFun,
      H1Function.sub_grad, H1Function.grad_const, H1Function.const_apply, zero_sub]
  refine ⟨v, ?_, ?_, c, ?_, ?_⟩
  · funext x
    change (w + c.toH1Function).toFun x = _
    rw [H1Function.add_toFun]
    change w x + c x = _
    rw [hval, fillScalarStep]
    ring
  · funext x i
    change (w + c.toH1Function).grad x i = _
    rw [H1Function.add_grad]
    change (w.grad x + c.toH1Function.grad x) i = _
    rw [hgrad]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · funext x
    change c.toH1Function.toFun x = (w + c.toH1Function).toFun x - w x
    rw [H1Function.add_toFun]
    change c x = w x + c x - w x
    ring
  · funext x i
    change c.toH1Function.grad x i = (w + c.toH1Function).grad x i - w.grad x i
    rw [H1Function.add_grad]
    change c.toH1Function.grad x i = w.grad x i + c.toH1Function.grad x i - w.grad x i
    ring

end IsotropicDrift.Construction

end
