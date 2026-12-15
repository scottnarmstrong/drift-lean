/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.PDE.WeakDivergenceForm
import PDEFoundation.Sobolev.H1.Mean

/-!
# Positive shifts in the adjoint equation

For the use of the empty-hierarchy Harnack inequality in Section 13, replacing u by u + ε preserves the drift flux if the drift is
multiplied by u/(u+ε). This multiplier has absolute value at most one.
-/

public section

open PDE MeasureTheory Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.UnitCore

variable {d : ℕ} {U : Set (Vec d)} {a : CoeffField d} {F : Vec d → Vec d}

private theorem shift_ratio_bounds {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    0 ≤ t / (t + ε) ∧ t / (t + ε) ≤ 1 :=
  ⟨div_nonneg ht (add_nonneg ht hε.le),
    (div_le_one (add_pos_of_nonneg_of_pos ht hε)).2 (le_add_of_nonneg_right hε.le)⟩

/-- The positive shift from Section 13, is a weak solution with
the same gradient and drift flux, and its drift remains in Lᵖ. -/
theorem exists_positive_shifted_solution (hfin : volume U ≠ ∞)
    {u : H1Function U} (hu : IsWeakDivergenceFormSolutionOn a U u 0 (fun x => u x • F x))
    (hpos : ∀ᵐ x ∂volumeOn U, 0 ≤ u x)
    {p : ℝ≥0∞} (hF : ∀ i : Fin d, MemLp (fun x => F x i) p (volumeOn U))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : H1Function U,
      (∀ x, v x = u x + ε) ∧ v.grad = u.grad ∧ (∀ᵐ x ∂volumeOn U, 0 < v x) ∧
      (∀ i : Fin d, MemLp (fun x => (u x / (u x + ε)) * F x i) p (volumeOn U)) ∧
      IsWeakDivergenceFormSolutionOn a U v 0
        (fun x => v x • ((u x / (u x + ε)) • F x)) := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  let v := u + (H1Function.const ε : H1Function U)
  have hgrad : v.grad = u.grad := by
    funext x
    change u.grad x + 0 = u.grad x
    rw [add_zero]
  have h_ratio : AEStronglyMeasurable (fun x => u x / (u x + ε)) (volumeOn U) := by
    exact (u.memL2.aemeasurable.div (u.memL2.aemeasurable.add aemeasurable_const)).aestronglyMeasurable
  have heq : (fun x => v x • ((u x / (u x + ε)) • F x)) =ᵐ[volumeOn U]
      (fun x => u x • F x) := by
    filter_upwards [hpos] with x hx
    change (u x + ε) • ((u x / (u x + ε)) • F x) = u x • F x
    rw [smul_smul, mul_comm (u x + ε), div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos hx hε).ne']
  refine ⟨v, fun _ => rfl, hgrad, hpos.mono (fun _ hx => add_pos_of_nonneg_of_pos hx hε),
    ?_, ?_⟩
  · intro i
    apply (hF i).mono (h_ratio.mul (hF i).aestronglyMeasurable)
    filter_upwards [hpos] with x hx
    obtain ⟨h₀, h₁⟩ := shift_ratio_bounds hx hε
    change ‖(u x / (u x + ε)) * F x i‖ ≤ ‖F x i‖
    rw [norm_mul, Real.norm_of_nonneg h₀]
    exact mul_le_of_le_one_left (norm_nonneg _) h₁
  · intro φ
    obtain ⟨hi, h⟩ := hu φ
    have hFφ : (fun x => vecDot (v x • ((u x / (u x + ε)) • F x)) (φ.grad x)) =ᵐ[volumeOn U]
        (fun x => vecDot (u x • F x) (φ.grad x)) :=
      heq.mono fun x hx => congrArg (fun z => vecDot z (φ.grad x)) hx
    refine ⟨⟨?_, hi.source_integrable, hi.forcing_integrable.congr hFφ.symm⟩, ?_⟩
    · simpa only [hgrad] using hi.flux_integrable
    · rw [integral_congr_ae hFφ]
      simpa only [hgrad] using h

end IsotropicDrift.Foundations.UnitCore
