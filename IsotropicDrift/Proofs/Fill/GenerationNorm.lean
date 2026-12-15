/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.Generation
public import IsotropicDrift.Construction.KitNotation
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Norm estimates for simultaneous generation updates

The sampling balls of a generation are disjoint, so their local
estimates add in the integral of the norm to the exponent. The
generation bound is independent of its number of labels.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {E : Type*} [AddCommGroup E]

/-- Bound the integral of a nonnegative density after a simultaneous update
using one local bound on each sampling ball. -/
theorem fillGeneration_lintegral_le
    (I : Finset (Label d)) (step : Label d → (Vec d → E) → Vec d → E)
    (B : Label d → Set (Vec d)) (μ : Measure (Vec d)) (f : E → ℝ≥0∞)
    (j : ℕ) (w : Vec d → E) {C : ℝ≥0∞} (hC : 1 ≤ C)
    (hB : ∀ β ∈ I, MeasurableSet (B β))
    (hdisj : ∀ β ∈ I, ∀ γ ∈ I, β ≠ γ → β.generation = γ.generation → Disjoint (B β) (B γ))
    (hoff : ∀ β ∈ I, ∀ x ∉ B β, step β w x = w x)
    (hbound : ∀ β ∈ I, β.generation = j →
      (∫⁻ x in B β, f (step β w x) ∂μ) ≤ C * ∫⁻ x in B β, f (w x) ∂μ) :
    (∫⁻ x, f (fillGeneration I step j w x) ∂μ) ≤ C * ∫⁻ x, f (w x) ∂μ := by
  let J := I.filter (fun β => β.generation = j)
  let R := ⋃ β ∈ J, B β
  let u := fillGeneration I step j w
  have hBJ (β : Label d) (hβ : β ∈ J) : MeasurableSet (B β) :=
    hB β (Finset.mem_filter.mp hβ).1
  have hR : MeasurableSet R := J.measurableSet_biUnion hBJ
  have hdisjJ : (↑J : Set (Label d)).PairwiseDisjoint B := by
    intro β hβ γ hγ hne
    obtain ⟨hβI, hβj⟩ := Finset.mem_filter.mp hβ
    obtain ⟨hγI, hγj⟩ := Finset.mem_filter.mp hγ
    exact hdisj β hβI γ hγI hne (hβj.trans hγj.symm)
  have hloc (β : Label d) (hβ : β ∈ J) :
      (∫⁻ x in B β, f (u x) ∂μ) ≤ C * ∫⁻ x in B β, f (w x) ∂μ := by
    obtain ⟨hβI, hβj⟩ := Finset.mem_filter.mp hβ
    refine le_trans ?_ (hbound β hβI hβj)
    apply le_of_eq
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem (hB β hβI)
    intro x hx
    apply congrArg f
    apply fillGeneration_eq_step I step j w x β hβI hβj
    intro γ hγ hγj hne
    exact hoff γ hγ x fun hy => Set.disjoint_left.mp
      (hdisj γ hγ β hβI hne (hγj.trans hβj.symm)) hy hx
  have hrest : (∫⁻ x in Rᶜ, f (u x) ∂μ) = ∫⁻ x in Rᶜ, f (w x) ∂μ := by
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem hR.compl
    intro x hx
    apply congrArg f
    apply fillGeneration_eq_self
    intro β hβ hj
    apply hoff β hβ x
    exact fun hb => hx (mem_iUnion₂.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ, hj⟩, hb⟩)
  have hpart (v : Vec d → E) :
      (∫⁻ x in R, f (v x) ∂μ) = ∑ β ∈ J, ∫⁻ x in B β, f (v x) ∂μ :=
    lintegral_biUnion_finset hdisjJ hBJ _
  change (∫⁻ x, f (u x) ∂μ) ≤ C * ∫⁻ x, f (w x) ∂μ
  rw [← lintegral_add_compl (fun x => f (u x)) hR, ← lintegral_add_compl (fun x => f (w x)) hR,
    hrest, hpart, hpart, mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum hloc) (le_mul_of_one_le_left' hC)

/-- Repeated generation bounds yield one multiplicative factor per processed generation. -/
theorem fillThrough_lintegral_le
    (I : Finset (Label d)) (step : Label d → (Vec d → E) → Vec d → E)
    (B : Label d → Set (Vec d)) (μ : Measure (Vec d)) (f : E → ℝ≥0∞)
    {C : ℝ≥0∞} (hC : 1 ≤ C)
    (hB : ∀ β ∈ I, MeasurableSet (B β))
    (hdisj : ∀ β ∈ I, ∀ γ ∈ I, β ≠ γ → β.generation = γ.generation → Disjoint (B β) (B γ))
    (hoff : ∀ β ∈ I, ∀ w x, x ∉ B β → step β w x = w x)
    (hbound : ∀ β ∈ I, ∀ w,
      (∫⁻ x in B β, f (step β w x) ∂μ) ≤ C * ∫⁻ x in B β, f (w x) ∂μ)
    (j : ℕ) (w : Vec d → E) :
    (∫⁻ x, f (fillThrough I step j w x) ∂μ) ≤ C ^ j * ∫⁻ x, f (w x) ∂μ := by
  induction j with
  | zero => simp only [fillThrough, pow_zero, one_mul, le_refl]
  | succ j ih =>
    rw [fillThrough, pow_succ', mul_assoc]
    exact (fillGeneration_lintegral_le I step B μ f j _ hC hB hdisj
      (fun β hβ => hoff β hβ _) (fun β hβ _ => hbound β hβ _)).trans
      (mul_le_mul_right ih C)

end IsotropicDrift.Construction

end
