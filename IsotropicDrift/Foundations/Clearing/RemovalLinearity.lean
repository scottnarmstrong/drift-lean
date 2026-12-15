/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.RemovalTuple
import IsotropicDrift.Foundations.Clearing.AnnularLinearity

/-! # Linearity and uniqueness of the removal construction -/

public section

open Set MeasureTheory Filter

namespace IsotropicDrift.Foundations.Clearing

open PDE Poincare Neumann

variable {d k : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem isWeakSolution_smul_zero {W : Set (Vec d)} {u : H1Function W}
    {f : Vec d → ℝ} (hu : IsWeakSolution u f 0) (c : ℝ) :
    IsWeakSolution (c • u) (c • f) 0 := by
  refine ⟨hu.1.const_smul c, hu.2.1, fun v => ?_⟩
  have hv := hu.2.2 v
  simp only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero, add_zero] at hv ⊢
  simp only [H1Function.smul_grad, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, integral_const_mul]
  exact congrArg (c * ·) hv

private theorem incomingCurrent_smul (date : ι → ℕ) (ζ : ι → Vec d → ℝ)
    (G : Vec d → Vec d) (h : ι → Vec d → Vec d) (j k : ℕ) (c : ℝ) :
    incomingCurrent date ζ (c • G) (fun i => c • h i) j k =
      c • incomingCurrent date ζ G h j k := by
  funext x
  simp only [incomingCurrent, Pi.smul_apply, smul_add, Finset.smul_sum]
  rw [smul_comm _ c (G x)]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  exact Finset.sum_congr rfl fun i _ => smul_comm _ c (h i x)

omit [Fintype ι] in
private theorem cutoffSource_smul (ζ f : Vec d → ℝ) (G : Vec d → Vec d) (c : ℝ) :
    cutoffSource ζ (c • f) (c • G) = c • cutoffSource ζ f G := by
  funext x
  simp only [cutoffSource, vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Taking differences of the data and of the solved corrections preserves
the equations of Section 8. -/
theorem IsRemovalTuple.sub {date : ι → Fin k} {W : ι → Set (Vec d)}
    {ζ : ι → Vec d → ℝ} {f g : Vec d → ℝ} {G F : Vec d → Vec d}
    {h l : ι → Vec d → Vec d}
    (hh : IsRemovalTuple date W ζ f G h) (hl : IsRemovalTuple date W ζ g F l) :
    IsRemovalTuple date W ζ (f - g) (G - F) (fun i => h i - l i) :=
  annular_difference_solves date W ζ f g G F h l hh hl

/-- Scaling both inputs scales the corrections in Section 8. -/
theorem IsRemovalTuple.smul {date : ι → Fin k} {W : ι → Set (Vec d)}
    {ζ : ι → Vec d → ℝ} {f : Vec d → ℝ} {G : Vec d → Vec d}
    {h : ι → Vec d → Vec d} (hh : IsRemovalTuple date W ζ f G h) (c : ℝ) :
    IsRemovalTuple date W ζ (c • f) (c • G) (fun i => c • h i) := by
  intro i
  obtain ⟨u, hu, hSol⟩ := hh i
  refine ⟨c • u, ?_, ?_⟩
  · funext x
    change (c • h i) x = _
    rw [hu, H1Function.smul_grad, Pi.smul_apply]
    by_cases hx : x ∈ W i
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  · rw [incomingCurrent_smul, cutoffSource_smul]
    exact isWeakSolution_smul_zero hSol c

/-- The current given by Section 8 is independent of
the representatives of the local Neumann gradients. -/
theorem IsRemovalTuple.ae_eq_current {date : ι → Fin k} {W : ι → Set (Vec d)}
    {ζ : ι → Vec d → ℝ} {f : Vec d → ℝ} {G : Vec d → Vec d}
    {h l : ι → Vec d → Vec d} (hh : IsRemovalTuple date W ζ f G h)
    (hl : IsRemovalTuple date W ζ f G l) (hW : ∀ i, MeasurableSet (W i)) (j : Fin k) :
    incomingCurrent (fun i => (date i).val) ζ G h j k =ᵐ[volume]
      incomingCurrent (fun i => (date i).val) ζ G l j k := by
  have hsame : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i, h i x = l i x :=
    ae_all_iff.mpr (annular_corrections_ae_unique date W hW ζ f G h l hh hl)
  filter_upwards [hsame] with x hx
  rw [incomingCurrent_eq_sum_older, incomingCurrent_eq_sum_older]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hx i]

/-- Differences of the resulting currents agree almost everywhere with
the current computed for the difference of both input fields. -/
theorem IsRemovalTuple.sub_current {date : ι → Fin k} {W : ι → Set (Vec d)}
    {ζ : ι → Vec d → ℝ} {f g : Vec d → ℝ} {G F : Vec d → Vec d}
    {h l m : ι → Vec d → Vec d}
    (hh : IsRemovalTuple date W ζ f G h) (hl : IsRemovalTuple date W ζ g F l)
    (hm : IsRemovalTuple date W ζ (f - g) (G - F) m) (hW : ∀ i, MeasurableSet (W i)) (j : Fin k) :
    (incomingCurrent (fun i => (date i).val) ζ G h j k -
      incomingCurrent (fun i => (date i).val) ζ F l j k) =ᵐ[volume]
      incomingCurrent (fun i => (date i).val) ζ (G - F) m j k := by
  rw [← incomingCurrent_sub]
  exact (hh.sub hl).ae_eq_current hm hW j

/-- Scalar multiplication commutes almost everywhere with the current
computed by the descending solve. -/
theorem IsRemovalTuple.smul_current {date : ι → Fin k} {W : ι → Set (Vec d)}
    {ζ : ι → Vec d → ℝ} {f : Vec d → ℝ} {G : Vec d → Vec d}
    {h m : ι → Vec d → Vec d}
    (hh : IsRemovalTuple date W ζ f G h) (c : ℝ)
    (hm : IsRemovalTuple date W ζ (c • f) (c • G) m) (hW : ∀ i, MeasurableSet (W i)) (j : Fin k) :
    (c • incomingCurrent (fun i => (date i).val) ζ G h j k) =ᵐ[volume]
      incomingCurrent (fun i => (date i).val) ζ (c • G) m j k := by
  rw [← incomingCurrent_smul]
  exact (hh.smul c).ae_eq_current hm hW j

end IsotropicDrift.Foundations.Clearing
