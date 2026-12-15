/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.ScalarComposition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp

/-!
# Interval preservation under the scalar fill

Averages preserve the prescribed interval, and disjoint sampling balls
allow the local convex-combination property to pass to whole generations.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)}

/-- A finite positive-volume average preserves almost-everywhere interval bounds. -/
theorem fillAverage_mem_Icc {f : Vec d → ℝ} {lo hi : ℝ}
    (hUpos : 0 < volume U) (hUfin : volume U ≠ ⊤) (hf : IntegrableOn f U)
    (h : ∀ᵐ x ∂volumeOn U, f x ∈ Icc lo hi) :
    integralAverage U f ∈ Icc lo hi := by
  have hpos : 0 < (volume U).toReal := ENNReal.toReal_pos hUpos.ne' hUfin
  have hv : 0 ≤ (volume U).toReal⁻¹ := inv_nonneg.mpr hpos.le
  have he (c : ℝ) :
      (volume U).toReal⁻¹ * (∫ _ in U, c) = c := by
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
    field_simp
  constructor
  · rw [← he lo, integralAverage]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_ae (integrableOn_const hUfin) hf (h.mono fun _ hx => hx.1)) hv
  · rw [← he hi, integralAverage]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_ae hf (integrableOn_const hUfin) (h.mono fun _ hx => hx.2)) hv

/-- If each replacement mean lies in an interval containing the incoming
data, then the composed map preserves that interval. -/
theorem fillScalarThrough_ae_mem_Icc
    (I : Finset (Label d)) (ξ : Label d → Vec d → ℝ)
    (M : Label d → (Vec d → ℝ) → ℝ) (B : Label d → Set (Vec d))
    (hmeas : ∀ β ∈ I, AEMeasurable (ξ β) (volumeOn U))
    (hRange : ∀ β ∈ I, ∀ x, ξ β x ∈ Icc (0 : ℝ) 1)
    (hDisj : ∀ β ∈ I, ∀ γ ∈ I, β ≠ γ → β.generation = γ.generation → Disjoint (B β) (B γ))
    (hZero : ∀ β ∈ I, ∀ x ∉ B β, ξ β x = 0)
    {lo hi : ℝ}
    (hM : ∀ β ∈ I, ∀ u : Vec d → ℝ, AEMeasurable u (volumeOn U) →
      (∀ᵐ x ∂volumeOn U, u x ∈ Icc lo hi) → M β u ∈ Icc lo hi)
    (w : Vec d → ℝ) (hw : AEMeasurable w (volumeOn U))
    (hVal : ∀ᵐ x ∂volumeOn U, w x ∈ Icc lo hi) (j : ℕ) :
    AEMeasurable (fillScalarThrough I ξ M j w) (volumeOn U) ∧
      ∀ᵐ x ∂volumeOn U, fillScalarThrough I ξ M j w x ∈ Icc lo hi := by
  let step := fun β u => fillScalarStep (ξ β) (M β u) u
  change AEMeasurable (fillThrough I step j w) (volumeOn U) ∧
    ∀ᵐ x ∂volumeOn U, fillThrough I step j w x ∈ Icc lo hi
  have hoff (β : Label d) (hβ : β ∈ I) (u : Vec d → ℝ) (x : Vec d) (hx : x ∉ B β) :
      step β u x = u x := fillScalarStep_eq_of_cutoff_eq_zero (hZero β hβ x hx)
  induction j with
  | zero => exact ⟨hw, hVal⟩
  | succ j ih =>
    obtain ⟨hu, hIn⟩ := ih
    let u := fillThrough I step j w
    change AEMeasurable (fillGeneration I step j u) (volumeOn U) ∧
      ∀ᵐ x ∂volumeOn U, fillGeneration I step j u x ∈ Icc lo hi
    refine ⟨?_, ?_⟩
    · let J := I.filter (fun β => β.generation = j)
      have hs : AEMeasurable (∑ β ∈ J, (fun x => step β u x - u x)) (volumeOn U) := by
        apply Finset.aemeasurable_sum
        intro β hβ
        have hξ := hmeas β (Finset.mem_filter.mp hβ).1
        change AEMeasurable (fun x => (1 - ξ β x) * u x + ξ β x * M β u - u x) _
        exact (((aemeasurable_const.sub hξ).mul hu).add (hξ.mul_const _)).sub hu
      change AEMeasurable (fun x => u x + ∑ β ∈ J, (step β u x - u x)) (volumeOn U)
      simpa only [Pi.add_def, Finset.sum_apply] using hu.add hs
    · filter_upwards [hIn] with x hx
      by_cases h : ∃ β ∈ I, β.generation = j ∧ x ∈ B β
      · obtain ⟨β, hβ, hj, hxB⟩ := h
        subst j
        rw [fillGeneration_eq_step_on_sample I step B hoff hDisj u β hβ hxB]
        exact fillScalarStep_mem_Icc (hRange β hβ x).1 (hRange β hβ x).2 hx
          (hM β hβ u hu hIn)
      · rw [fillGeneration_eq_self_off_samples I step B hoff j u x
          (fun β hβ hj hm => h ⟨β, hβ, hj, hm⟩)]
        exact hx

end IsotropicDrift.Construction

end
