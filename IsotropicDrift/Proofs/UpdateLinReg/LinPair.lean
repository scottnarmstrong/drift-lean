/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateLinReg.Delta
public import IsotropicDrift.Proofs.UpdateBounds.PsiCap
public import IsotropicDrift.Proofs.UpdateTrialClose.Premises

/-!
# The linear pair is in `W^{1,2d}_loc` (Section 11)

`h_linreg` of `update_a_bounds_of_linbd`: for the data of one run of `d.update`, the linear pair
`ρ_lin = χ_lin ρ_n`, `h_lin = χ_lin h_n + Σ_ν Δh_ν` is `NlW1`: the old pair `(ρ_n, h_n)` is a continuous
representative with weak gradients in `L^{2d}_loc`, `χ_lin = 1 + Σ_ν Δχ_ν` and `NlW1` is an algebra.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- A continuous function with a weak gradient in `L^{2d}` of every bounded set is `NlW1`. -/
theorem nlW1_of_representative (hd : 3 ≤ d) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : Continuous f) (hw : HasWeakGradientOn univ f Df)
    (hDf : ∀ K : Set (Vec d), Bornology.IsBounded K →
      ∀ i, MemLp (fun x => Df x i) (2 * d : ℕ) (volume.restrict K)) : NlW1 f Df := by
  have h2 : (2 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
  have hloc {K : Set (Vec d)} (hK : IsCompact K) :
      MemLp f ⊤ (volumeOn K) := by
    have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem hK.measurableSet).mono hC)
  refine ⟨⟨⟨fun K hK _ => ?_, fun i K hK _ => ?_, hw⟩, fun K hK _ => hloc hK⟩,
    fun i K hK _ => hDf K hK.isBounded i⟩
  · have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (hloc hK).mono_exponent le_top
  · have : IsFiniteMeasure (volumeOn K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (hDf K hK.isBounded i).mono_exponent h2

/-- Finite sums of `NlW1` functions are `NlW1`, for some gradient. -/
theorem exists_nlW1_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ}
    (h : ∀ i ∈ s, ∃ Df : Vec d → Vec d, NlW1 (f i) Df) :
    ∃ D : Vec d → Vec d, NlW1 (fun x => ∑ i ∈ s, f i x) D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simpa using NlW1.const (d := d) 0⟩
  | insert a s ha ih =>
    obtain ⟨D₁, h₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨D₂, h₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨fun x => D₁ x + D₂ x, ?_⟩
    have := h₁.add h₂
    simpa only [Finset.sum_insert ha] using this

end IsotropicDrift.Construction

end
