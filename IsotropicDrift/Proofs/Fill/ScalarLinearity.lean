/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.ScalarComposition
import IsotropicDrift.Proofs.Fill.GenerationLinearity
import PDEFoundation.Measure.NormalizedLp

/-!
# Scalar composition on square-integrable representatives

The annular averages yield a linear scalar composition on the entire
square-integrable input space. The cut decisions can be fixed separately
from the input.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {U : Set (Vec d)}

/-- Composition with a fixed family of kept averages is square integrable,
linear, and compatible with almost-everywhere equality. -/
theorem fillScalarThrough_l2 (I : Finset (Label d))
    (ξ : Label d → Vec d → ℝ) (A : Label d → Set (Vec d)) (keep : Label d → Prop)
    [DecidablePred keep] (hfin : volume U ≠ ⊤)
    (hA : ∀ β ∈ I, A β ⊆ U)
    (hξ : ∀ β ∈ I, AEStronglyMeasurable (ξ β) (volumeOn U))
    (hRange : ∀ β ∈ I, ∀ x, ξ β x ∈ Icc (0 : ℝ) 1) :
    let M := fun β u => if keep β then integralAverage (A β) u else 0
    let F := fillScalarThrough I ξ M
    (∀ j u, MemLp u 2 (volumeOn U) → MemLp (F j u) 2 (volumeOn U)) ∧
    (∀ j u v, MemLp u 2 (volumeOn U) → MemLp v 2 (volumeOn U) →
      u =ᵐ[volumeOn U] v → F j u =ᵐ[volumeOn U] F j v) ∧
    (∀ j u v (c : ℝ), MemLp u 2 (volumeOn U) → MemLp v 2 (volumeOn U) →
      F j (u + c • v) =ᵐ[volumeOn U] F j u + c • F j v) := by
  dsimp only
  let M := fun (β : Label d) (u : Vec d → ℝ) => if keep β then integralAverage (A β) u else 0
  let step := fun β u => fillScalarStep (ξ β) (M β u) u
  let Good := fun u : Vec d → ℝ => MemLp u 2 (volumeOn U)
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  have hInt {u : Vec d → ℝ} (hu : Good u) (β : Label d) (hβ : β ∈ I) :
      IntegrableOn u (A β) :=
    (hu.integrable (by norm_num)).mono_measure (Measure.restrict_mono_set volume (hA β hβ))
  have hAdd (u v : Vec d → ℝ) (c : ℝ) (hu : Good u) (hv : Good v) : Good (u + c • v) :=
    hu.add (hv.const_smul c)
  have hm (β : Label d) (hβ : β ∈ I) {u : Vec d → ℝ} (hu : Good u) : Good (step β u) := by
    have ha : MemLp (ξ β) ⊤ (volumeOn U) := by
      apply memLp_top_of_bound (hξ β hβ) 1
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hRange β hβ x).1]
        exact (hRange β hβ x).2
    have hb : MemLp (fun x => 1 - ξ β x) ⊤ (volumeOn U) := (memLp_const (1 : ℝ)).sub ha
    exact (hb.mul hu).add ((ha.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)).mul_const _)
  have hGood (j : ℕ) (u : Vec d → ℝ) (hu : Good u) : Good (fillThrough I step j u) := by
    induction j with
    | zero => exact hu
    | succ j ih =>
      simp only [fillThrough]
      refine ih.add ?_
      exact memLp_finsetSum _ fun β hβ => (hm β (Finset.mem_filter.mp hβ).1 ih).sub ih
  have hcongr (β : Label d) (hβ : β ∈ I) {u v : Vec d → ℝ} (_ : Good u) (_ : Good v)
      (he : u =ᵐ[volumeOn U] v) : step β u =ᵐ[volumeOn U] step β v := by
    have hM : M β u = M β v := by
      unfold M
      split
      · rw [integralAverage, integralAverage,
          integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (hA β hβ) he)]
      · rfl
    filter_upwards [he] with x hx
    simp only [step, fillScalarStep, hM, hx]
  have hlin (β : Label d) (hβ : β ∈ I) {u v : Vec d → ℝ} (hu : Good u) (hv : Good v) (c : ℝ) :
      step β (u + c • v) =ᵐ[volumeOn U] step β u + c • step β v := by
    have hM : M β (u + c • v) = M β u + c * M β v := by
      by_cases hk : keep β
      · simp only [M, hk, ite_true, integralAverage]
        simp only [Pi.add_apply]
        rw [integral_add (hInt hu β hβ) ((show Integrable v (volumeOn (A β)) from hInt hv β hβ).smul c)]
        simp only [Pi.smul_apply, integral_smul]
        simp only [smul_eq_mul]
        ring
      · simp only [M, hk, ite_false, mul_zero, add_zero]
    exact Eventually.of_forall fun x => by
      simp only [step, fillScalarStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM]
      ring
  exact ⟨hGood, fun j _ _ hu hv he => fillThrough_ae_congr I step Good hGood hcongr hu hv he j,
    fun j _ _ c hu hv => fillThrough_ae_linear I step Good hGood hAdd hcongr hlin hu hv c j⟩

end IsotropicDrift.Construction

end
