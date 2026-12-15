/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateTestPair.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The field `Ṽ` is bounded on bounded sets (Section 11)

`Ṽ = Π𝐕 - Σ_{i∈I_{z₀}} [𝐕(p_i)·(y - x̄_i)] ∇λ_i` is a finite combination of the bounded
functions `Π`, `𝐕`, the affine functions `ℓ_i` and the essentially bounded weak gradients `∇λ_i`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- A continuous function is essentially bounded on a bounded measurable set. -/
theorem testPair_memLp_top_of_continuous {W : Set (Vec d)} (hW : Bornology.IsBounded W)
    (hWm : MeasurableSet W) {f : Vec d → ℝ} (hf : Continuous f) :
    MemLp f ⊤ (volume.restrict W) := by
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hW.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hW.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' hWm).mpr (Filter.Eventually.of_forall fun x hx => hC x (subset_closure hx))

/-- The components of `Ṽ` are in `L^∞(W)` for a bounded measurable set `W`. -/
theorem testVtilde_memLp_top {p : ConstructionParams d} {st : State d} {S : ℝ}
    {z₀ : Fin d → ℤ} {dlam : Label d → Vec d → Vec d} {V : Vec d → Vec d}
    {W : Set (Vec d)} (hW : Bornology.IsBounded W) (hWm : MeasurableSet W)
    (hV : Continuous V) (hPi : Continuous (piAnn p st))
    (hfin : (annIndex p st S z₀).Finite)
    (hdlam : ∀ i ∈ annIndex p st S z₀, VecMemLp ⊤ univ (dlam i)) (j : Fin d) :
    MemLp (fun y => testVtilde p st S z₀ dlam V y j) ⊤ (volume.restrict W) := by
  have hrw : (fun y => testVtilde p st S z₀ dlam V y j) = fun y =>
      piAnn p st y * V y j - ∑ i ∈ hfin.toFinset,
        vecDot (V i.center) (y - annMean p st i) * dlam i y j := by
    funext y
    simp only [testVtilde, finsum_mem_eq_finite_toFinset_sum _ hfin, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [hrw]
  refine MemLp.sub ?_ (memLp_finsetSum _ fun i hi => ?_)
  · exact (testPair_memLp_top_of_continuous hW hWm
      (hPi.mul ((continuous_apply j).comp hV)))
  · have hi' : i ∈ annIndex p st S z₀ := hfin.mem_toFinset.mp hi
    have hℓ : MemLp (fun y => vecDot (V i.center) (y - annMean p st i)) ⊤ (volume.restrict W) := by
      refine testPair_memLp_top_of_continuous hW hWm ?_
      simp only [vecDot]
      exact continuous_finsetSum _ fun k _ =>
        continuous_const.mul ((continuous_apply k).comp (continuous_id.sub continuous_const))
    exact hℓ.mul ((hdlam i hi' j).mono_measure (Measure.restrict_mono (subset_univ _) le_rfl))

end IsotropicDrift.Construction

end
