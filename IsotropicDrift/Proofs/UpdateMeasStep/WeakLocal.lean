/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Locality of weak gradients

If `f` vanishes on an open set `U`, its weak gradient vanishes almost everywhere on `U`.  Used for
`∇η_z` (the gradient of the partition of unity vanishes off the support of `η_z`, `d.update`
Section 11).
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Proofs.UpdateMeasStep

variable {d : ℕ}

/-- **A weak gradient vanishes a.e. where the function vanishes on an open set.** -/
theorem ae_weakGradient_eq_zero_on_open {U : Set (PDE.Vec d)} (hU : IsOpen U)
    {f : PDE.Vec d → ℝ} {D : PDE.Vec d → PDE.Vec d} (hf : ∀ x ∈ U, f x = 0)
    (hD : ∀ i, LocallyIntegrable (fun x => D x i) volume)
    (hw : PDE.HasWeakGradientOn univ f D) : ∀ᵐ x ∂volume, x ∈ U → D x = 0 := by
  have hi : ∀ i : Fin d, ∀ᵐ x ∂volume, x ∈ U → D x i = 0 := fun i => by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hD i).locallyIntegrableOn U)
      fun g hg hgc hgs => ?_
    have h := hw i g hg hgc (subset_univ _)
    have hz : ∀ x, f x * (fderiv ℝ g x) (PDE.basisVec i) = 0 := fun x => by
      by_cases hx : x ∈ U
      · rw [hf x hx, zero_mul]
      · have : x ∉ tsupport g := fun h' => hx (hgs h')
        rw [(HasFDerivAt.of_notMem_tsupport ℝ this).fderiv]
        simp
    simp only [hz, integral_zero] at h
    have h' : ∫ x in univ, D x i * g x ∂volume = 0 := by linarith only [h]
    simpa [smul_eq_mul, mul_comm] using h'
  filter_upwards [ae_all_iff.2 hi] with x hx hxU
  funext i
  exact hx i hxU

end IsotropicDrift.Proofs.UpdateMeasStep

end
