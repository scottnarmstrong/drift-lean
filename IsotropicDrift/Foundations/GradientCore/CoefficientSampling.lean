/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.GradientCore.LocalRestriction
import IsotropicDrift.Foundations.Truncation.CoefficientBounds
import PDEFoundation.Ambient.MatrixPerturbation
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Forcing and ellipticity on the sampled set -/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction Truncation GoodLambda

variable {d : ℕ}

/-- Enlarging the excluded region preserves the off-obstacle contrast
on a comparison domain, as used at Section 8. -/
theorem nearIdentityOn_larger_obstacle {U K L : Set (Vec d)} {cEff : ℝ}
    {a : Vec d → Mat d} (ha : IsNearIdentityOff cEff U K a) (hKL : U ∩ K ⊆ L) :
    IsNearIdentityOff cEff U L a := by
  obtain ⟨hm, hB, hcoer, hclose⟩ := ha
  have hsub : U \ L ⊆ U \ K := fun _ hx => ⟨hx.1, fun hk => hx.2 (hKL ⟨hx.1, hk⟩)⟩
  exact ⟨hm, hB, hcoer, hclose.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))⟩

/-- The half-ellipticity used on Z in Section 8. -/
theorem half_ellipticity_off {U K : Set (Vec d)} (hU : MeasurableSet U) (hK : MeasurableSet K)
    {cEff : ℝ} (hc : cEff ≤ 1 / 4) {a : Vec d → Mat d}
    (ha : IsNearIdentityOff cEff U K a) :
    ∀ᵐ x ∂volume.restrict U, x ∈ U \ K → ∀ ξ,
      (1 / 2 : ℝ) * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (a x)) ξ) := by
  apply (ae_restrict_iff' (hU.diff hK)).1
  rw [Measure.restrict_restrict_of_subset sdiff_subset]
  filter_upwards [ha.2.2.2] with x hx ξ
  have hh := one_sub_delta_mul_vecNormSq_le_vecDot_matVecMul_of_isMatrixPerturbationLE hx ξ
  rw [← vecDot_matVecMul_symmPart] at hh
  exact (mul_le_mul_of_nonneg_right (by linarith only [hc]) (vecNormSq_nonneg _)).trans hh

/-- The datum H = |σ^(-1/2)F| at Section 8 is in the
same Lebesgue space as F, by qualitative coercivity. -/
theorem sourceSize_memLp {U K : Set (Vec d)} {cEff : ℝ} {p : ℝ≥0∞}
    {a : Vec d → Mat d} {F : Vec d → Vec d}
    (ha : IsNearIdentityOff cEff U K a) (hF : VecMemLp p U F) :
    MemLp (sourceSize a F) p (volume.restrict U) := by
  obtain ⟨ham, _, ⟨c, hc, hell⟩, _⟩ := ha
  have hameas : AEMeasurable a (volume.restrict U) := by
    change AEMeasurable (fun x (i j : Fin d) => a x i j) (volume.restrict U)
    exact aemeasurable_pi_iff.2 fun i => aemeasurable_pi_iff.2 fun j =>
      ((continuous_id.matrix_elem i j).comp_aestronglyMeasurable ham).aemeasurable
  have hFmeas : AEStronglyMeasurable F (volume.restrict U) :=
    (aemeasurable_pi_iff.2 fun i => (hF i).aemeasurable).aestronglyMeasurable
  have hF' : GradMemLpOn U p F := hF
  exact memLp_fluxMagnitude hc hameas hFmeas hF'.memLp_vecEuclideanNorm hell

end IsotropicDrift.Foundations.GradientCore

end
