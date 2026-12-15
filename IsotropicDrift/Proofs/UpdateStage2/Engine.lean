/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation

/-!
# An `L²` engine for the local errors of Stage 2

`vecLpNorm_two_le_sqrt_integral`: if `|f|² ≤ h` almost everywhere on `A`, with `h ≥ 0` integrable on
`A`, then `‖f‖_{L²(A)} ≤ (∫_A h)^{1/2}`.  Only almost-everywhere measurability of `|f|` is used (the
fields of Stage 2 are defined piecewise through the root of the component).
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ}

/-- **Square bound ⟹ norm bound.** -/
theorem vecLpNorm_two_le_sqrt_integral {A : Set (Vec d)} {f : Vec d → Vec d} {h : Vec d → ℝ}
    (hfm : AEStronglyMeasurable (fun x => vecEuclideanNorm (f x)) (volume.restrict A))
    (hh : Integrable h (volume.restrict A))
    (h0 : ∀ᵐ x ∂volume.restrict A, 0 ≤ h x)
    (hf : ∀ᵐ x ∂volume.restrict A, vecNormSq (f x) ≤ h x) :
    Construction.vecLpNorm 2 A f ≤ ENNReal.ofReal (Real.sqrt (∫ x in A, h x)) := by
  have hhm : AEStronglyMeasurable (fun x => Real.sqrt (h x)) (volume.restrict A) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hh.aestronglyMeasurable
  have hle : Construction.vecLpNorm 2 A f ≤
      eLpNorm (fun x => Real.sqrt (h x)) 2 (volume.restrict A) := by
    unfold Construction.vecLpNorm
    refine eLpNorm_mono_ae_real (f := fun x => vecEuclideanNorm (f x))
      (g := fun x => Real.sqrt (h x)) hfm (hf.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact Real.sqrt_le_sqrt hx
  refine hle.trans ?_
  have hsq : eLpNorm (fun x => Real.sqrt (h x)) 2 (volume.restrict A) ^ 2 =
      ENNReal.ofReal (∫ x in A, h x) := by
    have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hhm
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at this
    rw [← ENNReal.rpow_natCast]
    simp only [Nat.cast_ofNat]
    rw [this, ofReal_integral_eq_lintegral_ofReal hh h0]
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with x hx
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt hx]
  have h2 : eLpNorm (fun x => Real.sqrt (h x)) 2 (volume.restrict A) ≤
      ENNReal.ofReal (Real.sqrt (∫ x in A, h x)) := by
    by_contra hlt
    push Not at hlt
    have := ENNReal.pow_lt_pow_left (by norm_num : (2 : ℕ) ≠ 0) hlt
    rw [hsq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)] at this
    have hI : 0 ≤ ∫ x in A, h x := integral_nonneg_of_ae h0
    rw [Real.sq_sqrt hI] at this
    exact lt_irrefl _ this
  exact h2

end IsotropicDrift.UpdateStage2

end
