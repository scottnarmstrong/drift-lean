/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateBounds.VolumeNorm
import IsotropicDrift.Foundations.PatchB.Basics

/-!
# Norm tools for Stage 3

* `stage3_vecMemLp_of_isW10pIn`: the gradient of a `W^{1,2}_0` datum is in `L²`.
* `stage3_vecLpNorm_split`: the `L²(U)` norm of a field that equals `F` on `D ⊆ U` and `G` on
  `U ∖ D` is at most the sum of the two norms.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- The gradient datum of `IsW10pIn 2` is in `L²`. -/
theorem stage3_vecMemLp_of_isW10pIn {S : Set (Vec d)} {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (h : IsW10pIn 2 S f Df) : VecMemLp 2 S Df := by
  obtain ⟨u, -, -, h2⟩ := h
  exact fun i => (u.gradMemLp i).ae_eq (h2.mono fun x hx => by rw [hx])

/-- The squared norm of an `L²` field is integrable. -/
theorem stage3_integrableOn_vecNormSq {S : Set (Vec d)} {G : Vec d → Vec d}
    (hG : VecMemLp 2 S G) : IntegrableOn (fun x => vecNormSq (G x)) S := by
  simp only [vecNormSq_eq_sum_sq]
  exact integrable_finsetSum _ fun i _ => (hG i).integrable_sq

/-- Splitting the `L²` norm over `D ⊆ U` and `U ∖ D`. -/
theorem stage3_vecLpNorm_split {U D : Set (Vec d)} (hU : MeasurableSet U) (hD : MeasurableSet D)
    (hDU : D ⊆ U) {Dv F G : Vec d → Vec d} (hDv : VecMemLp 2 U Dv)
    (h1 : ∀ x ∈ D, Dv x = F x) (h2 : ∀ x ∈ U \ D, Dv x = G x) :
    vecLpNorm 2 U Dv ≤ vecLpNorm 2 D F + vecLpNorm 2 (U \ D) G := by
  have hUD : MeasurableSet (U \ D) := hU.diff hD
  set g1 : Vec d → ℝ := D.indicator (fun x => vecEuclideanNorm (F x)) with hg1
  set g2 : Vec d → ℝ := (U \ D).indicator (fun x => vecEuclideanNorm (G x)) with hg2
  unfold vecLpNorm
  calc eLpNorm (fun x => vecEuclideanNorm (Dv x)) 2 (volume.restrict U)
      ≤ eLpNorm (g1 + g2) 2 (volume.restrict U) := by
        refine eLpNorm_mono_ae_real (aesm_vecEuclideanNorm_of_memLp hDv)
          (ae_restrict_of_forall_mem hU fun x hx => ?_)
        rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
        by_cases hxD : x ∈ D
        · have hxn : x ∉ U \ D := fun h => h.2 hxD
          simp only [Pi.add_apply, hg1, hg2, indicator_of_mem hxD, indicator_of_notMem hxn,
            add_zero, h1 x hxD, le_refl]
        · have hxm : x ∈ U \ D := ⟨hx, hxD⟩
          simp only [Pi.add_apply, hg1, hg2, indicator_of_notMem hxD, indicator_of_mem hxm,
            zero_add, h2 x hxm, le_refl]
    _ ≤ eLpNorm g1 2 (volume.restrict U) + eLpNorm g2 2 (volume.restrict U) :=
        eLpNorm_add_le (by norm_num)
    _ = _ := by
        rw [hg1, hg2, eLpNorm_indicator_eq_eLpNorm_restrict hD,
          eLpNorm_indicator_eq_eLpNorm_restrict hUD, Measure.restrict_restrict hD,
          Measure.restrict_restrict hUD, inter_eq_left.mpr hDU, inter_eq_left.mpr sdiff_subset]

end IsotropicDrift.UpdateStage3
