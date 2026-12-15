/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import PDEFoundation.Ambient.EuclideanNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import IsotropicDrift.Frozen.Defs.Cube
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Uniqueness of the `L^{2d}_loc` limit and measurability of the Euclidean norm

Two `L^{2d}_loc` limits of the same sequence of measurable fields agree almost everywhere
(the uniqueness half of `exists_driftLimit`, reproved here for the universe transfer).
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace IsotropicDrift.UniverseTransfer

variable {d : ℕ}

/-- The Euclidean norm is a continuous, hence measurable, function. -/
theorem measurable_vecEuclideanNorm : Measurable (PDE.vecEuclideanNorm : PDE.Vec d → ℝ) := by
  refine Continuous.measurable ?_
  unfold PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot
  fun_prop

private theorem iUnion_cube_nat : (⋃ n : ℕ, cube (0 : PDE.Vec d) (n : ℝ)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ∑ i, |x i| + 1)
  refine Set.mem_iUnion.2 ⟨n, ?_⟩
  intro i _
  have hi : |x i| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h1 := abs_lt.1 (show |x i| < n / 2 by linarith)
  simp only [Pi.zero_apply, zero_sub, zero_add, Set.mem_Ioo]
  constructor <;> linarith [h1.1, h1.2]

/-- Two `L^{2d}_loc` limits of the same measurable sequence agree almost everywhere. -/
theorem ae_eq_of_drift_limits (hd : 1 ≤ d) (u : ℕ → PDE.Vec d → PDE.Vec d)
    {v w : PDE.Vec d → PDE.Vec d}
    (hv : AEStronglyMeasurable v volume) (hw : AEStronglyMeasurable w volume)
    (hlv : ∀ R : ℝ, Tendsto (fun m => eLpNorm (fun x => PDE.vecEuclideanNorm (u m x - v x))
      (2 * d : ℕ) (volume.restrict (cube 0 R))) atTop (𝓝 0))
    (hlw : ∀ R : ℝ, Tendsto (fun m => eLpNorm (fun x => PDE.vecEuclideanNorm (u m x - w x))
      (2 * d : ℕ) (volume.restrict (cube 0 R))) atTop (𝓝 0)) :
    v =ᵐ[volume] w := by
  have hp1 : (1 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
    have : (1 : ℕ) ≤ 2 * d := by omega
    exact_mod_cast this
  have hp0 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have key : ∀ R : ℝ, ∀ᵐ x ∂(volume.restrict (cube (0 : PDE.Vec d) R)), v x = w x := by
    intro R
    set μ : Measure (PDE.Vec d) := volume.restrict (cube 0 R)
    have hvw : AEStronglyMeasurable (fun x => PDE.vecEuclideanNorm (v x - w x)) μ :=
      ((measurable_vecEuclideanNorm.comp_aemeasurable
        (hv.aemeasurable.sub hw.aemeasurable)).aestronglyMeasurable).mono_measure
          Measure.restrict_le_self
    have hle : ∀ m, eLpNorm (fun x => PDE.vecEuclideanNorm (v x - w x)) (2 * d : ℕ) μ ≤
        eLpNorm (fun x => PDE.vecEuclideanNorm (u m x - v x)) (2 * d : ℕ) μ +
          eLpNorm (fun x => PDE.vecEuclideanNorm (u m x - w x)) (2 * d : ℕ) μ := by
      intro m
      refine le_trans (eLpNorm_mono_ae (g := fun x => PDE.vecEuclideanNorm (u m x - v x) +
        PDE.vecEuclideanNorm (u m x - w x)) hvw (Filter.Eventually.of_forall fun x => ?_)) ?_
      · have h2 : v x - w x = (u m x - w x) + -(u m x - v x) := by abel
        rw [Real.norm_of_nonneg (PDE.vecEuclideanNorm_nonneg _),
          Real.norm_of_nonneg (add_nonneg (PDE.vecEuclideanNorm_nonneg _)
            (PDE.vecEuclideanNorm_nonneg _))]
        rw [h2, add_comm]
        refine (PDE.vecEuclideanNorm_add_le _ _).trans ?_
        rw [PDE.vecEuclideanNorm_neg]
      · exact eLpNorm_add_le hp1
    have hlim : Tendsto (fun m => eLpNorm (fun x => PDE.vecEuclideanNorm (u m x - v x))
        (2 * d : ℕ) μ + eLpNorm (fun x => PDE.vecEuclideanNorm (u m x - w x))
        (2 * d : ℕ) μ) atTop (𝓝 (0 + 0)) := (hlv R).add (hlw R)
    rw [add_zero] at hlim
    have h0 : eLpNorm (fun x => PDE.vecEuclideanNorm (v x - w x)) (2 * d : ℕ) μ ≤ 0 :=
      ge_of_tendsto' hlim hle
    have h0' : eLpNorm (fun x => PDE.vecEuclideanNorm (v x - w x)) (2 * d : ℕ) μ = 0 :=
      le_antisymm h0 bot_le
    have := (eLpNorm_eq_zero_iff hp0).1 h0'
    filter_upwards [this] with x hx
    have hx' : PDE.vecEuclideanNorm (v x - w x) = 0 := hx
    exact sub_eq_zero.1 (PDE.vecEuclideanNorm_eq_zero_iff.1 hx')
  have hall : ∀ᵐ x ∂(volume.restrict (⋃ n : ℕ, cube (0 : PDE.Vec d) (n : ℝ))), v x = w x :=
    ae_restrict_iUnion_iff _ _ |>.2 fun n => key n
  rwa [iUnion_cube_nat, Measure.restrict_univ] at hall

end IsotropicDrift.UniverseTransfer

end
