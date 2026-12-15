/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.SubadditiveMatrix
import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
import IsotropicDrift.Frozen.CoarseGrainedMatrixSpec

/-! # Subadditivity for a finite tiling and the comparison (Section 10)

The pasted coefficient on the tiles has a coarse-grained matrix below the volume-weighted
average of the tile matrices. Together with the sensitivity comparison this bounds the parent
matrix by the weighted tile matrices plus the gluing error. -/

public section

open PDE Set MeasureTheory Matrix

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ} {ι : Type*} [Fintype ι]

private theorem quad_smul'' (v : Vec2 d) (t : ℝ) (A : Mat2 d) :
    v ⬝ᵥ (t • A) *ᵥ v = t * (v ⬝ᵥ A *ᵥ v) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem isCoarseGrainedMatrix_congr {U : Set (PDE.Vec d)} (hU : MeasurableSet U)
    {a c : PDE.Vec d → PDE.Mat d} (heq : EqOn a c U) {A : Mat2 d}
    (hA : IsCoarseGrainedMatrix U a A) : IsCoarseGrainedMatrix U c A := by
  refine ⟨hA.1, fun p q => ?_⟩
  have hE (X Y : PDE.Vec d → PDE.Vec d) : cgEnergy U a X Y = cgEnergy U c X Y := by
    unfold cgEnergy
    apply setAverage_congr_fun hU
    exact Filter.Eventually.of_forall fun x hx => by rw [heq hx]
  simpa only [← hE] using hA.2 p q

/-- The weights `|V_i| / |W|` of a tiling are nonnegative with sum at most one. -/
theorem tile_weights_le_one {W : Set (Vec d)} {V : ι → Set (Vec d)}
    (hVo : ∀ i, IsOpen (V i)) (hVW : ∀ i, V i ⊆ W)
    (hdisj : Pairwise (Function.onFun Disjoint V)) (hWb : Bornology.IsBounded W) :
    ∑ i, volume.real (V i) / volume.real W ≤ 1 := by
  rcases (ENNReal.toReal_nonneg : 0 ≤ volume.real W).eq_or_lt with h0 | hpos
  · have h : ∀ i, volume.real (V i) / volume.real W = 0 := fun i => by rw [show volume.real W = 0 from h0.symm, div_zero]
    rw [Finset.sum_eq_zero fun i _ => h i]
    exact zero_le_one
  have hmeas (i : ι) : MeasurableSet (V i) := (hVo i).measurableSet
  have hfin : volume W ≠ ⊤ := hWb.measure_lt_top.ne
  rw [← Finset.sum_div]
  refine (div_le_one hpos).mpr ?_
  have hsum : ∑ i, volume (V i) = volume (⋃ i, V i) := by
    rw [measure_iUnion hdisj hmeas, tsum_fintype]
  have hle : volume (⋃ i, V i) ≤ volume W := measure_mono (iUnion_subset hVW)
  have hfin' (i : ι) : volume (V i) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono (hVW i))
  calc ∑ i, volume.real (V i) = (∑ i, volume (V i)).toReal := by
        rw [ENNReal.toReal_sum fun i _ => hfin' i]; rfl
    _ ≤ volume.real W := by
        rw [hsum]
        exact ENNReal.toReal_mono hfin hle

/-- The parent matrix is bounded by the weighted tile matrices and the comparison error. -/
theorem parent_le_weighted_tiles {W : Set (Vec d)} {V : ι → Set (Vec d)}
    (hVo : ∀ i, IsOpen (V i)) (hVW : ∀ i, V i ⊆ W)
    (hdisj : Pairwise (Function.onFun Disjoint V)) (hfull : volume (W \ ⋃ i, V i) = 0)
    {a c : Vec d → Mat d} {ci : ι → Vec d → Mat d} (hEq : ∀ i, EqOn (ci i) c (V i))
    (hcc : IsCGData W c) {A A' B' : Mat2 d} {As : ι → Mat2 d}
    (hA : IsCoarseGrainedMatrix W a A) (hA' : IsCoarseGrainedMatrix W a A')
    (hB' : IsCoarseGrainedMatrix W c B')
    (hAs : ∀ i, IsCoarseGrainedMatrix (V i) (ci i) (As i)) {δ : ℝ} {σ : ℝ}
    (hcmp : ∀ v : Vec2 d, |v ⬝ᵥ (A' - B') *ᵥ v| ≤ δ * (v ⬝ᵥ bSigma σ *ᵥ v)) (v : Vec2 d) :
    v ⬝ᵥ A *ᵥ v ≤ ∑ i, (volume.real (V i) / volume.real W) * (v ⬝ᵥ As i *ᵥ v) +
      δ * (v ⬝ᵥ bSigma σ *ᵥ v) := by
  obtain ⟨hU, hUb, μ, M, hell⟩ := isCGData_iff_exists_ellipticOn.mp hcc
  have hAA : A = A' :=
    ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hA).unique
      ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hA')
  have hh := coarseGrained_le_sum_posSemidef (V := V) hU hUb hell hVo hVW hdisj hfull
    ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hB')
    (fun j => (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp
      (isCoarseGrainedMatrix_congr (hVo j).measurableSet (hEq j) (hAs j)))
  have hv := quadratic_of_posSemidef hh v
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, Matrix.sum_mulVec, dotProduct_sum] at hv
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at hv
  have hc := (le_abs_self _).trans (hcmp v)
  rw [sub_mulVec, dotProduct_sub] at hc
  subst hAA
  linarith only [hv, hc]

end IsotropicDrift.Construction
