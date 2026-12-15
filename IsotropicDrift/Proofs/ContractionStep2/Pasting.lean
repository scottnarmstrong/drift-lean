/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
import IsotropicDrift.Foundations.CoarseGrainedBridge.Basic
import IsotropicDrift.Foundations.CoarseGrainedMore.SubadditiveMatrix
import IsotropicDrift.Foundations.CoarseGrainedMore.SwapInversion
import IsotropicDrift.Foundations.Deficit.ZeroExtension
import Mathlib.Topology.Metrizable.Basic

/-! # The piecewise coefficient on a finite tiling (Section 10) -/

public section

open PDE Matrix Set MeasureTheory

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ} {ι : Type*} [Fintype ι]
variable {W : Set (Vec d)} {Q : ι → Set (Vec d)}

/-- The coefficient given by the child fields on their respective interiors is
admissible on the parent. The interfaces are a null set. -/
theorem isCGData_sum_indicator_of_tiling [Nonempty ι]
    (hW : IsOpen W) (hWb : Bornology.IsBounded W) (hsub : ∀ i, Q i ⊆ W)
    (hdisj : Pairwise (Function.onFun Disjoint Q))
    (hfull : volume (W \ ⋃ i, Q i) = 0)
    (c : ι → Vec d → Mat d) (hc : ∀ i, IsCGData (Q i) (c i)) :
    IsCGData W (fun x => ∑ i, (Q i).indicator (c i) x) := by
  classical
  let a := fun x => ∑ i, (Q i).indicator (c i) x
  have he (i : ι) : a =ᵐ[volume.restrict (Q i)] c i := by
    filter_upwards [ae_restrict_mem (μ := volume) (hc i).1.measurableSet] with x hx
    exact glued_apply_of_mem hdisj c hx
  have hμ : volume.restrict W = volume.restrict (⋃ i, Q i) := by
    apply Measure.restrict_congr_set
    exact (ae_eq_set.2 ⟨by rw [sdiff_eq_empty.mpr (iUnion_subset hsub), measure_empty],
      hfull⟩).symm
  have hm (i : ι) : AEStronglyMeasurable a (volume.restrict (Q i)) :=
    (hc i).2.2.1.congr (he i).symm
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hma : AEStronglyMeasurable a (volume.restrict W) := hμ ▸ AEStronglyMeasurable.iUnion hm
  choose μ M he' using fun i => (isCGData_iff_exists_ellipticOn.mp (hc i)).2.2
  let μ₀ := Finset.univ.inf' Finset.univ_nonempty μ
  let M₀ := Finset.univ.sup' Finset.univ_nonempty M
  have hpos : 0 < μ₀ := by
    dsimp only [μ₀]
    exact (Finset.lt_inf'_iff _).mpr fun i _ => (he' i).pos
  refine ⟨hW, hWb, hma, ⟨M₀, ?_⟩, μ₀, hpos, ?_⟩
  · rw [hμ, ae_restrict_iUnion_iff]
    intro i
    filter_upwards [he i, (he' i).bound] with x hx hb
    intro v
    change vecEuclideanNorm (matVecMul (a x) v) ≤ _
    rw [hx]
    exact (hb v).trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' M (Finset.mem_univ _)) (vecEuclideanNorm_nonneg _))
  · rw [hμ, ae_restrict_iUnion_iff]
    intro i
    filter_upwards [he i, (he' i).elliptic] with x hx hb
    intro v
    change _ ≤ vecDot v (matVecMul (symmPart (a x)) v)
    rw [hx]
    exact (mul_le_mul_of_nonneg_right
      (Finset.inf'_le μ (Finset.mem_univ _)) (vecNormSq_nonneg _)).trans (hb v)

/-- Subadditivity on a finite tiling in Loewner form, with the piecewise
coefficient on the parent and the original coefficients on the interiors. -/
theorem loewnerLE_of_tiled_coefficients
    (hsub : ∀ i, Q i ⊆ W) (hdisj : Pairwise (Function.onFun Disjoint Q))
    (hfull : volume (W \ ⋃ i, Q i) = 0)
    (c : ι → Vec d → Mat d) (A : ι → Mat2 d) (B : Mat2 d)
    (hc : ∀ i, IsCGData (Q i) (c i))
    (hdata : IsCGData W (fun x => ∑ i, (Q i).indicator (c i) x))
    (hA : ∀ i, IsCoarseGrainedMatrix (Q i) (c i) (A i))
    (hB : IsCoarseGrainedMatrix W (fun x => ∑ i, (Q i).indicator (c i) x) B) :
    LoewnerLE B (∑ i, (volume.real (Q i) / volume.real W) • A i) := by
  let a := fun x => ∑ i, (Q i).indicator (c i) x
  have hAi (i : ι) : IsCoarseGrainedMatrix (Q i) a (A i) := by
    refine ⟨(hA i).1, fun p q => ?_⟩
    have hE (X Y : Vec d → Vec d) : cgEnergy (Q i) a X Y = cgEnergy (Q i) (c i) X Y := by
      unfold cgEnergy
      apply setAverage_congr_fun (hc i).1.measurableSet
      exact Filter.Eventually.of_forall fun x hx => by
        rw [show a x = c i x from glued_apply_of_mem hdisj c hx]
    simpa only [hE] using (hA i).2 p q
  obtain ⟨hW, hWb, _, _, hEll⟩ := isCGData_iff_exists_ellipticOn.mp hdata
  have h := coarseGrained_le_sum_posSemidef (V := Q) hW hWb hEll
    (fun i => (hc i).1) hsub hdisj hfull
    ((isCoarseGrainedMatrix_iff_isCoarseGrained _).mp hB)
    (fun i => (isCoarseGrainedMatrix_iff_isCoarseGrained _).mp (hAi i))
  intro v
  have hv := quadratic_of_posSemidef h v
  rwa [sub_mulVec, dotProduct_sub, sub_nonneg] at hv

end IsotropicDrift.Construction
