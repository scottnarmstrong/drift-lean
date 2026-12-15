/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Sums of fields with disjoint supports within each generation

The counting step of Section 11: the annuli `A_j⁺` of one generation are disjoint, so the
`L^p` norm of the sum of the terms of one generation is controlled by one norm on their union; the
generations are then added.
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE

variable {d : ℕ} {ι : Type*}

private theorem eLpNorm_sum_disjoint_le {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ⊤)
    (J : Finset ι) (S : ι → Set (Vec d)) (hS : ∀ j ∈ J, MeasurableSet (S j))
    (hdis : Set.PairwiseDisjoint (↑J) S) (f : ι → Vec d → ℝ)
    (hf : ∀ j ∈ J, AEStronglyMeasurable (f j) volume)
    (hsupp : ∀ j ∈ J, ∀ᵐ x ∂volume, x ∉ S j → f j x = 0)
    (W : Set (Vec d)) (hSW : ∀ j ∈ J, S j ⊆ W) (G : Vec d → ℝ)
    (hG : AEStronglyMeasurable G (volume.restrict W)) (M : ℝ≥0∞)
    (hbound : ∀ j ∈ J, eLpNorm (f j) q volume ≤ M * eLpNorm G q (volume.restrict (S j))) :
    eLpNorm (fun x => ∑ j ∈ J, f j x) q volume ≤ M * eLpNorm G q (volume.restrict W) := by
  classical
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hsum : AEStronglyMeasurable (fun x => ∑ j ∈ J, f j x) volume :=
    Finset.aestronglyMeasurable_fun_sum J hf
  have hGS : ∀ j ∈ J, AEStronglyMeasurable G (volume.restrict (S j)) := fun j hj =>
    hG.mono_measure (Measure.restrict_mono_set _ (hSW j hj))
  have hpow : ∀ (μ : Measure (Vec d)) (g : Vec d → ℝ), AEStronglyMeasurable g μ →
      eLpNorm g q μ ^ q.toReal = ∫⁻ x, ‖g x‖ₑ ^ q.toReal ∂μ := by
    intro μ g hg
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hg, one_div,
      ENNReal.rpow_inv_rpow hr.ne']
  have hpt : ∀ᵐ x ∂volume, ‖∑ j ∈ J, f j x‖ₑ ^ q.toReal = ∑ j ∈ J, ‖f j x‖ₑ ^ q.toReal := by
    have hall : ∀ᵐ x ∂volume, ∀ j ∈ J, x ∉ S j → f j x = 0 :=
      (ae_ball_iff J.countable_toSet).mpr hsupp
    filter_upwards [hall] with x hx
    by_cases h : ∃ j ∈ J, x ∈ S j
    · obtain ⟨j, hj, hxj⟩ := h
      have h0 : ∀ i ∈ J, i ≠ j → f i x = 0 := fun i hi hij =>
        hx i hi fun hxi => Set.disjoint_left.mp (hdis hi hj hij) hxi hxj
      rw [Finset.sum_eq_single_of_mem j hj h0,
        Finset.sum_eq_single_of_mem j hj fun i hi hij => by
          rw [h0 i hi hij, enorm_zero, ENNReal.zero_rpow_of_pos hr]]
    · have h0 : ∀ i ∈ J, f i x = 0 := fun i hi => hx i hi fun hxi => h ⟨i, hi, hxi⟩
      rw [Finset.sum_eq_zero h0, enorm_zero, ENNReal.zero_rpow_of_pos hr]
      refine (Finset.sum_eq_zero fun i hi => ?_).symm
      rw [h0 i hi, enorm_zero, ENNReal.zero_rpow_of_pos hr]
  rw [← ENNReal.rpow_le_rpow_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le, hpow _ _ hsum,
    hpow _ _ hG, lintegral_congr_ae hpt,
    lintegral_finsetSum' _ fun j hj => ((hf j hj).enorm.pow_const _)]
  calc ∑ j ∈ J, ∫⁻ x, ‖f j x‖ₑ ^ q.toReal
      ≤ ∑ j ∈ J, M ^ q.toReal * ∫⁻ x in S j, ‖G x‖ₑ ^ q.toReal := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← hpow _ _ (hf j hj), ← hpow _ _ (hGS j hj),
          ← ENNReal.mul_rpow_of_nonneg _ _ hr.le]
        exact ENNReal.rpow_le_rpow (hbound j hj) hr.le
    _ = M ^ q.toReal * ∫⁻ x in ⋃ j ∈ J, S j, ‖G x‖ₑ ^ q.toReal := by
        rw [← Finset.mul_sum, lintegral_biUnion_finset hdis hS]
    _ ≤ M ^ q.toReal * ∫⁻ x in W, ‖G x‖ₑ ^ q.toReal :=
        mul_le_mul_right (lintegral_mono_set (iUnion₂_subset hSW)) _

/-- **Disjointness within a generation** (Section 11). If the fields `h_j` are supported in
sets `S_j ⊆ W` that are pairwise disjoint for equal generation `k_j ∈ Γ`, and
`‖h_j‖ ≤ M ‖G‖_{L^q(S_j)}`, then `‖Σ_j h_j‖ ≤ |Γ| M ‖G‖_{L^q(W)}`. -/
theorem patch_sum_generations_le {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤)
    (J : Finset ι) (gen : ι → ℕ) (Γ : Finset ℕ) (hgen : ∀ j ∈ J, gen j ∈ Γ)
    (S : ι → Set (Vec d)) (hS : ∀ j ∈ J, MeasurableSet (S j))
    (hdis : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → gen i = gen j → Disjoint (S i) (S j))
    (h : ι → Vec d → Vec d) (hm : ∀ j ∈ J, AEStronglyMeasurable (h j) volume)
    (hsupp : ∀ j ∈ J, ∀ᵐ x ∂volume, x ∉ S j → h j x = 0)
    (W : Set (Vec d)) (hSW : ∀ j ∈ J, S j ⊆ W) (G : Vec d → ℝ)
    (hG : AEStronglyMeasurable G (volume.restrict W)) (M : ℝ≥0∞)
    (hbound : ∀ j ∈ J, vecLpNorm q univ (h j) ≤ M * eLpNorm G q (volume.restrict (S j))) :
    vecLpNorm q univ (fun x => ∑ j ∈ J, h j x) ≤
      (Γ.card : ℝ≥0∞) * (M * eLpNorm G q (volume.restrict W)) := by
  classical
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  let f (j : ι) (x : Vec d) : ℝ := vecEuclideanNorm (h j x)
  have hf : ∀ j ∈ J, AEStronglyMeasurable (f j) volume := fun j hj =>
    continuous_vecEuclideanNorm.comp_aestronglyMeasurable (hm j hj)
  let T (k : ℕ) (x : Vec d) : ℝ := ∑ j ∈ J.filter (fun j => gen j = k), f j x
  have hT : ∀ k, AEStronglyMeasurable (T k) volume := fun k =>
    Finset.aestronglyMeasurable_fun_sum _ fun j hj => hf j (Finset.mem_filter.mp hj).1
  have hTk : ∀ k ∈ Γ, eLpNorm (T k) q volume ≤ M * eLpNorm G q (volume.restrict W) := by
    intro k _
    refine eLpNorm_sum_disjoint_le hq0 hqt _ S
      (fun j hj => hS j (Finset.mem_filter.mp hj).1) ?_ f
      (fun j hj => hf j (Finset.mem_filter.mp hj).1) ?_ W
      (fun j hj => hSW j (Finset.mem_filter.mp hj).1) G hG M ?_
    · intro i hi j hj hij
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      exact hdis i hi1 j hj1 hij (hi2.trans hj2.symm)
    · intro j hj
      filter_upwards [hsupp j (Finset.mem_filter.mp hj).1] with x hx hxS
      exact vecEuclideanNorm_eq_zero_iff.mpr (hx hxS)
    · intro j hj
      have := hbound j (Finset.mem_filter.mp hj).1
      rwa [vecLpNorm, Measure.restrict_univ] at this
  have hsplit : ∀ x, ∑ j ∈ J, f j x = ∑ k ∈ Γ, T k x := fun x =>
    (Finset.sum_fiberwise_of_maps_to hgen (fun j => f j x)).symm
  have hnorm : vecLpNorm q univ (fun x => ∑ j ∈ J, h j x) ≤
      eLpNorm (∑ k ∈ Γ, T k) q volume := by
    rw [vecLpNorm, Measure.restrict_univ]
    refine eLpNorm_mono_ae_real (continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum J hm)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Finset.sum_apply, ← hsplit x]
    exact Finset.le_sum_of_subadditive (fun v : Vec d => vecEuclideanNorm v)
      (vecEuclideanNorm_eq_zero_iff.mpr rfl).le (fun u v => vecEuclideanNorm_add_le u v)
      J (fun j => h j x)
  refine hnorm.trans ((eLpNorm_sum_le hq).trans ((Finset.sum_le_sum hTk).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]

end IsotropicDrift.Foundations.PatchBounds
