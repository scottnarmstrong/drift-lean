/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.DisjointLp

/-!
# The estimate for one sweep generation

The disjointness of the solve balls and the collar identity give
the generation estimate (Section 8). The input norm is restricted
to the part of the component exposed before the generation.
-/

public section

open MeasureTheory Set
open scoped ENNReal Function

namespace IsotropicDrift.Foundations.SweepCore

open PDE IsotropicDrift.Construction

variable {d : ℕ}

private theorem sum_eq_of_mem_disjoint {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    {D : ι → Set (Vec d)} (hd : Pairwise (Disjoint on D)) {G : ι → Vec d → M}
    (hG : ∀ i x, x ∉ D i → G i x = 0) {i : ι} {x : Vec d} (hx : x ∈ D i) :
    (∑ j, G j x) = G i x := by
  classical
  apply Finset.sum_eq_single i
  · intro b _ hbi
    exact hG b x (fun h => Set.disjoint_left.mp (hd hbi) h hx)
  · simp

private theorem vecLpNorm_restrict_of_zero {p : ℝ≥0∞} {U V : Set (Vec d)}
    (hV : MeasurableSet V) {F : Vec d → Vec d}
    (hF : ∀ x ∉ V, F x = 0) :
    vecLpNorm p U F = vecLpNorm p (U ∩ V) F := by
  unfold vecLpNorm
  have he : V.indicator (fun x => vecEuclideanNorm (F x)) = fun x => vecEuclideanNorm (F x) := by
    funext x
    by_cases hx : x ∈ V
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hF x hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
  rw [← he, eLpNorm_indicator_eq_eLpNorm_restrict hV,
    eLpNorm_indicator_eq_eLpNorm_restrict hV, Measure.restrict_restrict hV, inter_comm V U,
    Measure.restrict_restrict hV, ← inter_assoc, inter_comm V U, inter_assoc, inter_self]

/-- Disjoint one-ball corrections give the one-generation estimate
of Section 8 on any sweep component containing those solve balls. -/
theorem sweep_generation_bound {ι : Type*} [Fintype ι] {p K : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) {W E : Set (Vec d)}
    {D B : ι → Set (Vec d)} (hD : ∀ i, MeasurableSet (D i))
    (hB : ∀ i, MeasurableSet (B i)) (hW : MeasurableSet W) (hE : MeasurableSet E)
    (hDdis : Pairwise (Disjoint on D)) (hDW : ∀ i, D i ⊆ W) (hBD : ∀ i, B i ⊆ D i)
    {η : ι → Vec d → ℝ} (hηm : ∀ i, Measurable (η i))
    (hη : ∀ i x, 0 ≤ η i x ∧ η i x ≤ 1)
    (hη₁ : ∀ i x, x ∈ B i → η i x = 1) (hη₀ : ∀ i x, x ∉ D i → η i x = 0)
    {F : Vec d → Vec d} {H w : ι → Vec d → Vec d}
    (hFw : AEMeasurable F (volume.restrict W))
    (hw : ∀ i, AEMeasurable (w i) volume)
    (hH₀ : ∀ i x, x ∉ D i → H i x = 0) (hw₀ : ∀ i x, x ∉ D i → w i x = 0)
    (hlocal : ∀ i x, x ∈ D i → x ∈ E →
      F x - H i x = (1 - η i x) • F x - w i x)
    (hn : ∀ i, vecLpNorm p (D i) (w i) ≤
      K * vecLpNorm p (D i ∩ (E \ ⋃ j, B j)) F) :
    vecLpNorm p (W ∩ E) (fun x => F x - ∑ i, H i x) ≤
      (1 + K) * vecLpNorm p (W ∩ (E \ ⋃ j, B j)) F := by
  classical
  let P := E \ ⋃ j, B j
  let V := W ∩ E
  let S := W ∩ P
  let T : Vec d → Vec d := fun x => ∑ i, w i x
  let a : Vec d → ℝ := fun x => 1 - ∑ i, η i x
  let A : Vec d → Vec d := fun x => a x • F x
  have hV : V ⊆ W := inter_subset_left
  have hP : MeasurableSet P := hE.diff (MeasurableSet.iUnion hB)
  have hFm := hFw.mono_measure (Measure.restrict_mono_set volume hV)
  have hTm : AEMeasurable T volume :=
    Finset.aemeasurable_fun_sum _ (fun i _ => hw i)
  have hTV : AEMeasurable T (volume.restrict V) :=
    hTm.mono_measure Measure.restrict_le_self
  have hAm : AEMeasurable A (volume.restrict V) :=
    (measurable_const.sub (Finset.measurable_fun_sum _ (fun i _ => hηm i))).aemeasurable.smul hFm
  have heq : EqOn (fun x => F x - ∑ i, H i x) (fun x => A x + -T x) V := by
    intro x hx
    by_cases h : ∃ i, x ∈ D i
    · obtain ⟨i, hi⟩ := h
      dsimp only [A, a, T]
      rw [sum_eq_of_mem_disjoint hDdis hH₀ hi, sum_eq_of_mem_disjoint hDdis hη₀ hi,
        sum_eq_of_mem_disjoint hDdis hw₀ hi]
      exact hlocal i x hi hx.2
    · have hn i : x ∉ D i := fun hx => h ⟨i, hx⟩
      simp only [A, a, T, hH₀ _ _ (hn _), hη₀ _ _ (hn _), hw₀ _ _ (hn _),
        Finset.sum_const_zero, sub_zero, one_smul, neg_zero, add_zero]
  have hAmask : ∀ x ∈ E, ‖vecEuclideanNorm (A x)‖ ≤
      ‖vecEuclideanNorm (P.indicator F x)‖ := by
    intro x hx
    have ha : 0 ≤ a x ∧ a x ≤ 1 := by
      by_cases h : ∃ i, x ∈ D i
      · obtain ⟨i, hi⟩ := h
        simp only [a, sum_eq_of_mem_disjoint hDdis hη₀ hi, sub_nonneg]
        exact ⟨(hη i x).2, sub_le_self _ (hη i x).1⟩
      · simp only [a, hη₀ _ _ (fun hi => h ⟨_, hi⟩), Finset.sum_const_zero, sub_zero,
          zero_le_one, le_refl, and_self]
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _),
      Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), show A x = a x • F x from rfl,
      vecEuclideanNorm_smul, abs_of_nonneg ha.1]
    by_cases hxP : x ∈ P
    · rw [indicator_of_mem hxP]
      exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) ha.2
    · have hxB : x ∈ ⋃ i, B i := by
        by_contra hn
        exact hxP ⟨hx, hn⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxB
      rw [indicator_of_notMem hxP, show a x = 0 by
        simp only [a, sum_eq_of_mem_disjoint hDdis hη₀ (hBD i hi), hη₁ i x hi, sub_self],
        zero_mul]
      exact vecEuclideanNorm_nonneg _
  have hAs : vecLpNorm p V A ≤ vecLpNorm p S F := by
    have hn : vecLpNorm p V A ≤ vecLpNorm p V (P.indicator F) := by
      apply eLpNorm_mono_ae (measurable_vecEuclideanNorm.comp_aemeasurable hAm).aestronglyMeasurable
      have hE' := ae_restrict_mem (μ := volume.restrict W) hE
      rw [Measure.restrict_restrict hE, inter_comm] at hE'
      exact hE'.mono hAmask
    have he : (fun x => vecEuclideanNorm (P.indicator F x)) =
        P.indicator (fun x => vecEuclideanNorm (F x)) := by
      funext x
      by_cases hx : x ∈ P
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    unfold vecLpNorm at hn ⊢
    rw [he, eLpNorm_indicator_eq_eLpNorm_restrict hP, Measure.restrict_restrict hP] at hn
    have hEq : P ∩ V = S := by
      ext x
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.1⟩⟩
    rwa [hEq] at hn
  have hTs : vecLpNorm p V T ≤ K * vecLpNorm p S F := by
    have hT₀ : ∀ x ∉ ⋃ i, D i, T x = 0 := by
      intro x hx
      exact Finset.sum_eq_zero (fun i _ => hw₀ i x (fun h => hx (mem_iUnion.mpr ⟨i, h⟩)))
    rw [vecLpNorm_restrict_of_zero (MeasurableSet.iUnion hD) hT₀]
    refine (vecLpNorm_mono_domain inter_subset_right T).trans ?_
    have hVs : (⋃ i, D i ∩ P) ⊆ S := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hDW i hi.1, hi.2⟩
    have hdm : AEMeasurable F (volume.restrict (⋃ i, D i ∩ P)) :=
      hFw.mono_measure (Measure.restrict_mono_set _ (hVs.trans inter_subset_left))
    have hloc i : vecLpNorm p (D i) T ≤ K * vecLpNorm p (D i ∩ P) F := by
      have he' : vecLpNorm p (D i) T = vecLpNorm p (D i) (w i) := by
        unfold vecLpNorm
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem (hD i)] with x hx
        exact congrArg vecEuclideanNorm (sum_eq_of_mem_disjoint hDdis hw₀ hx)
      rw [he']
      exact hn i
    exact (vecLpNorm_iUnion_le (zero_lt_one.trans_le hp) hpt hD (fun i => (hD i).inter hP)
      hDdis (fun i j hij => (hDdis hij).mono inter_subset_left inter_subset_left)
      hdm (hTm.mono_measure Measure.restrict_le_self) hloc).trans
        (mul_le_mul_right (vecLpNorm_mono_domain hVs F) _)
  have he' : vecLpNorm p V (fun x => F x - ∑ i, H i x) =
      vecLpNorm p V (fun x => A x + -T x) := by
    unfold vecLpNorm
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (hW.inter hE)] with x hx
    exact congrArg vecEuclideanNorm (heq hx)
  have hneg : vecLpNorm p V (-T) = vecLpNorm p V T := by
    unfold vecLpNorm
    simp only [Pi.neg_apply, vecEuclideanNorm_neg]
  rw [he', add_mul, one_mul]
  exact (vecLpNorm_add_le hp hAm hTV.neg).trans (by rw [hneg]; exact add_le_add hAs hTs)

end IsotropicDrift.Foundations.SweepCore
