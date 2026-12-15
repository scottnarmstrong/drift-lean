/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.OrthantShell
public import IsotropicDrift.Foundations.Gluing.LevelInterface
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sign chambers of the straightened crescent

Section 4 of an earlier version, proof step `e.annular.8`. Coordinate sign
changes preserve the radial annulus, its measure and the gradient pairing.
The chambers cut out by the parent coordinates partition the annulus
away from the coordinate walls.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open Poincare

variable {d : ℕ}

/-- Reflect precisely the coordinates in the given subset. -/
@[expose] def coordinateReflection (s : Finset (Fin d)) : Vec d ≃L[ℝ] Vec d :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if i ∈ s then (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) else ContinuousLinearEquiv.refl ℝ ℝ

/-- The reflection is a coordinatewise sign change. -/
theorem coordinateReflection_apply (s : Finset (Fin d)) (x : Vec d) (i : Fin d) :
    coordinateReflection s x i = if i ∈ s then -x i else x i := by
  simp only [coordinateReflection, ContinuousLinearEquiv.piCongrRight_apply]
  split <;> rfl

/-- Applying the same sign change twice is the identity. -/
theorem coordinateReflection_involutive (s : Finset (Fin d)) :
    Function.Involutive (coordinateReflection s) := by
  intro x
  funext i
  by_cases hi : i ∈ s <;> simp only [coordinateReflection_apply, hi, ite_true, ite_false, neg_neg]

/-- Reflecting both factors preserves the Euclidean scalar product. -/
theorem vecDot_coordinateReflection (s : Finset (Fin d)) (x y : Vec d) :
    vecDot (coordinateReflection s x) (coordinateReflection s y) = vecDot x y := by
  unfold vecDot
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;>
    simp only [coordinateReflection_apply, hi, ite_true, ite_false, neg_mul_neg]

/-- Coordinate reflections preserve Euclidean length. -/
theorem vecEuclideanNorm_coordinateReflection (s : Finset (Fin d)) (x : Vec d) :
    vecEuclideanNorm (coordinateReflection s x) = vecEuclideanNorm x := by
  simp only [vecEuclideanNorm, vecNormSq, vecDot_coordinateReflection]

/-- A coordinate reflection preserves ambient Lebesgue measure. -/
theorem measurePreserving_coordinateReflection (s : Finset (Fin d)) :
    MeasurePreserving (coordinateReflection s) := by
  let f (i : Fin d) (t : ℝ) : ℝ := if i ∈ s then -t else t
  have hf (i : Fin d) : MeasurePreserving (f i) := by
    by_cases hi : i ∈ s
    · simpa only [f, hi, ite_true] using (Measure.measurePreserving_neg (volume : Measure ℝ))
    · have he : f i = id := funext fun t => ite_eq_right hi
      rw [he]
      exact MeasurePreserving.id _
  convert volume_preserving_pi hf using 1
  funext x i
  exact coordinateReflection_apply s x i

/-- The sign chamber obtained by reflecting the positive parent orthant. -/
@[expose] def signChamber (I s : Finset (Fin d)) (q : ℝ) : Set (Vec d) :=
  coordinateReflection s ⁻¹' orthantShell I q

/-- The chamber sign constraints are imposed exactly on the parent rows. -/
theorem mem_signChamber_iff (I s : Finset (Fin d)) (q : ℝ) (x : Vec d) :
    x ∈ signChamber I s q ↔ x ∈ roundAnnulus 0 1 q ∧
      ∀ i ∈ I, if i ∈ s then x i < 0 else 0 < x i := by
  change coordinateReflection s x ∈ orthantShell I q ↔ _
  have hrad : coordinateReflection s x ∈ roundAnnulus 0 1 q ↔ x ∈ roundAnnulus 0 1 q := by
    change (vecNormSq (coordinateReflection s x - 0) < q ^ 2 ∧
        ¬ vecNormSq (coordinateReflection s x - 0) ≤ (1 : ℝ) ^ 2) ↔
      (vecNormSq (x - 0) < q ^ 2 ∧ ¬ vecNormSq (x - 0) ≤ (1 : ℝ) ^ 2)
    simp only [sub_zero, vecNormSq, vecDot_coordinateReflection]
  simp only [orthantShell, positiveOrthant, mem_inter_iff, mem_ofPred_eq, hrad]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h i hi
    specialize h i hi
    by_cases hsi : i ∈ s
    · simpa only [coordinateReflection_apply, hsi, ite_true, neg_pos] using h
    · simpa only [coordinateReflection_apply, hsi, ite_false] using h
  · intro h i hi
    specialize h i hi
    by_cases hsi : i ∈ s
    · simpa only [coordinateReflection_apply, hsi, ite_true, neg_pos] using h
    · simpa only [coordinateReflection_apply, hsi, ite_false] using h

/-- Distinct choices of wall signs give disjoint open chambers. -/
theorem disjoint_signChamber_of_ne {I s t : Finset (Fin d)} (hs : s ⊆ I) (ht : t ⊆ I)
    (hne : s ≠ t) (q : ℝ) : Disjoint (signChamber I s q) (signChamber I t q) := by
  rw [Set.disjoint_left]
  intro x hxs hxt
  have Hs := ((mem_signChamber_iff I s q x).mp hxs).2
  have Ht := ((mem_signChamber_iff I t q x).mp hxt).2
  apply hne
  ext i
  constructor
  · intro hi
    by_contra hj
    exact (not_lt_of_ge (le_of_lt (by simpa only [hi, ite_true] using Hs i (hs hi))))
      (by simpa only [hj, ite_false] using Ht i (hs hi))
  · intro hi
    by_contra hj
    exact (not_lt_of_ge (le_of_lt (by simpa only [hi, ite_true] using Ht i (ht hi))))
      (by simpa only [hj, ite_false] using Hs i (ht hi))

/-- The complement of the sign chambers in the full round shell has zero
volume. This is independent of the number of incident parents. -/
theorem volume_roundAnnulus_sdiff_signChambers (I : Finset (Fin d)) (q : ℝ) :
    volume (roundAnnulus (0 : Vec d) 1 q \ ⋃ s ∈ I.powerset, signChamber I s q) = 0 := by
  have hsub : roundAnnulus (0 : Vec d) 1 q \ (⋃ s ∈ I.powerset, signChamber I s q) ⊆
      ⋃ i : Fin d, {x : Vec d | x i = 0} := by
    intro x hx
    by_contra hx'
    have hx0 (i : Fin d) : x i ≠ 0 := fun h => hx' (mem_iUnion.mpr ⟨i, h⟩)
    let s := I.filter fun i => x i < 0
    have hs : s ∈ I.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    apply hx.2
    refine mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hs, (mem_signChamber_iff I s q x).mpr ⟨hx.1, ?_⟩⟩⟩
    intro i hi
    change (if i ∈ I.filter (fun j => x j < 0) then x i < 0 else 0 < x i)
    by_cases hn : x i < 0
    · have hsi : i ∈ I.filter (fun j => x j < 0) := Finset.mem_filter.mpr ⟨hi, hn⟩
      simpa only [ite_eq_left hsi] using hn
    · have hni : i ∉ I.filter (fun j => x j < 0) := fun hm => hn (Finset.mem_filter.mp hm).2
      simpa only [ite_eq_right hni] using lt_of_le_of_ne (le_of_not_gt hn) (hx0 i).symm
  exact measure_mono_null hsub (measure_iUnion_null fun i => Gluing.volume_flat_level i 0)

end IsotropicDrift.Foundations.Clearing
