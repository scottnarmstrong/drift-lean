/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Hierarchy.QuotientArclength
public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.GeomCount.CubeCover
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The diameter charge at small quotient scales

Partition the chord entrances into arclength bins, then count the labels
in finitely many scale cubes per bin.
-/

public section

namespace IsotropicDrift.Construction

open PDE Set

variable {d : ℕ} {ι : Type*}

private theorem norm_sub_le (x y z : Vec d) :
    vecEuclideanNorm (x - z) ≤ vecEuclideanNorm (x - y) + vecEuclideanNorm (y - z) := by
  rw [← sub_add_sub_cancel x y z]
  exact vecEuclideanNorm_add_le _ _

/-- Charge all the free chords of one generation to scale cubes along the route. -/
theorem sum_smallScale_chord_length_le {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (F : ι → LBall d) (x y : Vec d) (cs : List (FreeChord F))
    (hnd : (cs.map FreeChord.label).Nodup) {H : Set (Label d)}
    (hH : ∀ i, (F i).label ∈ H) (hlabel : Function.Injective (fun i => (F i).label))
    (hradpos : ∀ β ∈ H, 0 < β.radius) (k : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hrad : ∀ i, (F i).radius ≤ A * (cRad d * (F i).label.radius))
    (hcenter : ∀ i, (F i).label.generation = k →
      vecEuclideanNorm ((F i).label.center - (F i).center) + (F i).radius ≤ S.r k)
    (hcube : ∀ q : Vec d, ∃ C : Finset (Label d),
      (↑C : Set (Label d)) = {β ∈ H | β.generation = k ∧ β.center ∈ cube q (S.r k)} ∧
      ∑ β ∈ C, 2 * (cRad d * β.radius) ≤ S.r k * S.r (k - 1) ^ (-(2 * K.tau α))) :
    ((cs.filter fun c => (F c.label).label.generation == k).map FreeChord.length).sum ≤
      (5 : ℝ) ^ d * A * S.r (k - 1) ^ (-(2 * K.tau α)) * (S.r k + chordRouteLength x y cs) := by
  have hr := hierarchy_radius_pos S k
  classical
  let T := chordRouteLength x y cs
  let W := S.r (k - 1) ^ (-(2 * K.tau α))
  have hW : 0 ≤ W := Real.rpow_nonneg (hierarchy_radius_pos S _).le _
  let lc := timedChords x 0 cs
  let U := lc.toFinset.filter fun a => (F a.1.label).label.generation = k
  let bin (a : FreeChord F × ℝ) := ⌊a.2 / S.r k⌋₊
  let B := Finset.range (⌊T / S.r k⌋₊ + 1)
  have hnd' : (lc.map fun a => a.1.label).Nodup := by
    change ((timedChords x 0 cs).map (FreeChord.label ∘ Prod.fst)).Nodup
    rw [← List.map_map, map_fst_timedChords]
    exact hnd
  have hlc (a : FreeChord F × ℝ) (ha : a ∈ U) : a ∈ lc :=
    List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
  have hg (a : FreeChord F × ℝ) (ha : a ∈ U) : (F a.1.label).label.generation = k :=
    (Finset.mem_filter.mp ha).2
  have hmap (a : FreeChord F × ℝ) (ha : a ∈ U) : bin a ∈ B := by
    have ht := (timedChords_dist_le_and_time_le x y 0 cs (hlc a ha)).2
    simp only [zero_add] at ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_le_floor (div_le_div_of_nonneg_right ht hr.le)))
  have hbin (j : ℕ) : ∑ a ∈ U.filter (fun z => bin z = j), a.1.length ≤
      (5 : ℝ) ^ d * A * (S.r k * W) := by
    let Sj := U.filter fun z => bin z = j
    by_cases hne : Sj.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have haS : a ∈ U := (Finset.mem_filter.mp ha).1
      obtain ⟨Q, hQcard, hQ⟩ := Foundations.cover_euclidean_ball_by_cubes
        a.1.entry hr (show 0 ≤ 2 * S.r k by positivity)
      have hQcard' : (Q.card : ℝ) ≤ (5 : ℝ) ^ d := by
        have he : 2 * (2 * S.r k) / S.r k = 4 := by field_simp [hr.ne']; ring
        rw [he] at hQcard
        norm_num at hQcard
        exact_mod_cast hQcard
      have hcov (b : FreeChord F × ℝ) (hb : b ∈ Sj) :
          ∃ q ∈ Q, (F b.1.label).label.center ∈ cube q (S.r k) := by
        have hbS : b ∈ U := (Finset.mem_filter.mp hb).1
        have hdist := norm_sub_lt_of_same_chord_bin x y cs hr (hlc b hbS) (hlc a haS)
          ((Finset.mem_filter.mp hb).2.trans (Finset.mem_filter.mp ha).2.symm)
        have hentry : vecEuclideanNorm (b.1.entry - (F b.1.label).center) ≤
            (F b.1.label).radius := b.1.entry_mem
        have hb₁ := norm_sub_le (F b.1.label).label.center (F b.1.label).center b.1.entry
        rw [vecEuclideanNorm_sub_comm (F b.1.label).center b.1.entry] at hb₁
        have hb₂ := norm_sub_le (F b.1.label).label.center b.1.entry a.1.entry
        have hnear : vecEuclideanNorm ((F b.1.label).label.center - a.1.entry) ≤ 2 * S.r k := by
          linarith only [hdist, hentry, hb₁, hb₂, hcenter _ (hg _ hbS)]
        obtain ⟨q, hq, hqc⟩ := mem_iUnion₂.mp (hQ hnear)
        exact ⟨q, hq, hqc⟩
      choose! index hindex_mem hindex using hcov
      have hOne (q : Vec d) :
          ∑ a ∈ Sj.filter (fun z => index z = q), a.1.length ≤ A * (S.r k * W) := by
        let V := Sj.filter fun z => index z = q
        obtain ⟨C, hC, hsum⟩ := hcube q
        have hmem (a : FreeChord F × ℝ) (ha : a ∈ V) : (F a.1.label).label ∈ C := by
          have ha' := Finset.mem_filter.mp ha
          have haS := (Finset.mem_filter.mp ha'.1).1
          change (F a.1.label).label ∈ (↑C : Set (Label d))
          rw [hC]
          exact ⟨hH a.1.label, hg a haS, ha'.2 ▸ hindex a ha'.1⟩
        have hinj : Set.InjOn (fun a : FreeChord F × ℝ => (F a.1.label).label) ↑V := by
          intro a ha b hb he
          exact List.inj_on_of_nodup_map hnd'
            (hlc a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
            (hlc b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1) (hlabel he)
        have hpos (β : Label d) (hβ : β ∈ C) : 0 ≤ 2 * (cRad d * β.radius) := by
          have hc : β ∈ (↑C : Set (Label d)) := hβ
          rw [hC] at hc
          have hb := hradpos β hc.1
          unfold cRad
          positivity
        calc
          _ ≤ ∑ a ∈ V, A * (2 * (cRad d * (F a.1.label).label.radius)) := by
            apply Finset.sum_le_sum
            intro a _
            have ht := a.1.length_le_diameter
            have hrad' := hrad a.1.label
            linarith only [ht, hrad']
          _ = A * ∑ a ∈ V, 2 * (cRad d * (F a.1.label).label.radius) :=
            (Finset.mul_sum ..).symm
          _ ≤ A * ∑ β ∈ C, 2 * (cRad d * β.radius) := by
            apply mul_le_mul_of_nonneg_left _ hA
            exact Finset.sum_le_sum_of_injOn (fun a => (F a.1.label).label) hinj
              (by rintro _ hb; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb; exact hmem a ha)
              (fun _ _ => le_rfl) (fun β hb _ => hpos β hb)
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum hA
      calc
        _ = ∑ q ∈ Q, ∑ a ∈ Sj.filter (fun z => index z = q), a.1.length :=
          (Finset.sum_fiberwise_of_maps_to hindex_mem _).symm
        _ ≤ ∑ _q ∈ Q, A * (S.r k * W) := Finset.sum_le_sum (fun q _ => hOne q)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          calc
            _ ≤ (5 : ℝ) ^ d * (A * (S.r k * W)) :=
              mul_le_mul_of_nonneg_right hQcard' (by positivity)
            _ = _ := by ring
    · change ∑ a ∈ Sj, a.1.length ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  have hbinTotal := Finset.sum_le_sum (s := B) (fun j _ => hbin j)
  rw [Finset.sum_fiberwise_of_maps_to hmap] at hbinTotal
  have hT₀ : 0 ≤ T := (vecEuclideanNorm_nonneg _).trans (norm_sub_le_chordRouteLength x y cs)
  have hB : (B.card : ℝ) ≤ T / S.r k + 1 := by
    simp only [B, Finset.card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (div_nonneg hT₀ hr.le)) le_rfl
  have hconst : 0 ≤ (5 : ℝ) ^ d * A * (S.r k * W) := by
    exact mul_nonneg (by positivity) (mul_nonneg hr.le hW)
  have hsum : ∑ a ∈ U, a.1.length =
      ((cs.filter fun c => (F c.label).label.generation == k).map FreeChord.length).sum := by
    let pred (a : FreeChord F × ℝ) : Bool := (F a.1.label).label.generation == k
    have he : U = (lc.filter pred).toFinset := by
      ext a
      simp [U, pred]
    rw [he, List.sum_toFinset _ ((List.Nodup.of_map _ hnd').filter _)]
    have he' : (lc.filter pred).map Prod.fst = cs.filter
        (fun c => (F c.label).label.generation == k) := by
      rw [← show lc.map Prod.fst = cs from map_fst_timedChords x 0 cs, List.filter_map]
      rfl
    rw [show (fun a : FreeChord F × ℝ => a.1.length) = FreeChord.length ∘ Prod.fst from rfl,
      ← List.map_map, he']
  rw [← hsum]
  simp only [Finset.sum_const, nsmul_eq_mul] at hbinTotal
  calc
    _ ≤ (B.card : ℝ) * ((5 : ℝ) ^ d * A * (S.r k * W)) := hbinTotal
    _ ≤ (T / S.r k + 1) * ((5 : ℝ) ^ d * A * (S.r k * W)) :=
      mul_le_mul_of_nonneg_right hB hconst
    _ = _ := by
      change (T / S.r k + 1) * ((5 : ℝ) ^ d * A * (S.r k * W)) =
        (5 : ℝ) ^ d * A * W * (S.r k + T)
      field_simp [hr.ne']
      ring


end IsotropicDrift.Construction

end
