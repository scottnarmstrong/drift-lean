/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Foundations.GoodLambda.MaximalLevel

/-!
# Overlap of double children

Disjoint sampling balls of the same radius pack at most `11^d` times over
a point after tenfold enlargement. Separation allows at most one attached
obstacle of each generation above the point.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal BigOperators Function

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda Construction

variable {d : ℕ}

private theorem packing_card_le {ι : Type*} (s : Finset ι) (x : ι → Vec d)
    (z : Vec d) {t : ℝ} (ht : 0 < t)
    (hclose : ∀ j ∈ s, z ∈ eBall (x j) (10 * t))
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (eBall (x i) t) (eBall (x j) t)) :
    s.card ≤ 11 ^ d := by
  let P := fun j : s => eBall (x j) t
  have hp : (⋃ j, P j) ⊆ eBall z (11 * t) := by
    apply iUnion_subset
    intro j
    have hj := hclose j j.property
    change vecEuclideanNorm (z - x j) < 10 * t at hj
    rw [vecEuclideanNorm_sub_comm] at hj
    exact eBall_subset_of_norm_add_le (by linarith only [hj])
  have hd : Pairwise (Disjoint on P) := fun i j hij =>
    hdis i i.property j j.property (fun he => hij (Subtype.ext he))
  have hv (j : s) : volume (P j) = volume (eBall z t) := by
    simpa only [one_mul, one_pow, ENNReal.ofReal_one] using
      volume_eBall_dilate z (x j) ht (by norm_num : (0 : ℝ) < 1)
  have h := measure_mono (μ := volume) hp
  rw [measure_iUnion hd (fun _ => (isOpen_eBall _ _).measurableSet)] at h
  rw [tsum_fintype] at h
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h
  rw [volume_eBall_dilate z z ht (by norm_num : (0 : ℝ) < 11)] at h
  have hcast : (s.card : ℝ≥0∞) ≤ ENNReal.ofReal ((11 : ℝ) ^ d) :=
    (ENNReal.mul_le_mul_iff_left (volume_eBall_pos z ht).ne' (volume_eBall_ne_top z ht)).mp h
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at hcast
  exact_mod_cast hcast

private theorem muStage_bounds (d n : ℕ) (hd : 3 ≤ d) :
    0 < muStage d n ∧ muStage d n ≤ 1 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hμ : 1 ≤ (2 * (d : ℝ)) ^ (n + 10) :=
    one_le_pow₀ (by linarith only [hd'])
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le hμ), inv_le_one_of_one_le₀ hμ⟩

private theorem same_generation_unique {n : ℕ} (hd : 3 ≤ d)
    {ι : Type*} (x : ι → Vec d) (B : ι → LBall d)
    (hpos : ∀ j, 0 < (B j).radius)
    (hattach : ∀ j, vecEuclideanNorm (x j - (B j).center) <
      6 * (cRad d * cAttach d) * (B j).radius)
    (hsep : ∀ i j, B i ≠ B j → (B i).label.generation = (B j).label.generation →
      (6 * (cRad d * cAttach d) + 2) * ((B i).radius + (B j).radius) ≤
        vecEuclideanNorm ((B i).center - (B j).center))
    {z : Vec d} {i j : ι}
    (hi : z ∈ eBall (x i) (10 * (muStage d n * (B i).radius / 2000)))
    (hj : z ∈ eBall (x j) (10 * (muStage d n * (B j).radius / 2000)))
    (hk : (B i).label.generation = (B j).label.generation) : B i = B j := by
  by_contra hne
  have hμ := (muStage_bounds d n hd).2
  have hnear {u : ι} (hu : z ∈ eBall (x u) (10 * (muStage d n * (B u).radius / 2000))) :
      vecEuclideanNorm (z - (B u).center) < (6 * (cRad d * cAttach d) + 2) * (B u).radius := by
    change vecEuclideanNorm (z - x u) < _ at hu
    have hμb := mul_le_mul_of_nonneg_right hμ (hpos u).le
    rw [one_mul] at hμb
    refine (norm_sub_triangle z (x u) (B u).center).trans_lt ?_
    linarith only [hu, hμb, hattach u, hpos u]
  have htriangle := norm_sub_triangle (B i).center z (B j).center
  rw [vecEuclideanNorm_sub_comm (B i).center z] at htriangle
  have hs := hsep i j hne hk
  rw [mul_add] at hs
  linarith only [htriangle, hnear hi, hnear hj, hs]

/-- The overlap estimate for `J` in Section 8. Each child
has radius `5 t j` and its double lies in the double parent. The attached
obstacle has generation in `[9,n+1]`, by Section 7.
`G` is the nonnegative forcing density `H^(2d)`. -/
theorem sum_child_forcing_le (hd : 3 ≤ d) (n : ℕ)
    {ι : Type*} (x : ι → Vec d) (B : ι → LBall d)
    (hpos : ∀ j, 0 < (B j).radius)
    (hgen : ∀ j, (B j).label.generation ∈ Icc 9 (n + 1))
    (hattach : ∀ j, vecEuclideanNorm (x j - (B j).center) <
      6 * (cRad d * cAttach d) * (B j).radius)
    (hsep : ∀ i j, B i ≠ B j → (B i).label.generation = (B j).label.generation →
      (6 * (cRad d * cAttach d) + 2) * ((B i).radius + (B j).radius) ≤
        vecEuclideanNorm ((B i).center - (B j).center))
    (y : Vec d) (R : ℝ) (G : Vec d → ℝ≥0∞)
    (hG : AEMeasurable G (volume.restrict (eBall y (2 * R)))) :
    let t := fun j => muStage d n * (B j).radius / 2000
    Pairwise (fun i j => Disjoint (eBall (x i) (t i)) (eBall (x j) (t j))) →
    (∀ j, eBall (x j) (10 * t j) ⊆ eBall y (2 * R)) →
    (∑' j, ∫⁻ z in eBall (x j) (10 * t j), G z) ≤
      (11 : ℝ≥0∞) ^ d * n * ∫⁻ z in eBall y (2 * R), G z := by
  classical
  dsimp only
  intro hdis hsub
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S₀ => ?_
  let t := fun j => muStage d n * (B j).radius / 2000
  let U := fun j => eBall (x j) (10 * t j)
  let k := fun j => (B j).label.generation
  have ht (j : ι) : 0 < t j :=
    div_pos (mul_pos (muStage_bounds d n hd).1 (hpos j)) (by norm_num)
  have hcard (z : Vec d) : (S₀.filter fun j => z ∈ U j).card ≤ 11 ^ d * n := by
    let s := S₀.filter fun j => z ∈ U j
    let T := Finset.Icc 9 (n + 1)
    have hmap : ∀ j ∈ s, k j ∈ T := fun j _ => Finset.mem_Icc.mpr (hgen j)
    have hcount : ∀ a ∈ T, (s.filter fun j => k j = a).card ≤ 11 ^ d := by
      intro a _
      let S := s.filter fun j => k j = a
      change S.card ≤ _
      by_cases hS : S.Nonempty
      · obtain ⟨i, hi⟩ := hS
        have hmem {j} (hj : j ∈ S) : z ∈ U j ∧ k j = a := by
          have hh := Finset.mem_filter.mp hj
          exact ⟨(Finset.mem_filter.mp hh.1).2, hh.2⟩
        have hsame {j} (hj : j ∈ S) : B j = B i :=
          same_generation_unique hd x B hpos hattach hsep (hmem hj).1 (hmem hi).1
            ((hmem hj).2.trans (hmem hi).2.symm)
        have heq {j} (hj : j ∈ S) : t j = t i := by dsimp only [t]; rw [hsame hj]
        apply packing_card_le S x z (ht i)
        · intro j hj
          rw [← heq hj]
          exact (hmem hj).1
        · intro j hj w hw hjw
          have h := hdis hjw
          change Disjoint (eBall (x j) (t j)) (eBall (x w) (t w)) at h
          simpa only [heq hj, heq hw] using h
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
        exact Nat.zero_le _
    have hT : T.card ≤ n := by dsimp only [T]; rw [Nat.card_Icc]; omega
    exact (Finset.card_le_mul_card_image_of_maps_to hmap _ hcount).trans (Nat.mul_le_mul_left _ hT)
  let μ := volume.restrict (eBall y (2 * R))
  have hpoint (z : Vec d) : (∑ j ∈ S₀, (U j).indicator G z) ≤
      (11 : ℝ≥0∞) ^ d * n * G z := by
    simp only [indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast hcard z) _
  have hUm (j : ι) : MeasurableSet (U j) := (isOpen_eBall _ _).measurableSet
  have hJ (j : ι) : (∫⁻ z, (U j).indicator G z ∂μ) = ∫⁻ z in U j, G z := by
    rw [lintegral_indicator (hUm j), Measure.restrict_restrict_of_subset (hsub j)]
  calc
    _ = ∫⁻ z, ∑ j ∈ S₀, (U j).indicator G z ∂μ := by
      rw [lintegral_finsetSum' (μ := μ) _ (fun j _ => hG.indicator (hUm j))]
      exact Finset.sum_congr rfl fun j _ => (hJ j).symm
    _ ≤ ∫⁻ z, ((11 : ℝ≥0∞) ^ d * n) * G z ∂μ := lintegral_mono hpoint
    _ = _ := lintegral_const_mul'' _ hG

end IsotropicDrift.Foundations.GradientCore

end
