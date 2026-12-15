/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomGram.Basic
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import PDEFoundation.Geometry.EuclideanBall.Topology

/-! # The vector of least Euclidean norm in a finite convex hull

Existence, uniqueness and the first-order characterization of the least-norm vector, and the
bound for hulls of unit vectors with pairwise dot products at least `-1 / (2 (d + 1))`, which
makes the normalized minimizer point strictly outward for every vector of the family
(Section 7 of an earlier version, proof of Proposition p.enlargement, Step 3).
(the least-norm lemmas only; the explicit squared lower bound and the characterization by the
generators are new).
-/

public section

open PDE Set
open scoped BigOperators

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- Variational inequality at a least-norm point of a convex set: `|v| ^ 2 ≤ v ⬝ z`. -/
theorem sq_vecEuclideanNorm_le_vecDot_of_forall_le {K : Set (Vec d)} (hK : Convex ℝ K)
    {v z : Vec d} (hv : v ∈ K) (hz : z ∈ K)
    (hmin : ∀ w ∈ K, vecEuclideanNorm v ≤ vecEuclideanNorm w) :
    vecEuclideanNorm v ^ 2 ≤ vecDot v z := by
  set w := z - v with hwdef
  by_contra! hlt
  have hd : vecDot v w < 0 := by
    have h : vecDot v w = vecDot v z - vecEuclideanNorm v ^ 2 := by
      rw [← vecDot_self_eq_sq, hwdef]
      simp only [vecDot_eq_dotProduct, dotProduct_sub]
    rw [h]
    exact sub_neg.mpr hlt
  have hw : 0 < vecEuclideanNorm w ^ 2 := by
    refine sq_pos_of_ne_zero fun h => ?_
    rw [vecEuclideanNorm_eq_zero_iff.mp h, vecDot_eq_dotProduct, dotProduct_zero] at hd
    exact lt_irrefl _ hd
  set t := min 1 (-vecDot v w / vecEuclideanNorm w ^ 2) with htdef
  have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hd) hw)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htR : t * vecEuclideanNorm w ^ 2 ≤ -vecDot v w :=
    (le_div_iff₀ hw).mp (min_le_right _ _)
  have hpath : v + t • w ∈ K := by
    have hc := hK hv hz (sub_nonneg.mpr ht₁) ht.le (show (1 - t) + t = 1 by ring)
    have he : v + t • w = (1 - t) • v + t • z := by
      rw [hwdef, smul_sub, sub_smul, one_smul]
      abel
    rw [he]
    exact hc
  have hnorm := pow_le_pow_left₀ (vecEuclideanNorm_nonneg v) (hmin _ hpath) 2
  have hexp : vecEuclideanNorm (v + t • w) ^ 2 =
      vecEuclideanNorm v ^ 2 + t * (2 * vecDot v w + t * vecEuclideanNorm w ^ 2) := by
    rw [vecEuclideanNorm_add_sq, vecEuclideanNorm_smul, mul_pow, sq_abs]
    simp only [vecDot_eq_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hneg : t * (2 * vecDot v w + t * vecEuclideanNorm w ^ 2) < 0 :=
    mul_neg_of_pos_of_neg ht (by linarith only [htR, hd])
  linarith only [hnorm, hexp, hneg]

/-- A convex set has at most one vector of least Euclidean norm. -/
theorem eq_of_forall_vecEuclideanNorm_le {K : Set (Vec d)} (hK : Convex ℝ K) {v w : Vec d}
    (hv : v ∈ K) (hw : w ∈ K)
    (hvmin : ∀ z ∈ K, vecEuclideanNorm v ≤ vecEuclideanNorm z)
    (hwmin : ∀ z ∈ K, vecEuclideanNorm w ≤ vecEuclideanNorm z) :
    w = v := by
  have h1 := sq_vecEuclideanNorm_le_vecDot_of_forall_le hK hw hv hwmin
  have h2 := sq_vecEuclideanNorm_le_vecDot_of_forall_le hK hv hw hvmin
  rw [vecDot_comm v w] at h2
  have h : vecEuclideanNorm (w - v) ^ 2 ≤ 0 := by
    rw [vecEuclideanNorm_sub_sq]
    linarith only [h1, h2]
  exact sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp
    (sq_eq_zero_iff.mp (h.antisymm (sq_nonneg _))))

/-- The convex hull of a finite nonempty set has a unique vector of least Euclidean norm. -/
theorem existsUnique_least_norm_convexHull {S : Set (Vec d)} (hS : S.Finite) (hn : S.Nonempty) :
    ∃! v, v ∈ convexHull ℝ S ∧
      ∀ w ∈ convexHull ℝ S, vecEuclideanNorm v ≤ vecEuclideanNorm w := by
  obtain ⟨v, hv, hmin⟩ := (hS.isCompact_convexHull ℝ).exists_isMinOn
    (hn.mono (subset_convexHull ℝ S)) continuous_vecEuclideanNorm.continuousOn
  refine ⟨v, ⟨hv, fun z hz => hmin hz⟩, ?_⟩
  rintro w ⟨hw, hwmin⟩
  exact eq_of_forall_vecEuclideanNorm_le (convex_convexHull ℝ S) hv hw
    (fun z hz => hmin hz) hwmin

/-- First-order characterization of the least-norm vector of a convex hull, in terms of the
generators only: `v` minimizes the norm iff `|v| ^ 2 ≤ v ⬝ z` for every `z ∈ S`. -/
theorem forall_vecEuclideanNorm_le_iff_forall_sq_le_vecDot {S : Set (Vec d)} {v : Vec d}
    (hv : v ∈ convexHull ℝ S) :
    (∀ w ∈ convexHull ℝ S, vecEuclideanNorm v ≤ vecEuclideanNorm w) ↔
      ∀ z ∈ S, vecEuclideanNorm v ^ 2 ≤ vecDot v z := by
  constructor
  · exact fun hmin z hz => sq_vecEuclideanNorm_le_vecDot_of_forall_le (convex_convexHull ℝ S)
      hv (subset_convexHull ℝ S hz) hmin
  intro h w hw
  have hconv : Convex ℝ {w : Vec d | vecEuclideanNorm v ^ 2 ≤ vecDot v w} :=
    convex_halfSpace_ge
      ⟨fun x y => by simp only [vecDot_eq_dotProduct, dotProduct_add],
        fun c x => by simp only [vecDot_eq_dotProduct, dotProduct_smul]⟩ _
  have hdot : vecEuclideanNorm v ^ 2 ≤ vecDot v w := convexHull_min h hconv hw
  have hcs := hdot.trans ((le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul v w))
  rcases (vecEuclideanNorm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]
    exact vecEuclideanNorm_nonneg w
  rw [sq] at hcs
  exact le_of_mul_le_mul_left hcs h0

/-- Squared norm of a convex combination of unit vectors with `z i ⬝ z j ≥ -γ`. -/
private theorem convex_combo_sq_lower {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → Vec d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ i, 0 ≤ w i) (hwt : ∑ i, w i = 1)
    (hz : ∀ i, vecEuclideanNorm (z i) = 1)
    (hpair : Pairwise fun i j => -γ ≤ vecDot (z i) (z j)) :
    (1 + γ) * (∑ i, w i ^ 2) - γ ≤ vecEuclideanNorm (∑ i, w i • z i) ^ 2 := by
  classical
  have hrow (i : ι) : (1 + γ) * w i - γ ≤ ∑ j, w j * vecDot (z i) (z j) := by
    have hnonneg (j : ι) : 0 ≤ w j * (vecDot (z i) (z j) + γ) := by
      refine mul_nonneg (hw j) ?_
      by_cases h : i = j
      · subst h
        rw [vecDot_self_of_unit (hz i)]
        linarith only [hγ]
      · linarith only [hpair h]
    have h := Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
    rw [vecDot_self_of_unit (hz i)] at h
    simp_rw [mul_add] at h
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hwt, one_mul] at h
    linarith only [h]
  calc
    _ = ∑ i, w i * ((1 + γ) * w i - γ) := by
      have h₁ : (∑ i, w i * ((1 + γ) * w i)) = (1 + γ) * (∑ i, w i ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h₂ : (∑ i, w i * γ) = γ := by rw [← Finset.sum_mul, hwt, one_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, h₁, h₂]
    _ ≤ ∑ i, w i * (∑ j, w j * vecDot (z i) (z j)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hw i)
    _ = _ := by
      rw [vecEuclideanNorm_sum_smul_sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

/-- Every vector `v` of the convex hull of unit vectors with pairwise dot products at least
`-1 / (2 (d + 1))` satisfies `|v| ^ 2 ≥ (d + 2) / (2 (d + 1) ^ 2)`. -/
theorem le_sq_vecEuclideanNorm_of_mem_convexHull {S : Set (Vec d)}
    (hunit : ∀ u ∈ S, vecEuclideanNorm u = 1)
    (hpair : S.Pairwise fun u v => -(1 / (2 * ((d : ℝ) + 1))) ≤ vecDot u v)
    {v : Vec d} (hv : v ∈ convexHull ℝ S) :
    ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1) ^ 2) ≤ vecEuclideanNorm v ^ 2 := by
  obtain ⟨ι, _, z, w, hz, hind, hw, hwt, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hv
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hcard_nat : Fintype.card ι ≤ d + 1 := by
    have h := hind.card_le_finrank_succ
    have hg := Submodule.finrank_le (vectorSpan ℝ (range z))
    have hf : Module.finrank ℝ (Vec d) = d := by simp [Vec]
    rw [hf] at hg
    exact h.trans (Nat.add_le_add_right hg 1)
  have hcard : (Fintype.card ι : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hcard_nat
  have hsq : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun _ => (1 : ℝ))
  simp only [mul_one, hwt, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  have hinv : 1 / ((d : ℝ) + 1) ≤ ∑ i, w i ^ 2 := by
    refine (div_le_iff₀ hD).mpr ?_
    have h := mul_le_mul_of_nonneg_left hcard hsq
    linarith only [h, hcs]
  set γ : ℝ := 1 / (2 * ((d : ℝ) + 1)) with hγdef
  have hγ : 0 ≤ γ := by positivity
  have hq := convex_combo_sq_lower w z hγ (fun i => (hw i).le) hwt
    (fun i => hunit _ (hz (mem_range_self i)))
    (fun i j hij => hpair (hz (mem_range_self i)) (hz (mem_range_self j)) (hind.injective.ne hij))
  rw [hsum] at hq
  have hl := mul_le_mul_of_nonneg_left hinv (by linarith only [hγ] : 0 ≤ 1 + γ)
  have he : ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1) ^ 2) = (1 + γ) * (1 / ((d : ℝ) + 1)) - γ := by
    rw [hγdef]
    field_simp
    ring
  rw [he]
  linarith only [hl, hq]

/-- The whole convex hull of unit vectors with pairwise dot products at least
`-1 / (2 (d + 1))` has norm strictly above `(2 (d + 1))^{-1/2}`. -/
theorem inv_sqrt_lt_vecEuclideanNorm_of_mem_convexHull {S : Set (Vec d)}
    (hunit : ∀ u ∈ S, vecEuclideanNorm u = 1)
    (hpair : S.Pairwise fun u v => -(1 / (2 * ((d : ℝ) + 1))) ≤ vecDot u v)
    {v : Vec d} (hv : v ∈ convexHull ℝ S) :
    (Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ < vecEuclideanNorm v := by
  have h := le_sq_vecEuclideanNorm_of_mem_convexHull hunit hpair hv
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hlt : 1 / (2 * ((d : ℝ) + 1)) < ((d : ℝ) + 2) / (2 * ((d : ℝ) + 1) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [hD]
  refine lt_of_pow_lt_pow_left₀ 2 (vecEuclideanNorm_nonneg _) ?_
  rw [inv_pow, Real.sq_sqrt (by positivity), ← one_div]
  exact hlt.trans_le h

/-- The normalized least-norm vector `u` of the hull is a unit vector, and every `z ∈ S`
satisfies `z ⬝ u ≥ |v| > (2 (d + 1))^{-1/2}`. -/
theorem inv_sqrt_lt_vecDot_normalized_least_norm {S : Set (Vec d)}
    (hunit : ∀ u ∈ S, vecEuclideanNorm u = 1)
    (hpair : S.Pairwise fun u v => -(1 / (2 * ((d : ℝ) + 1))) ≤ vecDot u v)
    {v : Vec d} (hv : v ∈ convexHull ℝ S)
    (hmin : ∀ w ∈ convexHull ℝ S, vecEuclideanNorm v ≤ vecEuclideanNorm w) :
    vecEuclideanNorm ((vecEuclideanNorm v)⁻¹ • v) = 1 ∧
      ∀ z ∈ S, vecEuclideanNorm v ≤ vecDot z ((vecEuclideanNorm v)⁻¹ • v) ∧
        (Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ < vecDot z ((vecEuclideanNorm v)⁻¹ • v) := by
  have h := inv_sqrt_lt_vecEuclideanNorm_of_mem_convexHull hunit hpair hv
  have hp : 0 < vecEuclideanNorm v :=
    (inv_nonneg.mpr (Real.sqrt_nonneg _)).trans_lt h
  refine ⟨?_, fun z hz => ?_⟩
  · rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hp.ne'
  have hdot := sq_vecEuclideanNorm_le_vecDot_of_forall_le (convex_convexHull ℝ S) hv
    (subset_convexHull ℝ S hz) hmin
  rw [vecDot_comm v z] at hdot
  have hle : vecEuclideanNorm v ≤ vecDot z ((vecEuclideanNorm v)⁻¹ • v) := by
    have he : vecDot z ((vecEuclideanNorm v)⁻¹ • v) = vecDot z v / vecEuclideanNorm v := by
      rw [vecDot_eq_dotProduct, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
        vecDot_eq_dotProduct]
    rw [he, le_div_iff₀ hp, ← sq]
    exact hdot
  exact ⟨hle, h.trans_le hle⟩

end IsotropicDrift.Foundations
