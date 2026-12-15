/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Foundations.UpdatePartition.AnnularGradient
import IsotropicDrift.Foundations.UpdatePartition.Denominator
import IsotropicDrift.Foundations.UpdatePartition.LatticeCurrent
import IsotropicDrift.Foundations.UpdatePartition.Support
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Lipschitz regularity of the update weights

The quotient of the locally finite ramp sum in Section 11
can multiply a smooth test function in the divergence identity in the paper.
-/

public section

open Set PDE PDE.Ch4Infra

namespace IsotropicDrift.Construction

open Foundations

variable {d : ℕ}

private theorem abs_div_sub_div_le {u v D E : ℝ} (hv : |v| ≤ 1) (hD : 1 ≤ D) (hE : 1 ≤ E) :
    |u / D - v / E| ≤ |u - v| + |D - E| := by
  have hd : 0 < D := zero_lt_one.trans_le hD
  have he : 0 < E := zero_lt_one.trans_le hE
  have hDE := mul_le_mul hD hE zero_le_one hd.le
  rw [one_mul] at hDE
  have h : u / D - v / E = (u - v) / D + v * (E - D) / (D * E) := by
    field_simp [hd.ne', he.ne']
    ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_nonneg hd.le, abs_div, abs_mul, abs_sub_comm E D, abs_of_nonneg (mul_nonneg hd.le he.le)]
  apply add_le_add (div_le_self (abs_nonneg _) hD)
  exact (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hDE).trans
    (mul_le_of_le_one_left (abs_nonneg _) hv)

/-- Under the scale and hierarchy hypotheses of Section 11,
all of the update weights are Euclidean Lipschitz. -/
theorem etaPart_eucLip (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ T => ∀ (n : ℕ) (st : State d) (s : ℝ),
      IsAdmissibleHierarchy T n st.labels → 1 ≤ s → T.r n ≤ s / 1000 →
      (∀ β ∈ st.labels, 4 * (cRad d * β.radius) ≤ T.r n) →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ z : Fin d → ℤ, EucLip L (etaPart st s z) := by
  classical
  have hsupp : ForHierarchyScales d fun _ _ T => ∀ (n : ℕ) (st : State d) (s : ℝ),
      IsAdmissibleHierarchy T n st.labels → T.r n ≤ s / 1000 →
      (∀ β ∈ st.labels, 4 * (cRad d * β.radius) ≤ T.r n) →
      ∀ z : Fin d → ℤ, tsupport (varpiRamp st s z) ⊆ eBall (latticePoint z) (1.02 * s) := by
    apply forHierarchyScales_of_threshold (90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d))
    intro K hK α hα _
    exact varpiRamp_tsupport_subset_threshold hd hα hK
  obtain ⟨c, hc, hcount⟩ := varpiRamp_card_one_lower_bound hd
  apply ForHierarchyScales.mono (ForHierarchyScales.and hsupp hcount)
  intro K α T ⟨hsupp, hcount⟩ n st s hH hs hr hcap
  have hspos := zero_lt_one.trans_le hs
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let a := 0.75 * Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * s
  let b := Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * s
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a < b := by
    have he : a = 0.75 * b := by dsimp only [a, b]; ring
    rw [he]
    linarith only [hb]
  let L := (b - a)⁻¹
  have hL : 0 ≤ L := inv_nonneg.mpr (sub_nonneg.mpr hab.le)
  let C := (11 : ℝ) ^ d * s ^ d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let w := varpiRamp st s
  let Den (x : Vec d) := ∑ᶠ z : Fin d → ℤ, w z x
  let t (x : Vec d) := latticeBall (fun i => ⌊x i⌋) ⌈4 * s⌉₊
  have hw (z : Fin d → ℤ) (x : Vec d) : 0 ≤ w z x ∧ w z x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hwLip (z : Fin d → ℤ) : EucLip L (w z) := ramp_quotientDist_eucLip _ _ hab
  have ht (x : Vec d) : Function.support (fun z => w z x) ⊆ ↑(t x) := by
    intro z hz
    have hxx : x ∈ eBall x s := by
      change vecEuclideanNorm (x - x) < s
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact hspos
    exact lattice_mem_box_of_overlap hs hxx (hsupp n st s hH hr hcap z (subset_tsupport _ hz))
  have hDen (x : Vec d) : 1 ≤ Den x := by
    obtain ⟨Q, hQ, hQone⟩ := hcount n st s hH hr hcap x
    have hQpos : 0 < Q.card := by
      exact_mod_cast (show (0 : ℝ) < Q.card from (mul_pos hc (pow_pos hspos _)).trans_le hQ)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hQpos
    have h1 : w z x = 1 := hQone z hz
    rw [show Den x = ∑ z ∈ t x, w z x from finsum_eq_sum_of_support_subset _ (ht x), ← h1]
    exact Finset.single_le_sum (fun y _ => (hw y x).1) (ht x (by
      change w z x ≠ 0
      rw [h1]
      exact one_ne_zero))
  have hDenLip : EucLip ((2 * C) * L) Den := by
    intro x y
    let u := t x ∪ t y
    have hxt : Function.support (fun z => w z x) ⊆ ↑u := fun z hz =>
      Finset.mem_union.mpr (Or.inl (ht x hz))
    have hyt : Function.support (fun z => w z y) ⊆ ↑u := fun z hz =>
      Finset.mem_union.mpr (Or.inr (ht y hz))
    have hcard : (u.card : ℝ) ≤ 2 * C := by
      have h := Finset.card_union_le (t x) (t y)
      have h' : (u.card : ℝ) ≤ ((t x).card : ℝ) + (t y).card := by exact_mod_cast h
      exact h'.trans ((add_le_add (card_lattice_box_le x hs) (card_lattice_box_le y hs)).trans_eq (by ring))
    change |(∑ᶠ z, w z x) - ∑ᶠ z, w z y| ≤ _
    rw [finsum_eq_sum_of_support_subset _ hxt, finsum_eq_sum_of_support_subset _ hyt, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _z ∈ u, L * vecEuclideanNorm (x - y) :=
        Finset.sum_le_sum fun z _ => hwLip z x y
      _ = (u.card : ℝ) * (L * vecEuclideanNorm (x - y)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hL (vecEuclideanNorm_nonneg _))
  refine ⟨L + (2 * C) * L, by positivity, fun z x y => ?_⟩
  have hwy : |w z y| ≤ 1 := by rw [abs_of_nonneg (hw z y).1]; exact (hw z y).2
  exact (abs_div_sub_div_le hwy (hDen x) (hDen y)).trans
    ((add_le_add (hwLip z x y) (hDenLip x y)).trans_eq (add_mul ..).symm)

end IsotropicDrift.Construction

end
