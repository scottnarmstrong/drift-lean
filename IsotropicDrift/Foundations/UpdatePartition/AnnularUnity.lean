/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Foundations.UpdatePartition.AnnularProduct
import IsotropicDrift.Foundations.UpdatePartition.AnnularRamp
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.UpdatePartition.SubstepGeometry
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# Telescoping the annular partition

The identity at Section 11 is used in the weak divergence
calculation in the paper.
-/

public section

open Set
open scoped BigOperators

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem finset_annular_telescope {ι : Type*} (k : ι → ℕ) (u : ι → ℝ)
    (t : Finset ι) (hk : Set.InjOn k (↑t : Set ι)) :
    (∏ i ∈ t, (1 - u i)) +
      (∑ i ∈ t, u i * ∏ j ∈ t.filter (fun j => k i < k j), (1 - u j)) = 1 := by
  classical
  have main (m : ℕ) : ∀ s : Finset ι, s.card = m → Set.InjOn k (↑s : Set ι) →
      (∏ i ∈ s, (1 - u i)) +
        (∑ i ∈ s, u i * ∏ j ∈ s.filter (fun j => k i < k j), (1 - u j)) = 1 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s hm hinj
      by_cases he : s.Nonempty
      · obtain ⟨i, hi, himax⟩ := Finset.exists_max_image s k he
        let r := s.erase i
        have hcard : r.card < m := hm ▸ Finset.card_erase_lt_of_mem hi
        have herase : insert i r = s := Finset.insert_erase hi
        have hir : i ∉ r := Finset.notMem_erase i s
        have hri : ∀ j ∈ r, k j < k i := by
          intro j hj
          obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
          exact lt_of_le_of_ne (himax j hjs) (fun he => hji (hinj hjs hi he))
        have hrec := ih _ hcard r rfl (hinj.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
        have hfilter : s.filter (fun j => k i < k j) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro j hj
          exact (not_lt_of_ge (himax j (Finset.mem_filter.mp hj).1))
            (Finset.mem_filter.mp hj).2
        have hfilter' (j : ι) (hj : j ∈ r) :
            s.filter (fun l => k j < k l) = insert i (r.filter (fun l => k j < k l)) := by
          ext x
          rw [← herase, Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_filter]
          by_cases hxi : x = i
          · subst x
            simp only [true_or, true_and, hri j hj]
          · simp only [hxi, false_or]
        have hsum : (∑ j ∈ r, u j * ∏ l ∈ s.filter (fun l => k j < k l), (1 - u l)) =
            (1 - u i) * (∑ j ∈ r, u j * ∏ l ∈ r.filter (fun l => k j < k l), (1 - u l)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [hfilter' j hj, Finset.prod_insert
            (fun he => hir (Finset.mem_filter.mp he).1)]
          ring
        have hprod : (∏ j ∈ s, (1 - u j)) = (1 - u i) * ∏ j ∈ r, (1 - u j) := by
          rw [← herase, Finset.prod_insert hir]
        rw [hprod]
        rw [show (∑ j ∈ s, u j * ∏ l ∈ s.filter (fun l => k j < k l), (1 - u l)) =
          u i + (∑ j ∈ r, u j * ∏ l ∈ s.filter (fun l => k j < k l), (1 - u l)) from by
          nth_rw 1 [← herase]
          rw [Finset.sum_insert hir, hfilter, Finset.prod_empty, mul_one]]
        rw [hsum]
        calc
          _ = (1 - u i) * ((∏ j ∈ r, (1 - u j)) +
              (∑ j ∈ r, u j * ∏ l ∈ r.filter (fun l => k j < k l), (1 - u l))) + u i := by ring
          _ = _ := by rw [hrec, mul_one, sub_add_cancel]
      · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.prod_empty, Finset.sum_empty, add_zero]
  exact main _ t rfl hk

private theorem annular_active_gen_inj (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ T => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy T n st.labels → ∀ (p : ConstructionParams d) (x : Vec d),
        Set.InjOn Label.generation {i ∈ oldRoots p st | annularRamp p st i x ≠ 0} := by
  have hsep : ForHierarchyScales d fun K _ _ => (5 : ℝ) ≤ K.rSep :=
    forHierarchyScales_of_threshold 5 fun _ h _ _ _ => ⟨0, fun _ _ => h⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (oldRoots_subset_dilated_nominal hd)
    (ForHierarchyScales.and (annularRamp_tsupport_subset hd) hsep))
  intro K α T ⟨hRoots, hRamp, hsep⟩ n st hH p x i hi j hj hgen
  by_contra hne
  have hxi := hRamp n st hH p i hi.1 (subset_tsupport _ hi.2)
  have hxj := hRamp n st hH p j hj.1 (subset_tsupport _ hj.2)
  obtain ⟨a, ha, rfl⟩ := hRoots n st hH p hi.1
  obtain ⟨b, hb, rfl⟩ := hRoots n st hH p hj.1
  have hab : a ≠ b := fun he => hne (by rw [he])
  have haR := (hH.1.1 a ha).1
  have hbR := (hH.1.1 b hb).1
  have hsep' := (mul_le_mul_of_nonneg_right hsep (add_nonneg haR.le hbR.le)).trans
    (hH.2.1 a ha b hb hab hgen)
  have htri := euclidean_dist_triangle a.center x b.center
  rw [vecEuclideanNorm_sub_comm a.center x] at htri
  have hxi' : vecEuclideanNorm (x - a.center) < 1.39 * (2.50 * a.radius) := hxi
  have hxj' : vecEuclideanNorm (x - b.center) < 1.39 * (2.50 * b.radius) := hxj
  linarith only [hsep', htri, hxi', hxj', haR, hbR]

/-- The annular partition identity of Section 11. -/
theorem piAnn_add_lamAnn_finsum_eq_one (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ T => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy T n st.labels → ∀ (p : ConstructionParams d) (x : Vec d),
      piAnn p st x + ∑ᶠ i ∈ oldRoots p st, lamAnn p st i x = 1 := by
  classical
  apply ForHierarchyScales.mono (ForHierarchyScales.and (annular_product_locally_finite hd)
    (annular_active_gen_inj hd))
  intro K α T ⟨hfin, hinj⟩ n st hH p x
  let u (i : Label d) := annularRamp p st i x
  let I := oldRoots p st
  obtain ⟨t, ht, hsub⟩ := hfin n st hH p I le_rfl x
  let s := t.filter (fun i => u i ≠ 0)
  have hactive (i : Label d) : i ∈ s ↔ i ∈ I ∧ u i ≠ 0 := by
    rw [Finset.mem_filter]
    refine ⟨fun hi => ⟨ht hi.1, hi.2⟩, fun hi => ⟨?_, hi.2⟩⟩
    exact hsub x (Metric.mem_ball_self zero_lt_one) ⟨hi.1, by
      change 1 - u i ≠ 1
      intro h
      exact hi.2 (by linarith only [h])⟩
  have hs : (↑s : Set _) ⊆ I := fun i hi => (hactive i).mp hi |>.1
  have hs' : I ∩ Function.mulSupport (fun i => 1 - u i) ⊆ ↑s := by
    rintro i ⟨hi, hmu⟩
    exact (hactive i).mpr ⟨hi, fun h => hmu (by change 1 - u i = 1; rw [h, sub_zero])⟩
  have hLam (i : Label d) : lamAnn p st i x =
      u i * ∏ j ∈ s.filter (fun j => i.generation < j.generation), (1 - u j) := by
    change u i * (∏ᶠ (j ∈ I) (_ : i.generation < j.generation), (1 - u j)) = _
    congr 1
    let A := {j ∈ I | i.generation < j.generation}
    have he : (∏ᶠ (j ∈ I) (_ : i.generation < j.generation), (1 - u j)) =
        ∏ᶠ j ∈ A, (1 - u j) := by
      apply finprod_congr
      intro j
      by_cases hj : j ∈ I <;> by_cases hj' : i.generation < j.generation <;>
        simp only [A, mem_ofPred_eq, hj, hj', true_and, false_and, and_false, finprod_true,
          finprod_false]
    rw [he]
    apply finprod_mem_eq_prod_of_subset
    · rintro j ⟨hj, hu⟩
      exact Finset.mem_filter.mpr ⟨hs' ⟨hj.1, hu⟩, hj.2⟩
    · intro j hj
      exact ⟨hs (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
  have hsLam : I ∩ Function.support (fun i => lamAnn p st i x) ⊆ ↑s := by
    rintro i ⟨hi, hLami⟩
    exact (hactive i).mpr ⟨hi, fun h => hLami (by change lamAnn p st i x = 0; rw [hLam, h, zero_mul])⟩
  rw [piAnn, finprod_mem_eq_prod_of_subset _ hs' hs, finsum_mem_eq_sum_of_subset _ hsLam hs]
  simp only [hLam]
  exact finset_annular_telescope Label.generation u s
    ((hinj n st hH p x).mono fun i hi => (hactive i).mp hi)

/-- The locally relevant form of the annular partition, as used in the
divergence calculation at Section 11. -/
theorem piAnn_add_lamAnn_annIndex_eq_one (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ T => ∀ (n : ℕ) (st : State d),
      IsAdmissibleHierarchy T n st.labels → ∀ (p : ConstructionParams d) (S : ℝ),
      0 < S → (∀ i ∈ oldRoots p st, 0 < i.radius ∧ i.radius ≤ S / 1000) →
      ∀ (z : Fin d → ℤ) (x : Vec d), x ∈ eBall (latticePoint z) (1.1 * S) →
        piAnn p st x + ∑ᶠ i ∈ annIndex p st S z, lamAnn p st i x = 1 := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (piAnn_add_lamAnn_finsum_eq_one hd)
    (annularRamp_tsupport_subset hd))
  intro K α T ⟨hunity, hRamp⟩ n st hH p S hS hR z x hx
  have he : (∑ᶠ i ∈ oldRoots p st, lamAnn p st i x) =
      ∑ᶠ i ∈ annIndex p st S z, lamAnn p st i x := by
    apply finsum_mem_inter_support_eq'
    intro i hi
    refine ⟨fun hir => ?_, fun ha => ha.1⟩
    have hr := hR i hir
    have hn : annularRamp p st i x ≠ 0 := by
      intro hz
      apply hi
      change lamAnn p st i x = 0
      rw [lamAnn, hz, zero_mul]
    have hxi : vecEuclideanNorm (x - i.center) < 1.39 * i.radius :=
      hRamp n st hH p i hir (subset_tsupport _ hn)
    exact mem_annIndex_of_outer_ball_meets p st hS z hir hr.2
      ⟨x, hxi.trans (by linarith only [hr.1]), hx⟩
  rw [← he]
  exact hunity n st hH p x

end IsotropicDrift.Construction

end
