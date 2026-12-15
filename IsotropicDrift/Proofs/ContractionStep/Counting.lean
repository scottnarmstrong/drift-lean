/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
import IsotropicDrift.Foundations.GeomTopo.LatticeShells
import IsotropicDrift.Foundations.PoincareForms.Domains

/-! # The lattice counts for the contraction test (Section 10) -/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem exists_max_separated_subset {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (sep : ι → ι → Prop) (hsep : ∀ ⦃i j⦄, sep i j → sep j i) :
    ∃ W ⊆ A, (W : Set ι).Pairwise sep ∧
      ∀ j ∈ A, j ∈ W ∨ ∃ i ∈ W, ¬ sep j i := by
  classical
  let P := A.powerset.filter fun W : Finset ι => (W : Set ι).Pairwise sep
  have hP : P.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨W, hW, hmax⟩ := exists_max_image P card hP
  obtain ⟨hWA, hp⟩ := mem_filter.mp hW
  refine ⟨W, mem_powerset.mp hWA, hp, ?_⟩
  intro j hj
  by_cases hj' : j ∈ W
  · exact Or.inl hj'
  right
  by_contra! he
  have hins : insert j W ∈ P := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hj (mem_powerset.mp hWA)), ?_⟩
    intro i hi i' hi' hne
    simp only [mem_coe, mem_insert] at hi hi'
    rcases hi with rfl | hi
    · rcases hi' with rfl | hi'
      · exact (hne rfl).elim
      · exact he i' hi'
    · rcases hi' with rfl | hi'
      · exact hsep (he i hi)
      · exact hp hi hi' hne
  have hh := hmax (insert j W) hins
  rw [card_insert_of_notMem hj'] at hh
  omega

private theorem latticeBall_of_dist_le {i j : Fin d → ℤ} {M : ℕ}
    (h : dist (latticePoint i) (latticePoint j) ≤ (M : ℝ)) :
    j ∈ Foundations.latticeBall i M := by
  apply Fintype.mem_piFinset.mpr
  intro k
  have hk := (dist_le_pi_dist (latticePoint i) (latticePoint j) k).trans h
  rw [Real.dist_eq, abs_le] at hk
  change -(M : ℝ) ≤ (i k : ℝ) - (j k : ℝ) ∧ (i k : ℝ) - (j k : ℝ) ≤ M at hk
  exact mem_Icc.mpr ⟨by exact_mod_cast (show (i k : ℝ) - M ≤ j k by linarith only [hk.2]),
    by exact_mod_cast (show (j k : ℝ) ≤ i k + M by linarith only [hk.1])⟩

private theorem local_grid_count {r : ℝ} (hr : 0 < r) (y u : PDE.Vec d)
    (A : Finset (Fin d → ℤ)) :
    (A.filter fun j => dist (y + r • latticePoint j) u < 65 * r).card ≤ 261 ^ d := by
  classical
  let B := A.filter fun j => dist (y + r • latticePoint j) u < 65 * r
  rcases B.eq_empty_or_nonempty with h | ⟨j₀, hj₀⟩
  · change B.card ≤ _
    rw [h, card_empty]
    exact Nat.zero_le _
  · have hB : B ⊆ Foundations.latticeBall j₀ 130 := by
      intro j hj
      have h₀ := (mem_filter.mp hj₀).2
      have h₁ := (mem_filter.mp hj).2
      have h := dist_triangle (y + r • latticePoint j₀) u (y + r • latticePoint j)
      rw [dist_comm u (y + r • latticePoint j), dist_add_left, dist_smul₀,
        Real.norm_eq_abs, abs_of_pos hr] at h
      apply latticeBall_of_dist_le
      apply (mul_le_mul_iff_right₀ hr).mp
      norm_num
      rw [mul_comm]
      linarith only [h, h₀, h₁]
    change B.card ≤ _
    calc
      _ ≤ (Foundations.latticeBall j₀ 130).card := card_le_card hB
      _ = 261 ^ d := Foundations.card_latticeBall _ _

/-- A non-stopped tile contains at most `261^d N_{n+8}` bad centers on
any grid of spacing `r_n`, as in Section 10. The center and the grid origin
may be different. -/
theorem bad_grid_centers_le_of_not_isStopped {p : ConstructionParams d} {run : Run d}
    {n : ℕ} {Gn : (Fin d → ℤ) → Realization d → Prop} {x : PDE.Vec d} {ω : Realization d}
    (hstop : ¬ IsStopped p run n Gn x ω) (y : PDE.Vec d)
    (A : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → Fin d → ℤ)
    (hw : ∀ j ∈ A, latticePoint (w j) = y + p.S.r n • latticePoint j)
    (hbad : ∀ j ∈ A, latticePoint (w j) ∈ cube x (2 * contrSide p n) ∧ ¬ Gn (w j) ω) :
    A.card ≤ 261 ^ d * p.S.capN (n + 8) := by
  classical
  let r := p.S.r n
  have hr : 0 < r := by dsimp [r, ScaleParameters.r]; positivity
  let sep := fun a b : Fin d → ℤ => 65 * r ≤ dist (latticePoint a) (latticePoint b)
  obtain ⟨W, hsub, hsep, hcover⟩ := exists_max_separated_subset (A.image w) sep
    (fun _ _ h => by dsimp only [sep] at h ⊢; rwa [dist_comm])
  have hcard : W.card < p.S.capN (n + 8) := by
    by_contra! hc
    obtain ⟨U, hU, hcard⟩ := exists_subset_card_eq hc
    apply hstop
    refine ⟨U, hcard, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (hsub (hU hv))
      exact (hbad j hj).1
    · exact fun a ha b hb hab => hsep (hU ha) (hU hb) hab
    · intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (hsub (hU hv))
      exact Or.inl (hbad j hj).2
  let F (v : Fin d → ℤ) := A.filter fun j => dist (y + r • latticePoint j) (latticePoint v) < 65 * r
  have hA : A ⊆ W.biUnion F := by
    intro j hj
    apply mem_biUnion.mpr
    rcases hcover (w j) (mem_image.mpr ⟨j, hj, rfl⟩) with hjW | ⟨v, hv, hdist⟩
    · refine ⟨w j, hjW, mem_filter.mpr ⟨hj, ?_⟩⟩
      rw [← hw j hj, dist_self]
      positivity
    · exact ⟨v, hv, mem_filter.mpr ⟨hj, by rw [← hw j hj]; exact lt_of_not_ge hdist⟩⟩
  calc
    _ ≤ (W.biUnion F).card := card_le_card hA
    _ ≤ W.card * 261 ^ d :=
      card_biUnion_le_card_mul _ _ _ fun v _ => local_grid_count hr y (latticePoint v) A
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hcard.le

private theorem parent_center_mem_box {z y : Fin d → ℤ} {T : ℕ} (hT : 0 < T)
    (hy : cube (latticePoint y) T ⊆ cube (latticePoint z) (4 * (T : ℝ))) :
    y ∈ Fintype.piFinset (fun i : Fin d =>
      Finset.Ioo (z i - 2 * (T : ℤ)) (z i + 2 * (T : ℤ))) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hi := hy (Foundations.PoincareForms.center_mem_cube _ ht) i (Set.mem_univ i)
  change (z i : ℝ) - (4 * (T : ℝ)) / 2 < (y i : ℝ) ∧
    (y i : ℝ) < (z i : ℝ) + (4 * (T : ℝ)) / 2 at hi
  apply mem_Ioo.mpr
  exact ⟨by exact_mod_cast (show (z i : ℝ) - 2 * (T : ℝ) < (y i : ℝ) by
    linarith only [hi.1]),
    by exact_mod_cast (show (y i : ℝ) < (z i : ℝ) + 2 * (T : ℝ) by
      linarith only [hi.2])⟩

/-- The set of translated parent cubes appearing in Section 10 has cardinality
at most `(4T)^d`. The finset here consists of the integer centers. -/
theorem card_contraction_parent_centers_le (z : Fin d → ℤ) {T : ℕ} (hT : 0 < T)
    (A : Finset (Fin d → ℤ))
    (hA : ∀ y ∈ A, cube (latticePoint y) T ⊆ cube (latticePoint z) (4 * (T : ℝ))) :
    A.card ≤ (4 * T) ^ d := by
  let B := Fintype.piFinset fun i : Fin d =>
    Finset.Ioo (z i - 2 * (T : ℤ)) (z i + 2 * (T : ℤ))
  have hsub : A ⊆ B := fun y hy => parent_center_mem_box hT (hA y hy)
  apply (card_le_card hsub).trans
  change (Fintype.piFinset _).card ≤ _
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _ : Fin d, 4 * T := by
      apply prod_le_prod
      intro i _
      rw [Int.card_Ioo]
      omega
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- Sum a per-cube failure estimate over the integer-centered parent cubes
of the contraction test (Section 10). -/
theorem measure_contraction_parents_failure_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (z : Fin d → ℤ) {T : ℕ} (hT : 0 < T)
    (E : (Fin d → ℤ) → Ω → Prop) (δ : ℝ≥0∞)
    (hE : ∀ y : Fin d → ℤ,
      cube (latticePoint y) T ⊆ cube (latticePoint z) (4 * (T : ℝ)) →
      P {ω | ¬ E y ω} ≤ δ) :
    P {ω | ¬ ∀ y : Fin d → ℤ,
      cube (latticePoint y) T ⊆ cube (latticePoint z) (4 * (T : ℝ)) → E y ω} ≤
      ((4 * T : ℕ) ^ d : ℕ) * δ := by
  classical
  let B := Fintype.piFinset fun i : Fin d =>
    Finset.Ioo (z i - 2 * (T : ℤ)) (z i + 2 * (T : ℤ))
  let Y (y : Fin d → ℤ) :=
    cube (latticePoint y) T ⊆ cube (latticePoint z) (4 * (T : ℝ))
  let A := B.filter Y
  have hY (y : Fin d → ℤ) (hy : Y y) : y ∈ A :=
    mem_filter.mpr ⟨parent_center_mem_box hT hy, hy⟩
  have hy (y : Fin d → ℤ) (hy : y ∈ A) : Y y := (mem_filter.mp hy).2
  have hsub : {ω | ¬ ∀ y, Y y → E y ω} ⊆ ⋃ y ∈ A, {ω | ¬ E y ω} := by
    intro ω hw
    push Not at hw
    obtain ⟨y, hy', hfail⟩ := hw
    exact Set.mem_iUnion₂.mpr ⟨y, hY y hy', hfail⟩
  calc
    _ ≤ P (⋃ y ∈ A, {ω | ¬ E y ω}) := measure_mono hsub
    _ ≤ ∑ y ∈ A, P {ω | ¬ E y ω} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ A, δ := sum_le_sum fun y hy' => hE y (hy y hy')
    _ = (A.card : ℝ≥0∞) * δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      gcongr
      exact_mod_cast card_contraction_parent_centers_le z hT A hy

end IsotropicDrift.Construction
