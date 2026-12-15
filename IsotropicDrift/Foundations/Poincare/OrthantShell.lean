/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.AnnularPoincare
import IsotropicDrift.Foundations.Poincare.ConnectedCover

/-!
# Poincaré on the straightened crescent

The radial chart in Section 4 of an earlier version maps a physical crescent to a round shell
restricted to a subset of positive coordinates. For the annular Poincaré estimates this model has a
fixed-template squared Poincaré bound, uniform over the choice of faces.
-/

public section

open Set MeasureTheory

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

/-- Positivity in the coordinates specified by a finite set of faces. -/
@[expose] def positiveOrthant (I : Finset (Fin d)) : Set (Vec d) :=
  {x | ∀ i ∈ I, 0 < x i}

/-- The straightened shell of Section 4 of an earlier version at unit inner radius. -/
@[expose] def orthantShell (I : Finset (Fin d)) (q : ℝ) : Set (Vec d) :=
  roundAnnulus 0 1 q ∩ positiveOrthant I

private theorem isOpen_positiveOrthant (I : Finset (Fin d)) : IsOpen (positiveOrthant I) := by
  have h : positiveOrthant I = ⋂ i : I, {x | 0 < x i.1} := by
    ext x
    simp only [positiveOrthant, mem_ofPred_eq, mem_iInter]
    exact ⟨fun hx i => hx i.1 i.2, fun hx i hi => hx ⟨i, hi⟩⟩
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i.1)

/-- Each constrained shell is open. -/
theorem isOpen_orthantShell (I : Finset (Fin d)) (q : ℝ) : IsOpen (orthantShell I q) :=
  (isOpen_roundAnnulus _ _ _).inter (isOpen_positiveOrthant I)

private theorem convex_positiveOrthant (I : Finset (Fin d)) : Convex ℝ (positiveOrthant I) := by
  intro x hx y hy a b ha hb hab i hi
  change 0 < a * x i + b * y i
  have hx' := hx i hi
  have hy' := hy i hi
  rcases ha.eq_or_lt with ha' | ha'
  · rw [← ha', zero_mul, zero_add]
    have h : b = 1 := by linarith only [ha', hab]
    rw [h, one_mul]
    exact hy'
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb hy'.le)

private theorem smul_mem_positiveOrthant {I : Finset (Fin d)} {x : Vec d}
    (hx : x ∈ positiveOrthant I) {a : ℝ} (ha : 0 < a) : a • x ∈ positiveOrthant I :=
  fun i hi => mul_pos ha (hx i hi)

/-- Every truncated orthant shell of positive width is nonempty. -/
theorem orthantShell_nonempty (hd : 0 < d) (I : Finset (Fin d)) {q : ℝ}
    (hq : 1 < q) : (orthantShell I q).Nonempty := by
  let m := (1 + q) / 2
  have h1 : 1 < m := by dsimp [m]; linarith only [hq]
  have hq' : m < q := by dsimp [m]; linarith only [hq]
  let e : Vec d := fun _ => 1
  have he : e ≠ 0 := by
    intro h
    have h' : e ⟨0, hd⟩ = 0 := congrFun h ⟨0, hd⟩
    exact one_ne_zero h'
  have he' : 0 < vecEuclideanNorm e := vecEuclideanNorm_pos_iff.mpr he
  have h0 : 0 < m / vecEuclideanNorm e := div_pos (zero_lt_one.trans h1) he'
  refine ⟨(m / vecEuclideanNorm e) • e, ⟨?_, fun i _ => by
    change 0 < (m / vecEuclideanNorm e) * 1
    rwa [mul_one]⟩⟩
  rw [mem_roundAnnulus zero_le_one (zero_lt_one.trans hq), sub_zero, vecEuclideanNorm_smul,
    abs_of_pos h0, div_mul_cancel₀ _ he'.ne']
  exact ⟨h1, hq'⟩

/-- Each normalized orthant shell is preconnected in dimension at least two. -/
theorem isPreconnected_orthantShell (hd : 2 ≤ d) (I : Finset (Fin d)) {q : ℝ}
    (hq : 1 < q) : IsPreconnected (orthantShell I q) := by
  by_cases hI : I.Nonempty
  · have h0 : (0 : Vec d) ∉ positiveOrthant I := by
      obtain ⟨i, hi⟩ := hI
      intro h
      exact lt_irrefl (0 : ℝ) (h i hi)
    exact isPreconnected_roundAnnulus_inter_cone (convex_positiveOrthant I) h0
      (fun _ hx _ ha => smul_mem_positiveOrthant hx ha) zero_lt_one hq
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hI
    simpa [orthantShell, positiveOrthant] using isPreconnected_roundAnnulus_zero hd zero_lt_one hq

/-- The normalized orthant shell has a finite open cover with interior segment anchors. -/
theorem exists_segment_cover_orthantShell (I : Finset (Fin d)) {q : ℝ} (hq : 1 < q) :
    ∃ (ι : Type) (_ : Fintype ι) (A B : ι → Set (Vec d)),
      (⋃ i, A i) = orthantShell I q ∧
      (∀ i, IsOpen (A i) ∧ (A i).Nonempty) ∧
      (∀ i, ∃ c e, 0 < e ∧ B i = euclideanBall c e ∧ B i ⊆ orthantShell I q) ∧
      ∀ i x, x ∈ A i → ∀ b, b ∈ B i → ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • x + t • b ∈ orthantShell I q := by
  by_cases hI : I.Nonempty
  · have h0 : (0 : Vec d) ∉ positiveOrthant I := by
      obtain ⟨i, hi⟩ := hI
      intro h
      exact lt_irrefl (0 : ℝ) (h i hi)
    exact exists_segment_cover_roundAnnulus_inter_cone (isOpen_positiveOrthant I)
      (convex_positiveOrthant I) h0 (fun _ hx _ ha => smul_mem_positiveOrthant hx ha)
      zero_lt_one hq
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hI
    simpa [orthantShell, positiveOrthant] using
      (exists_segment_cover_roundAnnulus (d := d) zero_lt_one hq)

private theorem exists_poincare_sq_on_fixed_orthantShell (hd : 2 ≤ d)
    (I : Finset (Fin d)) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1Function (orthantShell I q),
      (∫ x in orthantShell I q, (u x - integralAverage (orthantShell I q) u) ^ 2) ≤
        C * ∫ x in orthantShell I q, vecNormSq (u.grad x) := by
  classical
  obtain ⟨ι, _, A, B, hcov, hA, hB, hseg⟩ := exists_segment_cover_orthantShell I hq
  have hWo := isOpen_orthantShell I q
  have hWpos := hWo.measure_pos volume (orthantShell_nonempty (by omega) I hq)
  have hWfin : volume (orthantShell I q) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt
      (volume_roundAnnulus_lt_top (0 : Vec d) 1 (zero_lt_one.trans hq).le)
  refine exists_poincare_sq_of_segment_cover hWo
    (isPreconnected_orthantShell hd I hq)
    hWpos hWfin A B hcov (fun i => (hA i).1) (fun i => (hA i).2)
    (fun i => ?_) (fun i => ?_) (fun i => ?_) hseg (D := 2 * q) ?_
  · obtain ⟨z, r, _, heq, _⟩ := hB i
    rw [heq]
    exact (isOpen_euclideanBall z r).measurableSet
  · obtain ⟨z, r, hr, heq, _⟩ := hB i
    rw [heq]
    exact volume_euclideanBall_pos z hr
  · obtain ⟨_, _, _, _, hsub⟩ := hB i
    exact hsub
  · intro x hx y hy
    exact hasEuclideanDiameterLE_euclideanBall (0 : Vec d) (zero_lt_one.trans hq)
      hy.1.1 hx.1.1

/-- A constant depending only on dimension and the shell ratio works for
every choice of orthant faces. -/
theorem exists_poincare_sq_on_orthantShell (hd : 2 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Finset (Fin d), ∀ u : H1Function (orthantShell I q),
      (∫ x in orthantShell I q, (u x - integralAverage (orthantShell I q) u) ^ 2) ≤
        C * ∫ x in orthantShell I q, vecNormSq (u.grad x) := by
  classical
  choose C hC hP using fun (I : Finset (Fin d)) =>
    exists_poincare_sq_on_fixed_orthantShell hd I hq
  refine ⟨∑ I, C I, Finset.sum_nonneg fun I _ => hC I, fun I u => ?_⟩
  apply (hP I u).trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => vecNormSq_nonneg _)
  exact Finset.single_le_sum (fun J _ => hC J) (Finset.mem_univ I)

end IsotropicDrift.Foundations.Poincare
