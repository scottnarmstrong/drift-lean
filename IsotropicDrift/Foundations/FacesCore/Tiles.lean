/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Holes.ReflectionTiles
public import Homogenization.Sobolev.CubeEmbedding.FoldNorm
import IsotropicDrift.Foundations.PoincareForms.Domains
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Reflected tiles of a tripled cube

Geometry and change of variables for Section 8.
-/

public section

open Filter Matrix MeasureTheory Set PDE
open scoped BigOperators ENNReal

namespace IsotropicDrift.Foundations.FacesCore

open Construction

variable {d : ℕ}

/-- The cube `Φ_ε Q`. -/
@[expose] def faceTile (y : Vec d) (h : ℝ) (ε : Fin d → SignType) : Set (Vec d) :=
  cube (fun i => y i + (ε i : ℝ) * h) h

/-- The signs of the diagonal entries of the linear part of `Φ_ε`. -/
@[expose] def faceTileSign (ε : Fin d → SignType) : Vec d :=
  fun i => if ε i = 0 then 1 else -1

/-- The linear part of `Φ_ε`. -/
@[expose] def faceTileMatrix (ε : Fin d → SignType) : Mat d := diagonal (faceTileSign ε)

/-- The orientation `det D_ε`. -/
@[expose] noncomputable def faceTileParity (ε : Fin d → SignType) : ℝ := ∏ i, faceTileSign ε i

theorem faceTileParity_eq_det (ε : Fin d → SignType) : faceTileParity ε = (faceTileMatrix ε).det := by
  rw [faceTileParity, faceTileMatrix, det_diagonal]

private theorem sign_cases (ε : Fin d → SignType) (i : Fin d) : faceTileSign ε i = 1 ∨ faceTileSign ε i = -1 := by
  unfold faceTileSign
  split_ifs <;> simp only [true_or, or_true]

theorem faceTileParity_eq_one_or_neg_one (ε : Fin d → SignType) :
    faceTileParity ε = 1 ∨ faceTileParity ε = -1 := by
  unfold faceTileParity
  have hp (s : Finset (Fin d)) : (∏ i ∈ s, faceTileSign ε i) = 1 ∨ (∏ i ∈ s, faceTileSign ε i) = -1 := by
    induction s using Finset.induction_on with
    | empty => exact Or.inl Finset.prod_empty
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      rcases sign_cases ε i with he | he <;> rcases ih with hs | hs <;> rw [he, hs] <;> norm_num
  exact hp Finset.univ

theorem faceTileMatrix_mulVec (ε : Fin d → SignType) (z : Vec d) (i : Fin d) :
    (faceTileMatrix ε *ᵥ z) i = faceTileSign ε i * z i := by
  rw [faceTileMatrix, mulVec_diagonal]

theorem faceTileMatrix_transpose (ε : Fin d → SignType) : (faceTileMatrix ε)ᵀ = faceTileMatrix ε :=
  diagonal_transpose _

theorem faceTileMatrix_mul_self (ε : Fin d → SignType) : faceTileMatrix ε * faceTileMatrix ε = 1 := by
  rw [faceTileMatrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  rcases sign_cases ε i with hi | hi <;> simp only [hi] <;> norm_num

theorem vecNormSq_faceTileMatrix (ε : Fin d → SignType) (z : Vec d) :
    vecNormSq (faceTileMatrix ε *ᵥ z) = vecNormSq z := by
  simp only [vecNormSq_eq_sum_sq, faceTileMatrix_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rcases sign_cases ε i with hi | hi <;> simp only [hi, one_mul, neg_one_mul, neg_sq]

theorem vecDot_faceTileMatrix (ε : Fin d → SignType) (z w : Vec d) :
    vecDot (faceTileMatrix ε *ᵥ z) (faceTileMatrix ε *ᵥ w) = vecDot z w := by
  simp only [vecDot, faceTileMatrix_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rcases sign_cases ε i with hi | hi <;> simp only [hi, one_mul, neg_one_mul, neg_mul_neg]

theorem reflectPoint_eq_mulVec_add (y : Vec d) (h : ℝ) (ε : Fin d → SignType) (x : Vec d) :
    reflectPoint y h ε x = faceTileMatrix ε *ᵥ x + reflectPoint y h ε 0 := by
  ext i
  simp only [faceTileMatrix_mulVec, reflectPoint, faceTileSign, Pi.add_apply, Pi.zero_apply]
  split_ifs <;> ring

theorem measurePreserving_reflectPoint (y : Vec d) (h : ℝ) (ε : Fin d → SignType) :
    MeasurePreserving (reflectPoint y h ε) volume volume := by
  have hD : Homogenization.IsSignedPermutationMatrix (faceTileMatrix ε) :=
    ⟨Equiv.refl _, faceTileSign ε, sign_cases ε, fun i j => by
      by_cases hij : i = j
      · subst j
        exact (diagonal_apply_eq (faceTileSign ε) i).trans (ite_eq_left rfl).symm
      · calc
          faceTileMatrix ε i j = 0 := diagonal_apply_ne _ hij
          _ = (if i = j then faceTileSign ε j else 0) := (ite_eq_right hij).symm⟩
  have hm := Homogenization.measurePreserving_matVecMul_signedPermutation hD
  have ht := measurePreserving_add_right (volume : Measure (Vec d)) (reflectPoint y h ε 0)
  have he : reflectPoint y h ε = (fun z : Vec d => z + reflectPoint y h ε 0) ∘
      (fun z => matVecMul (faceTileMatrix ε) z) := funext (reflectPoint_eq_mulVec_add y h ε)
  rw [he]
  exact ht.comp hm

theorem reflectPoint_image_cube_eq (y : Vec d) (h : ℝ) (ε : Fin d → SignType) :
    reflectPoint y h ε '' cube y h = faceTile y h ε := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact reflectPoint_image_cube y h ε hz
  · intro hx
    have hh := reflectPoint_image_cube (fun i => y i + (ε i : ℝ) * h) h (fun i => -ε i) hx
    have hc : (fun i => y i + (ε i : ℝ) * h + ((-ε i : SignType) : ℝ) * h) = y := by
      funext i
      rw [SignType.coe_neg]
      ring
    have he : reflectPoint (fun i => y i + (ε i : ℝ) * h) h (fun i => -ε i) x = reflectPoint y h ε x := by
      ext i
      by_cases hi : ε i = 0
      · simp only [reflectPoint, hi, neg_zero, ite_true]
      · have hn : -ε i ≠ 0 := by
          intro hz
          apply hi
          have hz' := congrArg Neg.neg hz
          simpa only [neg_neg, neg_zero] using hz'
        simp only [reflectPoint, hi, hn, ite_false, SignType.coe_neg]
        ring
    rw [hc, he] at hh
    exact ⟨reflectPoint y h ε x, hh, reflectPoint_involutive y h ε x⟩

theorem faceTile_subset_threeCube (y : Vec d) {h : ℝ} (hh : 0 < h)
    (ε : Fin d → SignType) : faceTile y h ε ⊆ cube y (3 * h) := by
  intro x hx i _
  have hi := hx i (mem_univ i)
  change y i - (3 * h) / 2 < x i ∧ x i < y i + (3 * h) / 2
  change y i + (ε i : ℝ) * h - h / 2 < x i ∧ x i < y i + (ε i : ℝ) * h + h / 2 at hi
  generalize ε i = t at hi
  cases t <;> norm_num at hi <;> constructor <;> linarith only [hh, hi.1, hi.2]

theorem faceTile_disjoint (y : Vec d) {h : ℝ} (hh : 0 < h) :
    Pairwise fun ε δ => Disjoint (faceTile y h ε) (faceTile y h δ) := reflected_cubes_disjoint y hh

theorem faceTile_fold (y : Vec d) {h : ℝ} (hh : 0 < h) (ε : Fin d → SignType) {x : Vec d}
    (hx : x ∈ faceTile y h ε) :
    Homogenization.Fold (fun i => y i - h / 2) (fun i => y i + h / 2) x = reflectPoint y h ε x ∧
      ∀ i, Homogenization.foldSign (y i - h / 2) (y i + h / 2) (x i) = faceTileSign ε i := by
  have coord (i : Fin d) :
      Homogenization.foldR (y i - h / 2) (y i + h / 2) (x i) = reflectPoint y h ε x i ∧
        Homogenization.foldSign (y i - h / 2) (y i + h / 2) (x i) = faceTileSign ε i := by
    have hi := hx i (mem_univ i)
    change y i + (ε i : ℝ) * h - h / 2 < x i ∧ x i < y i + (ε i : ℝ) * h + h / 2 at hi
    simp only [Homogenization.foldR, Homogenization.foldSign, faceTileSign, reflectPoint]
    generalize ε i = t at hi ⊢
    cases t
    · have hl : ¬ x i < y i - h / 2 := by norm_num at hi; linarith only [hi.1]
      have hu : ¬ y i + h / 2 < x i := by norm_num at hi; linarith only [hi.2]
      have hz : SignType.zero = (0 : SignType) := rfl
      simp only [hl, hu, hz, ite_false, ite_true, and_self]
    · have hl : x i < y i - h / 2 := by norm_num at hi; linarith only [hi.2]
      norm_num [hl]
      ring
    · have hl : ¬ x i < y i - h / 2 := by norm_num at hi; linarith only [hh, hi.1]
      have hu : y i + h / 2 < x i := by norm_num at hi; linarith only [hi.1]
      norm_num [hl, hu]
      ring
  exact ⟨funext fun i => (coord i).1, fun i => (coord i).2⟩

/-- Reflection as a measurable equivalence, with itself as inverse. -/
noncomputable def reflectPointEquiv (y : Vec d) (h : ℝ) (ε : Fin d → SignType) : Vec d ≃ᵐ Vec d where
  toEquiv := (reflectPoint_involutive y h ε).toPerm _
  measurable_toFun := (measurePreserving_reflectPoint y h ε).measurable
  measurable_invFun := (measurePreserving_reflectPoint y h ε).measurable

theorem reflectPoint_measurableEmbedding (y : Vec d) (h : ℝ) (ε : Fin d → SignType) :
    MeasurableEmbedding (reflectPoint y h ε) := (reflectPointEquiv y h ε).measurableEmbedding

theorem setIntegral_reflectPoint (y : Vec d) (h : ℝ) (ε : Fin d → SignType)
    (s : Set (Vec d)) (f : Vec d → ℝ) :
    (∫ x in reflectPoint y h ε '' s, f x) = ∫ x in s, f (reflectPoint y h ε x) :=
  (measurePreserving_reflectPoint y h ε).setIntegral_image_emb
    (reflectPoint_measurableEmbedding y h ε) f s

theorem faceTile_isOpen (y : Vec d) (h : ℝ) (ε : Fin d → SignType) : IsOpen (faceTile y h ε) :=
  PoincareForms.isOpen_cube _ _

/-- The open tiles cover the tripled cube up to their boundaries. -/
theorem volume_threeCube_sdiff_faceTiles (y : Vec d) {h : ℝ} (hh : 0 < h) :
    volume (cube y (3 * h) \ ⋃ ε : Fin d → SignType, faceTile y h ε) = 0 := by
  classical
  have hm : ∀ ε, MeasurableSet (faceTile y h ε) := fun ε => (faceTile_isOpen y h ε).measurableSet
  have hsub := iUnion_subset (faceTile_subset_threeCube y hh)
  have hvol : volume (⋃ ε : Fin d → SignType, faceTile y h ε) = volume (cube y (3 * h)) := by
    rw [measure_iUnion (faceTile_disjoint y hh) hm, tsum_fintype]
    simp only [faceTile, PoincareForms.volume_cube _ hh, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [show Fintype.card SignType = 3 by decide, Nat.cast_pow,
      PoincareForms.volume_cube y (show 0 < 3 * h by positivity), mul_pow, ENNReal.ofReal_mul (by positivity)]
    congr 1
    norm_num
  rw [measure_sdiff hsub (MeasurableSet.iUnion hm).nullMeasurableSet,
    hvol, tsub_self]
  rw [hvol]
  exact (PoincareForms.volume_cube_lt_top y (by positivity)).ne

end IsotropicDrift.Foundations.FacesCore
