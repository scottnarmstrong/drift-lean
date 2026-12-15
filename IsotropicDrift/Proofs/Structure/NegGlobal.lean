/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Structure.NegTile
public import IsotropicDrift.Foundations.DriftLimit.CubeTiling

/-!
# The negative-norm estimate on a cube tiled by cubes of side `3^l` (Section 15)

Geometry of the tiling of `cube 0 ((2q+1) 3^l)` by the `(2q+1)^d` cubes of side `3^l`, and the sum of
the tile estimates.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction.StructureInternal

open IsotropicDrift.DriftLimit

variable {d : ℕ}

private theorem tile_center_coord (l q : ℕ) (j : Fin d → Fin (2 * q + 1)) (i : Fin d) :
    latticePoint (tileCenter (0 : Fin d → ℤ) l q j) i = (((j i : ℕ) : ℝ) - q) * 3 ^ l := by
  simp only [latticePoint, tileCenter, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sub,
    Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]

/-- Every tile lies in the big cube. -/
theorem tile_subset (l q : ℕ) (j : Fin d → Fin (2 * q + 1)) :
    cube (latticePoint (tileCenter (0 : Fin d → ℤ) l q j)) (3 ^ l) ⊆
      cube (latticePoint (0 : Fin d → ℤ)) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ l) := by
  intro x hx i hi
  have h : x i ∈ Ioo (latticePoint (tileCenter (0 : Fin d → ℤ) l q j) i - 3 ^ l / 2)
      (latticePoint (tileCenter (0 : Fin d → ℤ) l q j) i + 3 ^ l / 2) := hx i hi
  rw [tile_center_coord] at h
  have hj : ((j i : ℕ) : ℝ) ≤ 2 * q := by exact_mod_cast Nat.lt_succ_iff.mp (j i).2
  have hj0 : (0 : ℝ) ≤ ((j i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hp : (0 : ℝ) < 3 ^ l := by positivity
  simp only [latticePoint, Pi.zero_apply, Int.cast_zero, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] at h ⊢
  constructor
  · nlinarith only [h.1, hj0, hp]
  · nlinarith only [h.2, hj, hp]

/-- Distinct tiles are disjoint. -/
theorem tile_disjoint (l q : ℕ) :
    Pairwise (Function.onFun Disjoint fun j : Fin d → Fin (2 * q + 1) =>
      cube (latticePoint (tileCenter (0 : Fin d → ℤ) l q j)) (3 ^ l)) := by
  intro j j' hjj'
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hjj'
  change Disjoint (cube (latticePoint (tileCenter (0 : Fin d → ℤ) l q j)) (3 ^ l))
    (cube (latticePoint (tileCenter (0 : Fin d → ℤ) l q j')) (3 ^ l))
  rw [Set.disjoint_left]
  intro x hx hx'
  have h : x i ∈ Ioo (latticePoint (tileCenter (0 : Fin d → ℤ) l q j) i - 3 ^ l / 2)
      (latticePoint (tileCenter (0 : Fin d → ℤ) l q j) i + 3 ^ l / 2) := hx i (mem_univ i)
  have h' : x i ∈ Ioo (latticePoint (tileCenter (0 : Fin d → ℤ) l q j') i - 3 ^ l / 2)
      (latticePoint (tileCenter (0 : Fin d → ℤ) l q j') i + 3 ^ l / 2) := hx' i (mem_univ i)
  rw [tile_center_coord] at h h'
  have hp : (0 : ℝ) < 3 ^ l := by positivity
  have hne : ((j i : ℕ) : ℝ) ≠ ((j' i : ℕ) : ℝ) := by
    intro he
    exact hi (Fin.ext (by exact_mod_cast he))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : ((j i : ℕ) : ℝ) + 1 ≤ ((j' i : ℕ) : ℝ) := by exact_mod_cast hlt
    nlinarith only [h.2, h'.1, this, hp]
  · have : ((j' i : ℕ) : ℝ) + 1 ≤ ((j i : ℕ) : ℝ) := by exact_mod_cast hlt
    nlinarith only [h.1, h'.2, this, hp]

/-- Sum over the tiles of the one-tile estimate. -/
theorem neg_tiles_bound (l q : ℕ) {U : Set (PDE.Vec d)}
    (hU : U = cube (latticePoint (0 : Fin d → ℤ)) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ l))
    (φ : PDE.W1pFunction U 1)
    {g : PDE.Vec d → ℝ} (hgc : Continuous g) {B ε : ℝ}
    (hB : ∀ x ∈ U, |g x| ≤ B)
    (hε0 : 0 ≤ ε)
    (hε : ∀ j : Fin d → Fin (2 * q + 1),
      |∫ x in cube (latticePoint (tileCenter (0 : Fin d → ℤ) l q j)) (3 ^ l), g x| ≤
        ε * volume.real (cube (latticePoint (tileCenter (0 : Fin d → ℤ) l q j)) (3 ^ l))) :
    |∫ x in U, g x * φ.toFun x| ≤
      ε * (∫ x in U, |φ.toFun x|) +
      B * (2 ^ d * (Real.sqrt d * 3 ^ l)) * ∫ x in U, PDE.vecEuclideanNorm (φ.grad x) := by
  let Qt : (Fin d → Fin (2 * q + 1)) → Set (PDE.Vec d) := fun j =>
    cube (latticePoint (tileCenter (0 : Fin d → ℤ) l q j)) (3 ^ l)
  have hL : (0 : ℝ) < 3 ^ l := by positivity
  have hQm : ∀ j, MeasurableSet (Qt j) := fun j =>
    (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
  have hsub : ⋃ j, Qt j ⊆ U := hU ▸ iUnion_subset fun j => tile_subset l q j
  have hae : U =ᵐ[volume] ⋃ j, Qt j :=
    (hU ▸ cube_ae_le_tiles (0 : Fin d → ℤ) l q).antisymm hsub.eventuallyLE
  have hUm : MeasurableSet U := hU ▸ (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
  have hR : 0 < ((2 * q + 1 : ℕ) : ℝ) * 3 ^ l := by positivity
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; rw [hU]; exact Foundations.PoincareForms.volume_cube_lt_top _ hR⟩
  have hint : Integrable φ.toFun (volume.restrict U) := memLp_one_iff_integrable.mp φ.memLp
  have hgrad : Integrable (fun x => PDE.vecEuclideanNorm (φ.grad x)) (volume.restrict U) :=
    memLp_one_iff_integrable.mp φ.gradMemLp.memLp_vecEuclideanNorm
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB _ (hU ▸ Foundations.PoincareForms.center_mem_cube _ hR))
  have hbd : ∀ᵐ x ∂volume.restrict U, ‖g x‖ ≤ B :=
    (ae_restrict_iff' hUm).2 (Filter.Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs]; exact hB x hx)
  have hgφ : Integrable (fun x => g x * φ.toFun x) (volume.restrict U) :=
    (hint.norm.const_mul B).mono' (hgc.aestronglyMeasurable.mul hint.aestronglyMeasurable)
      (hbd.mono fun x hx => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hsplit : ∫ x in U, g x * φ.toFun x = ∑ j, ∫ x in Qt j, g x * φ.toFun x := by
    rw [setIntegral_congr_set hae]
    exact integral_iUnion_fintype hQm (tile_disjoint l q) fun j =>
      hgφ.mono_measure (Measure.restrict_mono (hU ▸ tile_subset l q j) le_rfl)
  have hone : ∀ f : PDE.Vec d → ℝ, (∀ x, 0 ≤ f x) → Integrable f (volume.restrict U) →
      ∑ j, ∫ x in Qt j, f x ≤ ∫ x in U, f x := by
    intro f hf0 hf
    rw [← integral_iUnion_fintype hQm (tile_disjoint l q) fun j =>
      hf.mono_measure (Measure.restrict_mono (hU ▸ tile_subset l q j) le_rfl)]
    exact setIntegral_mono_set hf (Filter.Eventually.of_forall hf0)
      hsub.eventuallyLE
  have htile : ∀ j, |∫ x in Qt j, g x * φ.toFun x| ≤
      ε * (∫ x in Qt j, |φ.toFun x|) +
      B * (2 ^ d * (Real.sqrt d * 3 ^ l)) * ∫ x in Qt j, PDE.vecEuclideanNorm (φ.grad x) := by
    intro j
    exact tile_bound (latticePoint (tileCenter (0 : Fin d → ℤ) l q j)) hL
      (φ.restrict (Foundations.PoincareForms.isOpen_cube _ _) (hU ▸ tile_subset l q j))
      hgc.aestronglyMeasurable (fun x hx => hB x (hU ▸ tile_subset l q j hx)) hε0 (hε j)
  rw [hsplit]
  calc |∑ j, ∫ x in Qt j, g x * φ.toFun x| ≤ ∑ j, |∫ x in Qt j, g x * φ.toFun x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (ε * (∫ x in Qt j, |φ.toFun x|) +
        B * (2 ^ d * (Real.sqrt d * 3 ^ l)) * ∫ x in Qt j, PDE.vecEuclideanNorm (φ.grad x)) :=
        Finset.sum_le_sum fun j _ => htile j
    _ = ε * (∑ j, ∫ x in Qt j, |φ.toFun x|) +
        B * (2 ^ d * (Real.sqrt d * 3 ^ l)) * ∑ j, ∫ x in Qt j, PDE.vecEuclideanNorm (φ.grad x) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hone _ (fun x => abs_nonneg _) hint.abs)
          hε0) (mul_le_mul_of_nonneg_left (hone _ (fun x => PDE.vecEuclideanNorm_nonneg _) hgrad)
          (by positivity))

end IsotropicDrift.Construction.StructureInternal

end
