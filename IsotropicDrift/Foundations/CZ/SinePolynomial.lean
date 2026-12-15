/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Weighted sine polynomial approximation

Section 16 of an earlier version. Multiplying by the lowest
product mode turns polynomials in the coordinate cosines into sine sums.
-/

@[expose] public section

open Set

namespace IsotropicDrift.Foundations.CZ

open PDE

noncomputable section

/-- The closed cube of angles for the positive Dirichlet sine modes. -/
def sineAngleCube (d : ℕ) : Set (Vec d) :=
  Set.univ.pi (fun _ => Icc 0 Real.pi)

instance (d : ℕ) : CompactSpace (sineAngleCube d) :=
  isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ => isCompact_Icc)

/-- A product sine mode on the angle cube, without normalization. -/
def angleSineMode {d : ℕ} (k : Fin d → ℕ) : C(sineAngleCube d, ℝ) :=
  ⟨fun x => ∏ i, Real.sin (k i * x.val i), by
    exact continuous_finsetProd _ fun i _ =>
      Real.continuous_sin.comp (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))⟩

private def angleCos {d : ℕ} (i : Fin d) : C(sineAngleCube d, ℝ) :=
  ⟨fun x => Real.cos (x.val i), Real.continuous_cos.comp ((continuous_apply i).comp continuous_subtype_val)⟩

private theorem angleCos_separatesPoints (d : ℕ) :
    (Algebra.adjoin ℝ (range (angleCos (d := d)))).SeparatesPoints := by
  intro x y hxy
  classical
  have hi : ∃ i, x.val i ≠ y.val i := by
    by_contra h
    push Not at h
    exact hxy (Subtype.ext (funext h))
  obtain ⟨i, hi⟩ := hi
  refine ⟨angleCos i, ⟨angleCos i, Algebra.subset_adjoin (mem_range_self i), rfl⟩, ?_⟩
  exact fun h => hi (Real.strictAntiOn_cos.injOn (x.property i (mem_univ i))
    (y.property i (mem_univ i)) h)

private def sineSpan (d : ℕ) : Submodule ℝ C(sineAngleCube d, ℝ) :=
  Submodule.span ℝ {f | ∃ k : Fin d → ℕ, (∀ i, 0 < k i) ∧ angleSineMode k = f}

private theorem angleSineMode_mem {d : ℕ} (k : Fin d → ℕ) : angleSineMode k ∈ sineSpan d := by
  by_cases hk : ∀ i, 0 < k i
  · exact Submodule.subset_span ⟨k, hk, rfl⟩
  push Not at hk
  obtain ⟨i, hi⟩ := hk
  have hz : k i = 0 := by omega
  have he : angleSineMode k = 0 := by
    ext x
    change (∏ j, Real.sin (k j * x.val j)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hz, Nat.cast_zero, zero_mul, Real.sin_zero])
  rw [he]
  exact Submodule.zero_mem _

private theorem angleCos_mul_mode {d : ℕ} (i : Fin d) (k : Fin d → ℕ) (hk : 0 < k i) :
    angleCos i * angleSineMode k =
      (1 / 2 : ℝ) • (angleSineMode (Function.update k i (k i + 1)) +
        angleSineMode (Function.update k i (k i - 1))) := by
  classical
  ext x
  change Real.cos (x.val i) * (∏ j, Real.sin (k j * x.val j)) =
    (1 / 2 : ℝ) * ((∏ j, Real.sin (Function.update k i (k i + 1) j * x.val j)) +
      (∏ j, Real.sin (Function.update k i (k i - 1) j * x.val j)))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  have hp (n : ℕ) : (∏ j ∈ Finset.univ.erase i,
      Real.sin (Function.update k i n j * x.val j)) =
      ∏ j ∈ Finset.univ.erase i, Real.sin (k j * x.val j) := by
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hp, hp, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one,
    add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]
  ring

private def sineSpanStabilizer (d : ℕ) : Subalgebra ℝ C(sineAngleCube d, ℝ) where
  carrier := {g | ∀ f ∈ sineSpan d, g * f ∈ sineSpan d}
  mul_mem' ha hb f hf := by rw [mul_assoc]; exact ha _ (hb _ hf)
  add_mem' ha hb f hf := by rw [add_mul]; exact Submodule.add_mem _ (ha _ hf) (hb _ hf)
  zero_mem' f _ := by rw [zero_mul]; exact Submodule.zero_mem _
  one_mem' f hf := by rwa [one_mul]
  algebraMap_mem' r f hf := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ _ hf

private theorem angleCos_mem_stabilizer {d : ℕ} (i : Fin d) :
    angleCos i ∈ sineSpanStabilizer d := by
  intro f hf
  change f ∈ Submodule.span ℝ _ at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨k, hk, rfl⟩ := hg
    rw [angleCos_mul_mode i k (hk i)]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (angleSineMode_mem _) (angleSineMode_mem _))
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add g h _ _ hg hh => rw [mul_add]; exact Submodule.add_mem _ hg hh
  | smul c g _ hg => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hg

/-- A continuous function on the angle cube times the lowest product mode lies in the
uniform closure of the span of all positive product modes. -/
theorem mul_lowest_angleSineMode_mem_closure {d : ℕ} (g : C(sineAngleCube d, ℝ)) :
    g * angleSineMode (fun _ => 1) ∈ closure
      (↑(Submodule.span ℝ {f | ∃ k : Fin d → ℕ, (∀ i, 0 < k i) ∧ angleSineMode k = f}) :
        Set C(sineAngleCube d, ℝ)) := by
  let A := Algebra.adjoin ℝ (range (angleCos (d := d)))
  have hle : A ≤ sineSpanStabilizer d :=
    Algebra.adjoin_le (range_subset_iff.mpr angleCos_mem_stabilizer)
  have hg : g ∈ closure (A : Set C(sineAngleCube d, ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A
      (angleCos_separatesPoints d) g
  have hm : Continuous (fun a : C(sineAngleCube d, ℝ) => a * angleSineMode (fun _ => 1)) :=
    continuous_id.mul continuous_const
  have hc := image_closure_subset_closure_image hm (mem_image_of_mem _ hg)
  refine closure_mono ?_ hc
  rintro _ ⟨a, ha, rfl⟩
  exact hle ha _ (angleSineMode_mem _)

end

end IsotropicDrift.Foundations.CZ
