/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Frozen.Defs.EBall
public import PDEFoundation.Geometry.EuclideanBall.Basic
import IsotropicDrift.Proofs.Merge.Enclosing
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Enumerating finite sets, and the two ball conventions

A finite set of cardinality `N` is the range of an injective `Fin N → α`, and finite sums over it
become sums over `Fin N`. The balls `eBall`, `closedEBall` of the construction agree with the
balls `euclideanBall`, `euclideanClosedBall` of the PDE library for nonnegative radii.
-/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem exists_enum {α : Type*} {S : Set α} (hS : S.Finite) :
    ∃ e : Fin S.ncard → α, Function.Injective e ∧ Set.range e = S := by
  obtain ⟨n, f, hf⟩ := hS.fin_embedding
  have hn : S.ncard = n := by
    rw [← hf, Set.ncard_range_of_injective f.injective]
    simp
  subst hn
  exact ⟨f, f.injective, hf⟩

theorem finsum_mem_eq_sum_enum {α : Type*} {S : Set α} {N : ℕ} {e : Fin N → α}
    (he : Function.Injective e) (hr : Set.range e = S) (g : α → ℝ) :
    ∑ᶠ a ∈ S, g a = ∑ i, g (e i) := by
  rw [← hr, finsum_mem_range he, finsum_eq_sum_of_fintype]

theorem euclideanBall_eq_eBall {x : Vec d} {R : ℝ} (hR : 0 < R) :
    euclideanBall x R = eBall x R := by
  ext y
  exact mem_euclideanBall_iff_vecEuclideanNorm_lt hR

theorem euclideanClosedBall_eq_closedEBall {x : Vec d} {R : ℝ} (hR : 0 ≤ R) :
    euclideanClosedBall x R = closedEBall x R := by
  ext y
  exact mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR

/-- A closed ball whose open ball lies in a closed ball lies in it. -/
theorem closedEBall_subset_of_eBall_subset {x z : Vec d} {s R : ℝ} (hs : 0 < s)
    (h : eBall x s ⊆ closedEBall z R) : closedEBall x s ⊆ closedEBall z R := by
  intro y hy
  have hy' : vecEuclideanNorm (y - x) ≤ s := hy
  change vecEuclideanNorm (y - z) ≤ R
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set m := min (1 : ℝ) (ε / s) with hm
  have hm0 : 0 < m := lt_min one_pos (div_pos hε hs)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hms : m * s ≤ ε := by
    have := min_le_right (1 : ℝ) (ε / s)
    calc m * s ≤ ε / s * s := mul_le_mul_of_nonneg_right this hs.le
      _ = ε := div_mul_cancel₀ _ hs.ne'
  let w : Vec d := x + (1 - m) • (y - x)
  have hw : w ∈ eBall x s := by
    change vecEuclideanNorm (w - x) < s
    rw [show w - x = (1 - m) • (y - x) by simp [w], vecEuclideanNorm_smul,
      abs_of_nonneg (by linarith only [hm1])]
    have h0 := vecEuclideanNorm_nonneg (y - x)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm1) (sub_nonneg.mpr hy'), mul_pos hm0 hs]
  have hwz : vecEuclideanNorm (w - z) ≤ R := h hw
  have hyw : vecEuclideanNorm (y - w) ≤ ε := by
    rw [show y - w = m • (y - x) by simp only [w]; module, vecEuclideanNorm_smul,
      abs_of_nonneg hm0.le]
    nlinarith only [hy', hms, hm0, vecEuclideanNorm_nonneg (y - x)]
  have := norm_sub_triangle y w z
  linarith only [this, hwz, hyw]

theorem iUnion_closedEBall_enum {ι : Type*} {S : Set ι} {N : ℕ} {e : Fin N → ι}
    (hr : Set.range e = S) (cen : ι → Vec d) (rad : ι → ℝ) (hnn : ∀ a ∈ S, 0 ≤ rad a) :
    ⋃ a ∈ S, closedEBall (cen a) (rad a) = ⋃ i, euclideanClosedBall (cen (e i)) (rad (e i)) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨i, rfl⟩ : a ∈ Set.range e := hr ▸ ha
    exact ⟨i, by rwa [euclideanClosedBall_eq_closedEBall (hnn _ ha)]⟩
  · rintro ⟨i, hx⟩
    have hi : e i ∈ S := hr ▸ mem_range_self i
    exact ⟨e i, hi, by rwa [euclideanClosedBall_eq_closedEBall (hnn _ hi)] at hx⟩

theorem iUnion_eBall_enum {ι : Type*} {S : Set ι} {N : ℕ} {e : Fin N → ι}
    (hr : Set.range e = S) (cen : ι → Vec d) (rad : ι → ℝ) (hpos : ∀ a ∈ S, 0 < rad a) :
    ⋃ a ∈ S, eBall (cen a) (rad a) = ⋃ i, euclideanBall (cen (e i)) (rad (e i)) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨i, rfl⟩ : a ∈ Set.range e := hr ▸ ha
    exact ⟨i, by rwa [euclideanBall_eq_eBall (hpos _ ha)]⟩
  · rintro ⟨i, hx⟩
    have hi : e i ∈ S := hr ▸ mem_range_self i
    exact ⟨e i, hi, by rwa [euclideanBall_eq_eBall (hpos _ hi)] at hx⟩

end IsotropicDrift.Construction

end
