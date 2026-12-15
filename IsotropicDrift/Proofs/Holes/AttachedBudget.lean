/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Attached
import IsotropicDrift.Proofs.Holes.ComponentTopology
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Radius budgets for descending insertion of generations
-/

@[expose] public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace AttachedProofs

def generationRadii (Bs : Set (LBall d)) (k : ℕ) : Set ℝ :=
  LBall.radius '' {B ∈ Bs | B.label.generation = k}

noncomputable def generationRadius (Bs : Set (LBall d)) (k : ℕ) : ℝ :=
  sSup (generationRadii Bs k)

noncomputable def generationBudget (Bs : Set (LBall d)) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, generationRadius Bs j

end AttachedProofs

open AttachedProofs

theorem generationRadius_nonneg {Bs : Set (LBall d)} (hp : ∀ B ∈ Bs, 0 < B.radius)
    (k : ℕ) : 0 ≤ generationRadius Bs k := by
  apply Real.sSup_nonneg
  rintro _ ⟨B, hB, rfl⟩
  exact (hp B hB.1).le

theorem radius_le_generationRadius {Bs : Set (LBall d)}
    (hb : ∀ k, BddAbove (generationRadii Bs k)) {B : LBall d} (hB : B ∈ Bs)
    {k : ℕ} (hk : B.label.generation = k) : B.radius ≤ generationRadius Bs k :=
  le_csSup (hb k) ⟨B, ⟨hB, hk⟩, rfl⟩

theorem generationBudget_le {Bs : Set (LBall d)} {g : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1 / 3) (hp : ∀ B ∈ Bs, 0 < B.radius)
    (hb : ∀ k, BddAbove (generationRadii Bs k))
    (hgap : ∀ B ∈ Bs, ∀ R ∈ Bs, B.label.generation < R.label.generation →
      B.radius ≤ g * R.radius) (k : ℕ) :
    ∀ R ∈ Bs, k ≤ R.label.generation → generationBudget Bs k ≤ 1.5 * g * R.radius := by
  induction k with
  | zero =>
    intro R hR _
    simpa only [generationBudget, Finset.range_zero, Finset.sum_empty] using
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1.5) hg) (hp R hR).le
  | succ k ih =>
    intro R hR hk
    unfold generationBudget
    rw [Finset.sum_range_succ]
    change generationBudget Bs k + generationRadius Bs k ≤ _
    rcases (generationRadii Bs k).eq_empty_or_nonempty with he | hne
    · rw [generationRadius, he, Real.sSup_empty, add_zero]
      exact ih R hR (Nat.le_of_succ_le hk)
    · have ⟨_, B, hB, _⟩ := hne
      have hsup : generationRadius Bs k ≤ g * R.radius := by
        apply csSup_le hne
        rintro _ ⟨C, hC, rfl⟩
        apply hgap C hC.1 R hR
        rw [hC.2]
        exact hk
      have hprev := ih B hB.1 hB.2.ge
      have h₁ := mul_le_mul_of_nonneg_left
        (radius_le_generationRadius hb hB.1 hB.2) (mul_nonneg (by norm_num) hg :
          0 ≤ 1.5 * g)
      have h₂ := mul_le_mul_of_nonneg_right hg' (generationRadius_nonneg hp k)
      linarith only [hprev, h₁, h₂, hsup]

theorem ball_point_dist_lt {B : LBall d} {x y : PDE.Vec d}
    (hx : x ∈ B.ball) (hy : y ∈ B.ball) :
    PDE.vecEuclideanNorm (x - y) < 2 * B.radius := by
  have h := euclidean_dist_triangle x B.center y
  rw [PDE.vecEuclideanNorm_sub_comm B.center y] at h
  change PDE.vecEuclideanNorm (x - B.center) < B.radius at hx
  change PDE.vecEuclideanNorm (y - B.center) < B.radius at hy
  linarith only [h, hx, hy]

theorem same_generation_point_sep {B C : LBall d}
    (h : 3 * (B.radius + C.radius) ≤ PDE.vecEuclideanNorm (B.center - C.center))
    {x y : PDE.Vec d} (hx : x ∈ B.ball) (hy : y ∈ C.ball) :
    2 * (B.radius + C.radius) ≤ PDE.vecEuclideanNorm (x - y) := by
  have h₁ := euclidean_dist_triangle B.center x C.center
  have h₂ := euclidean_dist_triangle x y C.center
  rw [PDE.vecEuclideanNorm_sub_comm B.center x] at h₁
  change PDE.vecEuclideanNorm (x - B.center) < B.radius at hx
  change PDE.vecEuclideanNorm (y - C.center) < C.radius at hy
  linarith only [h, h₁, h₂, hx, hy]

theorem root_clearance {Bs : Set (LBall d)} {R : LBall d} (hR : IsRootBall Bs R)
    {x y : PDE.Vec d} (hx : x ∈ R.ball) (hy : y ∈ higherUnion Bs R.label.generation) :
    1.4 * R.radius ≤ PDE.vecEuclideanNorm (x - y) := by
  by_contra! hn
  have hh := euclidean_dist_triangle y x R.center
  rw [PDE.vecEuclideanNorm_sub_comm y x] at hh
  change PDE.vecEuclideanNorm (x - R.center) < R.radius at hx
  have hball : y ∈ eBall R.center (2.4 * R.radius) := by
    change PDE.vecEuclideanNorm (y - R.center) < _
    linarith only [hh, hx, hn]
  have hm : y ∈ eBall R.center (2.4 * R.radius) ∩ higherUnion Bs R.label.generation :=
    ⟨hball, hy⟩
  change eBall R.center (2.4 * R.radius) ∩ higherUnion Bs R.label.generation = ∅ at hR
  exact (hR ▸ hm).elim

theorem attached_parent_overlap {ϑ : ℝ} {Bs P : Set (LBall d)} {B C : LBall d}
    {u : PDE.Vec d} (h : IsAttachedVia ϑ Bs B P u) (hC : C ∈ P) (hB : 0 < B.radius)
    (hd : 0 < d) : (B.ball ∩ C.ball).Nonempty := by
  let q := B.center - (1 / 2 * B.radius) • u
  have hq : q ∈ B.ball := by
    change PDE.vecEuclideanNorm (q - B.center) < _
    rw [show q - B.center = -((1 / 2 * B.radius) • u) by unfold q; abel,
      PDE.vecEuclideanNorm_neg, PDE.vecEuclideanNorm_smul, abs_of_nonneg (by positivity),
      h.2.2.1, mul_one]
    linarith only [hB]
  refine ⟨q, hq, (h.2.2.2.2 C hC).2.2 ?_⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact eBall_center_mem (div_pos hB (mul_pos (by norm_num) (Real.sqrt_pos.2 hd')))

end IsotropicDrift.Construction

end
