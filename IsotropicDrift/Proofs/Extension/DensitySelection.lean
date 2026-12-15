/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import Mathlib.Tactic.Linarith

/-!
# Choosing an observation scale with no intermediate radii

At one of the two scales in Section 8 of an earlier version, every meeting ball is either
tiny or big.
-/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem retained_center_dist_lt_of_contact {B : LBall d} (hB : 0 < B.radius)
    {z : Vec d} {r : ℝ} (h : (closure B.ball ∩ eBall z r).Nonempty) :
    vecEuclideanNorm (z - B.center) < B.radius + r := by
  obtain ⟨x, hx, hx'⟩ := h
  rw [closure_ball_eq_closedEBall hB] at hx
  have h₁ : vecEuclideanNorm (x - B.center) ≤ B.radius := hx
  have h₂ : vecEuclideanNorm (x - z) < r := hx'
  have ht := norm_sub_le_path z x B.center
  rw [vecEuclideanNorm_sub_comm z x] at ht
  linarith only [h₁, h₂, ht]

private theorem exists_radius_gap_observation_scale {ι : Type*} (b : ι → ℝ)
    (meets : ℝ → ι → Prop) {e H σ l : ℝ}
    (he : 0 < e) (hH : e ≤ H) (hl : 0 < l) (hσ₁ : σ ≤ 1) (hσH : H * σ < e)
    (hmono : ∀ i, meets (σ * l) i → meets l i)
    (hunique : ∀ i j, meets l i → meets l j →
      b i ∈ Icc (e * σ * l) (H * l) → b j ∈ Icc (e * σ * l) (H * l) → i = j) :
    ∃ r : ℝ, (r = l ∨ r = σ * l) ∧ ∀ i, meets r i → b i < e * r ∨ H * r < b i := by
  have hlow : e * σ * l ≤ e * l := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ₁ he.le) hl.le
  have hhigh : H * (σ * l) < e * l := by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hσH hl
  by_cases h : ∃ i, meets l i ∧ b i ∈ Icc (e * l) (H * l)
  · obtain ⟨i, hi, hbi⟩ := h
    refine ⟨σ * l, Or.inr rfl, ?_⟩
    intro j hj
    by_contra hb
    have hbj : b j ∈ Icc (e * (σ * l)) (H * (σ * l)) :=
      ⟨le_of_not_gt (fun h => hb (Or.inl h)), le_of_not_gt (fun h => hb (Or.inr h))⟩
    have heq := hunique i j hi (hmono j hj) ⟨hlow.trans hbi.1, hbi.2⟩
      ⟨by rw [mul_assoc]; exact hbj.1, hbj.2.trans (hhigh.le.trans (mul_le_mul_of_nonneg_right hH hl.le))⟩
    subst j
    exact hhigh.not_ge (hbi.1.trans hbj.2)
  · refine ⟨l, Or.inl rfl, ?_⟩
    intro i hi
    by_contra hb
    exact h ⟨i, hi, le_of_not_gt (fun h => hb (Or.inl h)), le_of_not_gt (fun h => hb (Or.inr h))⟩

/-- The gap across generations and the separation within one generation
allow at most one retained radius in the wide intermediate interval. -/
theorem exists_retained_density_scale {Bs : Set (LBall d)} {z : Vec d}
    {l e H σ g R : ℝ} (hl : 0 < l) (he : 0 < e) (hH : e ≤ H)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hσH : H * σ < e)
    (hg : 0 ≤ g) (hgSmall : g * H < e * σ)
    (hsepSmall : 1 < (R - 1) * (e * σ))
    (hpos : ∀ B ∈ Bs, 0 < B.radius)
    (hGap : ∀ B ∈ Bs, ∀ D ∈ Bs, B.label.generation < D.label.generation → B.radius ≤ g * D.radius)
    (hSep : ∀ B ∈ Bs, ∀ D ∈ Bs, B ≠ D → B.label.generation = D.label.generation →
      R * (B.radius + D.radius) ≤ vecEuclideanNorm (B.center - D.center)) :
    ∃ r : ℝ, (r = l ∨ r = σ * l) ∧ ∀ B ∈ Bs, (closure B.ball ∩ eBall z r).Nonempty →
      B.radius < e * r ∨ H * r < B.radius := by
  let meets (r : ℝ) (i : Bs) := (closure i.val.ball ∩ eBall z r).Nonempty
  have hσl : σ * l ≤ l := mul_le_of_le_one_left hl.le hσ₁
  have hu : ∀ i j : Bs, meets l i → meets l j →
      i.val.radius ∈ Icc (e * σ * l) (H * l) →
      j.val.radius ∈ Icc (e * σ * l) (H * l) → i = j := by
    intro i j hi hj hbi hbj
    by_contra hij
    have hEarlier (B D : Bs) (hlt : B.val.label.generation < D.val.label.generation)
        (hB : e * σ * l ≤ B.val.radius) (hD : D.val.radius ≤ H * l) : False := by
      have hlt' := mul_lt_mul_of_pos_right hgSmall hl
      have hD' := mul_le_mul_of_nonneg_left hD hg
      rw [mul_assoc g] at hlt'
      exact hB.not_gt ((hGap B.val B.property D.val D.property hlt).trans_lt
        (hD'.trans_lt hlt'))
    rcases lt_trichotomy i.val.label.generation j.val.label.generation with hlt | hEq | hgt
    · exact hEarlier i j hlt hbi.1 hbj.2
    · have h₁ := retained_center_dist_lt_of_contact (hpos i.val i.property) hi
      have h₂ := retained_center_dist_lt_of_contact (hpos j.val j.property) hj
      have h₃ := norm_sub_le_path i.val.center z j.val.center
      rw [vecEuclideanNorm_sub_comm i.val.center z] at h₃
      have h₄ := hSep i.val i.property j.val j.property (fun h => hij (Subtype.ext h)) hEq
      have hR : 0 ≤ R - 1 := nonneg_of_mul_nonneg_left (le_trans zero_le_one hsepSmall.le) (mul_pos he hσ)
      have hlo : 2 * (e * σ * l) ≤ i.val.radius + j.val.radius := by
        have hbi' := hbi.1
        have hbj' := hbj.1
        linarith only [hbi', hbj']
      have hmul := mul_le_mul_of_nonneg_left hlo hR
      have hlt' := mul_lt_mul_of_pos_right hsepSmall (show 0 < 2 * l by positivity)
      nlinarith only [h₁, h₂, h₃, h₄, hmul, hlt']
    · exact hEarlier j i hgt hbj.1 hbi.2
  obtain ⟨r, hr, hcut⟩ :=
    exists_radius_gap_observation_scale (fun B : Bs => B.val.radius) meets he hH hl hσ₁ hσH
      (fun B h => h.mono (inter_subset_inter_right _ fun x hx =>
        (show vecEuclideanNorm (x - z) < σ * l from hx).trans_le hσl)) hu
  exact ⟨r, hr, fun B hB => hcut ⟨B, hB⟩⟩

end IsotropicDrift.Construction

end
