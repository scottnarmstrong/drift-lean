/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Separation
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls

/-! # The relevant retained balls in a bounded region -/

public section

open PDE Set

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

private theorem cRad_one_le (d : ℕ) : 1 ≤ cRad d := by
  unfold cRad
  linarith only [show (0 : ℝ) ≤ 12 ^ d by positivity]

/-- Only finitely many balls of a rescaled list meet a bounded comparison
ball. This uses local finiteness of hierarchy labels (Section 7) and
the rescaled radii and displacements (Section 7). -/
theorem finite_rescaled_ballsMeeting {D : DimensionalConstants d} {α : ℝ}
    {S : ScaleParameters D α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) {A : ℝ} (hA : 0 ≤ A)
    {L : Set (LBall d)} (hL : IsRescaledList H A L) (y : Vec d) {R : ℝ} (hR : 0 < R) :
    (ballsMeeting (eBall y R) L).Finite := by
  let B := (2 * A) * S.r n + R
  have hB : 0 < B := by
    dsimp only [B]
    have hs := zero_le_one.trans (hierarchy_radius_one_le S n)
    positivity
  have hβ (b : LBall d) (hb : b ∈ L) : b.label.radius ≤ S.r n := by
    have h := (hL.2 b hb).1
    have hrad := hH.2.2.1 b.label h
    have hlab := hH.1.1 b.label h
    have hτ := hierarchy_tau_pos (K := D) S.one_lt_alpha
    have hp := Real.rpow_le_one_of_one_le_of_nonpos
      (hierarchy_radius_one_le S (b.label.generation - 1)) (neg_nonpos.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2.25) hτ.le))
    calc
      _ ≤ cRad d * b.label.radius := le_mul_of_one_le_left hlab.1.le (cRad_one_le d)
      _ ≤ _ := hrad.2
      _ ≤ S.r b.label.generation := mul_le_of_le_one_left
        (zero_le_one.trans (hierarchy_radius_one_le S _)) hp
      _ ≤ _ := hierarchy_radius_mono S hlab.2.2
  have hBbound : Bornology.IsBounded (eBall y B) := by
    rw [eBall_eq_roundBall y hB]
    exact Metric.isBounded_ball.subset (euclideanBall_subset_supBall hB)
  have hfinite := hH.1.2 (eBall y B) hBbound
  apply Set.Finite.of_finite_image _ (hL.1.mono (fun _ hb => hb.1))
  apply hfinite.subset
  rintro _ ⟨b, ⟨hb, x, hxb, hxy⟩, rfl⟩
  obtain ⟨hh, _, hr, hd⟩ := hL.2 b hb
  refine ⟨hh, ?_⟩
  have hxb' : vecEuclideanNorm (x - b.center) < b.radius := hxb
  have hxy' : vecEuclideanNorm (x - y) < R := hxy
  have htri := norm_sub_triangle b.label.center b.center y
  rw [vecEuclideanNorm_sub_comm b.label.center b.center] at htri
  have htri' := norm_sub_triangle b.center x y
  rw [vecEuclideanNorm_sub_comm b.center x] at htri'
  have hrad := mul_le_mul_of_nonneg_left (hβ b hb) hA
  change vecEuclideanNorm (b.label.center - y) < B
  dsimp only [B]
  linarith only [hxb', hxy', hr, hd, htri, htri', hrad]

/-- The gap and separation of e.grad.geo (Section 8),
obtained from l.hierarchy(a) on the rescaled list. -/
theorem gradient_geometry {D : DimensionalConstants d} {α : ℝ}
    (hd : 3 ≤ d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsep : ρ ≤ D.rSep / (2 * cRad d * cAttach d) - 1) :
    ∃ N : ℕ, ∀ (S : ScaleParameters D α), N ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (A g : ℝ), 1 ≤ A → A ≤ 2 * cRad d * cAttach d → gHole S ≤ g →
      ∀ L : Set (LBall d), IsRescaledList H A L →
      (∀ a ∈ L, ∀ b ∈ L, a.label.generation < b.label.generation → a.radius ≤ g * b.radius) ∧
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → a.label.generation = b.label.generation →
        ρ * (a.radius + b.radius) ≤ vecEuclideanNorm (a.center - b.center)) := by
  have hCa : 0 < 2 * cRad d * cAttach d := by
    unfold cRad cAttach mAttach
    positivity
  have hD : 2 * cRad d * cAttach d ≤ D.rSep := by
    have h := (le_div_iff₀ hCa).mp (show 1 ≤ D.rSep / (2 * cRad d * cAttach d) by
      linarith only [hρ, hsep])
    simpa only [one_mul] using h
  obtain ⟨N, hN⟩ := hierarchy_separation_threshold (α := α) hd hD
  refine ⟨N, ?_⟩
  intro S hS n H hH A g hA hAmax hg L hL
  have hpos (b : LBall d) (hb : b ∈ L) : 0 < b.radius :=
    (hH.1.1 b.label (hL.2 b hb).1).1.trans_le (hL.2 b hb).2.1
  obtain ⟨hgap, hseparate⟩ := hN S hS n H hH A hA hAmax L hL
  have hApos := zero_lt_one.trans_le hA
  have hrSep := hCa.le.trans hD
  have hcoeff : ρ ≤ D.rSep / A - 1 :=
    hsep.trans (sub_le_sub_right (div_le_div_of_nonneg_left hrSep hApos hAmax) _)
  exact ⟨fun a ha b hb hk => (hgap a ha b hb hk).trans
      (mul_le_mul_of_nonneg_right hg (hpos b hb).le),
    fun a ha b hb hne he => (mul_le_mul_of_nonneg_right hcoeff
      (add_nonneg (hpos a ha).le (hpos b hb).le)).trans
        (hseparate a ha b hb (fun hh => hne (hL.1 ha hb hh)) he)⟩

end IsotropicDrift.Foundations.GradientCore

end
