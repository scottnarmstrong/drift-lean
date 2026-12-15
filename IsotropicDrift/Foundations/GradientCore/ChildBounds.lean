/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import IsotropicDrift.Foundations.GradientCore.ChildCover
import IsotropicDrift.Foundations.GradientCore.ChildEnergy
import IsotropicDrift.Foundations.GradientCore.ChildOverlap
import IsotropicDrift.Foundations.GradientCore.Cutoff

/-! # Energy and forcing budgets for the selected children -/

public section

open PDE MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

private theorem reverse_separation {ρ : ℝ} {a b : LBall d}
    (h : ρ * (a.radius + b.radius) ≤ vecEuclideanNorm (a.center - b.center)) :
    ρ * (b.radius + a.radius) ≤ vecEuclideanNorm (b.center - a.center) := by
  rw [add_comm b.radius a.radius, vecEuclideanNorm_sub_comm b.center a.center]
  exact h

/-- The selected children in Section 8 cover the positive-cutoff
region off V. Their energy is bounded by the integral of the parent maximal
function as in Section 8, and their forcing overlap is at most 11^d n as in
Section 8. The input G is the forcing power H^(2d). -/
theorem exists_gradient_children_bounds (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (y : Vec d) (R : ℝ) (V : Set (Vec d)) (L I : Finset (LBall d)),
      (∀ D ∈ L, 0 < D.radius) →
      (∀ D ∈ L, (D.ball ∩ eBall y (2 * R)).Nonempty) →
      (∀ D ∈ L, eBall D.center ((1 + muStage d n / 4) * D.radius) ⊆ V) →
      (∀ D ∈ L, D.label.generation ∈ Icc 9 (n + 1)) →
      (∀ B ∈ L, ∀ D ∈ L, B.label.generation < D.label.generation → B.radius ≤ D.radius) →
      (∀ B ∈ L, ∀ D ∈ L, B ≠ D → B.label.generation = D.label.generation →
        (6 * (cRad d * cAttach d) + 2) * (B.radius + D.radius) ≤
          vecEuclideanNorm (B.center - D.center)) →
      (∀ A ∈ I, 0 < A.radius ∧ ∃ D ∈ L,
        A.radius ≤ 2 * (cRad d * cAttach d) * D.radius ∧
        vecEuclideanNorm (A.center - D.center) ≤ 3 * (cRad d * cAttach d) * D.radius) →
      ∀ (f : Vec d → Vec d) (G : Vec d → ℝ≥0∞),
      AEMeasurable G (volume.restrict (eBall y (2 * R))) →
      let l := obstacleCutoff I LBall.center LBall.radius
      let X := (eBall y R \ V) ∩ {x | 0 < l x}
      ∃ (J : Set (Vec d)) (B : J → LBall d), J ⊆ X ∧ J.Countable ∧
        let t := fun x : J => muStage d n * (B x).radius / 2000
        X ⊆ (⋃ x : J, eBall (x : Vec d) (5 * t x)) ∧
        (∀ x : J, eBall (x : Vec d) (10 * t x) ⊆ eBall y (2 * R) ∧
          B x ∈ L ∧ ∀ D ∈ L, (D.ball ∩ eBall (x : Vec d) (10 * t x)).Nonempty →
            D.label.generation < (B x).label.generation) ∧
        (∑' x : J, volume (eBall (x : Vec d) (5 * t x)) *
          ballEnergy f (x : Vec d) (10 * t x) ^ d) ≤
            ENNReal.ofReal (C * (muStage d n)⁻¹ ^ (d ^ 2)) *
              ∫⁻ z in eBall y (1.5 * R), truncatedBallMaximal f l z ^ d ∧
        (∑' x : J, ∫⁻ z in eBall (x : Vec d) (10 * t x), G z) ≤
          (11 : ℝ≥0∞) ^ d * n * ∫⁻ z in eBall y (2 * R), G z := by
  let C : ℝ := (5 : ℝ) ^ d * (200 * (cRad d * cAttach d)) ^ (d ^ 2)
  have hC : 0 ≤ C := by unfold C cRad cAttach mAttach; positivity
  refine ⟨C, hC, ?_⟩
  intro n y R V L I hpos hmeets hbuffer hgen horder hsep hret f G hG
  dsimp only
  have hsep' (B : LBall d) (hB : B ∈ L) (D : LBall d) (hD : D ∈ L)
      (hne : D ≠ B) (heq : D.label.generation = B.label.generation) :
      (6 * (cRad d * cAttach d) + 2) * (B.radius + D.radius) ≤
        vecEuclideanNorm (B.center - D.center) :=
    reverse_separation (hsep D hD B hB hne heq)
  obtain ⟨J, B, hJX, hJcount, hdis, hcover, hgeom⟩ :=
    exists_gradient_child_cover hd n y R V L I hpos hmeets hbuffer horder hsep' hret
  have : Countable J := hJcount.to_subtype
  refine ⟨J, B, hJX, hJcount, hcover,
    fun x => ⟨(hgeom x).2.2.2.1, (hgeom x).1, (hgeom x).2.2.2.2.1⟩, ?_, ?_⟩
  · exact sum_child_energy_le hd n (fun x : J => x.val) (fun x => (B x).radius)
      (fun x => hpos _ (hgeom x).1) y R f _
      (obstacle_cutoff_lipschitz I LBall.center LBall.radius)
      (fun x => (hgeom x).2.2.1) hdis (fun x => (hgeom x).2.2.2.2.2)
  · exact sum_child_forcing_le hd n (fun x : J => x.val) B
      (fun x => hpos _ (hgeom x).1) (fun x => hgen _ (hgeom x).1)
      (fun x => (hgeom x).2.1)
      (fun i j => hsep _ (hgeom i).1 _ (hgeom j).1)
      y R G hG hdis (fun x => (hgeom x).2.2.2.1)

end IsotropicDrift.Foundations.GradientCore

end
