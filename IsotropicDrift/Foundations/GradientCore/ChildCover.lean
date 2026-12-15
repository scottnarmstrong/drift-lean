/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import IsotropicDrift.Foundations.GradientCore.BallCover
import IsotropicDrift.Foundations.GradientCore.ChildGeometry
import IsotropicDrift.Foundations.GradientCore.Cutoff

/-! # Selecting children and their labels -/

public section

open PDE MeasureTheory Set

namespace IsotropicDrift.Foundations.GradientCore

open Construction GoodLambda

variable {d : ℕ}

private theorem exists_largest_near_member (L I : Finset (LBall d)) {x : Vec d}
    (hx : 0 < obstacleCutoff I LBall.center LBall.radius x)
    (hret : ∀ A ∈ I, 0 < A.radius ∧ ∃ D ∈ L,
      A.radius ≤ 2 * (cRad d * cAttach d) * D.radius ∧
      vecEuclideanNorm (A.center - D.center) ≤ 3 * (cRad d * cAttach d) * D.radius) :
    ∃ B ∈ L, vecEuclideanNorm (x - B.center) < 6 * (cRad d * cAttach d) * B.radius ∧
      ∀ D ∈ L, vecEuclideanNorm (x - D.center) < 6 * (cRad d * cAttach d) * D.radius →
        D.radius ≤ B.radius := by
  classical
  let Cₐ := cRad d * cAttach d
  let T := L.filter fun D => vecEuclideanNorm (x - D.center) < 6 * Cₐ * D.radius
  obtain ⟨A, hA, hdist⟩ := (obstacle_cutoff_pos_iff I LBall.center LBall.radius x).mp hx
  obtain ⟨ha, D, hD, hr, hc⟩ := hret A hA
  have hne : (Internal.toHilbert '' A.ball).Nonempty := by
    refine ⟨Internal.toHilbert A.center, mem_image_of_mem _ ?_⟩
    rw [show A.ball = eBall A.center A.radius from rfl, eBall_eq_roundBall A.center ha]
    exact center_mem_euclideanBall _ ha
  obtain ⟨w, hw, hd⟩ := (Metric.infDist_lt_iff hne).mp hdist
  obtain ⟨v, hv, rfl⟩ := hw
  rw [dist_toHilbert_eq] at hd
  have hAv : vecEuclideanNorm (v - A.center) < A.radius := hv
  have hnear : vecEuclideanNorm (x - D.center) < 6 * Cₐ * D.radius := by
    have h₁ := norm_sub_triangle x v D.center
    have h₂ := norm_sub_triangle v A.center D.center
    have h₃ : 0 < Cₐ * D.radius := by linarith only [ha, hr]
    linarith only [h₁, h₂, hAv, hd, hr, hc, h₃]
  have hT : T.Nonempty := ⟨D, Finset.mem_filter.mpr ⟨hD, hnear⟩⟩
  obtain ⟨B, hB, hmax⟩ := T.exists_mem_eq_sup' hT LBall.radius
  obtain ⟨hBL, hnearB⟩ := Finset.mem_filter.mp hB
  refine ⟨B, hBL, hnearB, ?_⟩
  intro D hD hDclose
  rw [← hmax]
  exact Finset.le_sup' LBall.radius (Finset.mem_filter.mpr ⟨hD, hDclose⟩)

/-- The children of O in Section 8. The finite list L is
the family of increasing-pair balls of U meeting 2O. The retained list I
and its attachment bounds come from p.fixed (Section 7).
The buffer and generation geometry are those of Section 7
and Section 8. -/
theorem exists_gradient_child_cover (hd : 3 ≤ d) (n : ℕ)
    (y : Vec d) (R : ℝ) (V : Set (Vec d)) (L I : Finset (LBall d))
    (hpos : ∀ D ∈ L, 0 < D.radius)
    (hmeets : ∀ D ∈ L, (D.ball ∩ eBall y (2 * R)).Nonempty)
    (hbuffer : ∀ D ∈ L, eBall D.center ((1 + muStage d n / 4) * D.radius) ⊆ V)
    (horder : ∀ B ∈ L, ∀ D ∈ L, B.label.generation < D.label.generation → B.radius ≤ D.radius)
    (hsep : ∀ B ∈ L, ∀ D ∈ L, D ≠ B → D.label.generation = B.label.generation →
      (6 * (cRad d * cAttach d) + 2) * (B.radius + D.radius) ≤
        vecEuclideanNorm (B.center - D.center))
    (hret : ∀ A ∈ I, 0 < A.radius ∧ ∃ D ∈ L,
      A.radius ≤ 2 * (cRad d * cAttach d) * D.radius ∧
      vecEuclideanNorm (A.center - D.center) ≤ 3 * (cRad d * cAttach d) * D.radius) :
    let Cₐ := cRad d * cAttach d
    let l := obstacleCutoff I LBall.center LBall.radius
    let X := (eBall y R \ V) ∩ {x | 0 < l x}
    ∃ (J : Set (Vec d)) (B : J → LBall d), J ⊆ X ∧ J.Countable ∧
      let t := fun x : J => muStage d n * (B x).radius / 2000
      Pairwise (fun x w : J => Disjoint (eBall (x : Vec d) (t x)) (eBall (w : Vec d) (t w))) ∧
      X ⊆ (⋃ x : J, eBall (x : Vec d) (5 * t x)) ∧
      ∀ x : J, B x ∈ L ∧ vecEuclideanNorm ((x : Vec d) - (B x).center) < 6 * Cₐ * (B x).radius ∧
        eBall (x : Vec d) (t x) ⊆ eBall y (1.5 * R) ∧
        eBall (x : Vec d) (10 * t x) ⊆ eBall y (2 * R) ∧
        (∀ D ∈ L, (D.ball ∩ eBall (x : Vec d) (10 * t x)).Nonempty →
          D.label.generation < (B x).label.generation) ∧
        ∀ z ∈ eBall (x : Vec d) (t x), (l z : ℝ) < Cₐ * (B x).radius ∧
          eBall (x : Vec d) (10 * t x) ⊆ eBall z (Cₐ * (B x).radius) := by
  classical
  dsimp only
  let Cₐ := cRad d * cAttach d
  let l := obstacleCutoff I LBall.center LBall.radius
  let X := (eBall y R \ V) ∩ {x | 0 < l x}
  by_cases hX : X.Nonempty
  · have hchoose (x : X) := exists_largest_near_member L I x.property.2 hret
    choose B hBL hnear hmax using hchoose
    obtain ⟨w, hw⟩ := hX
    let B' : Vec d → LBall d := fun x => if hx : x ∈ X then B ⟨x, hx⟩ else B ⟨w, hw⟩
    let μ := muStage d n
    let t := fun x => μ * (B' x).radius / 2000
    have hB (x : Vec d) (hx : x ∈ X) : B' x = B ⟨x, hx⟩ := dite_eq_left hx
    have hL : L.Nonempty := ⟨B ⟨w, hw⟩, hBL _⟩
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hμ : 0 < μ := by unfold μ muStage; positivity
    have htp (x : Vec d) (hx : x ∈ X) : 0 < t x := by
      dsimp only [t]
      rw [hB x hx]
      exact div_pos (mul_pos hμ (hpos _ (hBL _))) (by norm_num)
    have htb (x : Vec d) (hx : x ∈ X) :
        t x ≤ μ * L.sup' hL LBall.radius / 2000 := by
      dsimp only [t]
      rw [hB x hx]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Finset.le_sup' LBall.radius (hBL _)) hμ.le) (by norm_num)
    obtain ⟨J, hJX, hJcount, hdis, hcover⟩ := exists_disjoint_sampling_cover htp htb
    refine ⟨J, fun x => B' x, hJX, hJcount, hdis.subtype _ _, hcover, ?_⟩
    intro x
    have hx := hJX x.property
    have hb : B' x ∈ L := by rw [hB x hx]; exact hBL _
    have hn : vecEuclideanNorm ((x : Vec d) - (B' x).center) < 6 * Cₐ * (B' x).radius := by
      rw [hB x hx]
      exact hnear ⟨x, hx⟩
    have hmax' : ∀ D ∈ L, vecEuclideanNorm ((x : Vec d) - D.center) < 6 * Cₐ * D.radius →
        D.radius ≤ (B' x).radius := by
      rw [hB x hx]
      exact hmax ⟨x, hx⟩
    have hbuf (D : LBall d) (hD : D ∈ L) :
        eBall D.center ((1 + μ / 4) * D.radius) ⊆ ({(x : Vec d)}ᶜ : Set (Vec d)) := by
      intro z hz hzx
      have he : z = (x : Vec d) := hzx
      exact hx.1.2 (he ▸ hbuffer D hD hz)
    obtain ⟨hP, hO, hdrop, hallow⟩ :=
      child_geometry hd n y x R hx.1.1 (↑L : Set (LBall d)) (B' x) hb
        hpos hmeets hbuf (horder _ hb) (hsep _ hb) I hret hn hmax'
    exact ⟨hb, hn, hP, hO, hdrop, fun z hz => (hallow z hz).2⟩
  · have he : X = ∅ := not_nonempty_iff_eq_empty.mp hX
    refine ⟨∅, (fun x => False.elim (by simpa only [mem_empty_iff_false] using x.property)),
      empty_subset _, countable_empty, ?_, ?_, ?_⟩
    · intro x
      exact False.elim (by simpa only [mem_empty_iff_false] using x.property)
    · change X ⊆ _
      rw [he]
      exact empty_subset _
    · intro x
      exact False.elim (by simpa only [mem_empty_iff_false] using x.property)

end IsotropicDrift.Foundations.GradientCore

end
