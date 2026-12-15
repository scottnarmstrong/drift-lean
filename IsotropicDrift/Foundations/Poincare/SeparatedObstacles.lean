/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.RoundAnnulus
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Foundations.Poincare.AnnulusCover
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
public import PDEFoundation.Sobolev.W1p.EuclideanGradient
import IsotropicDrift.Foundations.Poincare.ConnectedSobolev

/-!
# Poincaré on a ball with finitely many separated round holes

This addresses the fixed-geometry part of the annular Poincaré estimates for isolated round obstacles.
A concentric inner ball can be included in the family, yielding a perforated
annulus. The constant is attached to the fixed geometry.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations

open PDE

/-- Remove the closed round obstacles from an open round ball. -/
@[expose] def ballMinusClosedBalls {d : ℕ} {ι : Type*} (z : Vec d) (R : ℝ)
    (p : ι → Vec d) (ρ : ι → ℝ) : Set (Vec d) :=
  euclideanBall z R \ ⋃ i, euclideanClosedBall (p i) (ρ i)

private theorem exists_segment_cover_ballMinusClosedBalls {d : ℕ} {ι : Type*} [Fintype ι]
    (z : Vec d) {R : ℝ} (hR : 0 < R) (p : ι → Vec d) (ρ : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i)
    (hcontained : ∀ i, euclideanClosedBall (p i) (ρ i) ⊆ euclideanBall z R)
    (hdisj : Pairwise fun i j => Disjoint (euclideanClosedBall (p i) (ρ i))
      (euclideanClosedBall (p j) (ρ j))) :
    ∃ (κ : Type) (_ : Fintype κ) (A B : κ → Set (Vec d)),
      (⋃ i, A i) = ballMinusClosedBalls z R p ρ ∧
      (∀ i, IsOpen (A i) ∧ (A i).Nonempty) ∧
      (∀ i, IsOpen (B i) ∧ (B i).Nonempty ∧ B i ⊆ ballMinusClosedBalls z R p ρ) ∧
      ∀ i x, x ∈ A i → ∀ b, b ∈ B i → ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • x + t • b ∈ ballMinusClosedBalls z R p ρ := by
  classical
  let V := euclideanBall z R
  let H (i : ι) := euclideanClosedBall (p i) (ρ i)
  let W := ballMinusClosedBalls z R p ρ
  have hH (i : ι) : IsClosed (H i) := isClosed_euclideanClosedBall _ _
  have hholes : IsClosed (⋃ i, H i) := isClosed_iUnion_of_finite hH
  have hW : IsOpen W := (isOpen_euclideanBall _ _).sdiff hholes
  have hV : Convex ℝ V := convex_euclideanBall _ _
  have hcl : IsCompact (closure W) := by
    refine (isCompact_euclideanClosedBall z hR.le).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_euclideanClosedBall _ _))
    intro x hx
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hR.le).mpr
      ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx.1).le
  have hlocal (x : ↥(closure W)) : ∃ A B : Set (Vec d), IsOpen A ∧ (x : Vec d) ∈ A ∧
      IsOpen B ∧ B.Nonempty ∧ B ⊆ W ∧
      ∀ y ∈ A ∩ W, ∀ b ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • y + t • b ∈ W := by
    by_cases hx : (x : Vec d) ∈ ⋃ i, H i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      let O := V ∩ ⋂ j : {j : ι // j ≠ i}, (H j.1)ᶜ
      have hO : IsOpen O := (isOpen_euclideanBall _ _).inter
        (isOpen_iInter_of_finite (fun j => (hH j.1).isOpen_compl))
      have hxO : (x : Vec d) ∈ O := by
        refine ⟨hcontained i hi, mem_iInter.mpr ?_⟩
        intro j hj
        exact Set.disjoint_left.mp (hdisj j.property) hj hi
      obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hO _ hxO
      let D := Metric.ball (x : Vec d) s
      have hnorm : vecEuclideanNorm ((x : Vec d) - p i) = ρ i := by
        apply le_antisymm ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le (hρ i).le).mp hi)
        by_contra hlt
        have hxi := (mem_euclideanBall_iff_vecEuclideanNorm_lt (hρ i)).mpr (lt_of_not_ge hlt)
        obtain ⟨y, hy, hyW⟩ := mem_closure_iff.mp x.property _
          (isOpen_euclideanBall (p i) (ρ i)) hxi
        have hyH : y ∈ H i := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (hρ i).le).mpr
          ((mem_euclideanBall_iff_vecEuclideanNorm_lt (hρ i)).mp hy).le
        exact hyW.2 (mem_iUnion.mpr ⟨i, hyH⟩)
      have hDW : D \ H i ⊆ W := by
        intro y hy
        have hyO := hsub hy.1
        refine ⟨hyO.1, fun hh => ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp hh
        by_cases hji : j = i
        · exact hy.2 (hji ▸ hj)
        · exact (mem_iInter.mp hyO.2 ⟨j, hji⟩) hj
      obtain ⟨A, B, hA, hxA, hB, hBn, hBD, hseg⟩ :=
        exists_segment_patch_outside_euclideanClosedBall (D := D)
          Metric.isOpen_ball (convex_ball _ _) (Metric.mem_ball_self hs) (hρ i) hnorm
      refine ⟨A, B, hA, hxA, hB, hBn, hBD.trans hDW, ?_⟩
      intro y hy b hb t ht
      exact hDW (hseg y hy.1 (fun hh => hy.2.2 (mem_iUnion.mpr ⟨i, hh⟩)) b hb t ht)
    · have hxO : (x : Vec d) ∈ (⋃ i, H i)ᶜ := hx
      obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hholes.isOpen_compl _ hxO
      let D := Metric.ball (x : Vec d) s
      obtain ⟨b, hbD, hbW⟩ := mem_closure_iff.mp x.property D Metric.isOpen_ball
        (Metric.mem_ball_self hs)
      refine ⟨D, D ∩ W, Metric.isOpen_ball, Metric.mem_ball_self hs,
        Metric.isOpen_ball.inter hW, ⟨b, hbD, hbW⟩, inter_subset_right, ?_⟩
      intro y hy b hb t ht
      have hs0 := sub_nonneg.mpr ht.2
      have hs1 := sub_add_cancel (1 : ℝ) t
      exact ⟨hV hy.2.1 hb.2.1 hs0 ht.1 hs1,
        hsub (convex_ball (x : Vec d) s hy.1 hb.1 hs0 ht.1 hs1)⟩
  choose A B hA hxA hB hBne hBW hseg using hlocal
  have hcov : closure W ⊆ ⋃ i, A i := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxA ⟨x, hx⟩⟩
  obtain ⟨I, hI⟩ := hcl.elim_finite_subcover A hA hcov
  refine ⟨↥I, inferInstance, fun i => A i.1 ∩ W, fun i => B i.1, ?_, ?_, ?_, ?_⟩
  · refine subset_antisymm (iUnion_subset fun _ => inter_subset_right) ?_
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hI (subset_closure hx))
    obtain ⟨hiI, hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hiI⟩, hix, hx⟩
  · intro i
    exact ⟨(hA i.1).inter hW, mem_closure_iff.mp i.1.property _ (hA i.1) (hxA i.1)⟩
  · exact fun i => ⟨hB i.1, hBne i.1, hBW i.1⟩
  · exact fun i => hseg i.1

private theorem ballMinusClosedBalls_diameter {d : ℕ} {ι : Type*}
    (z : Vec d) {R : ℝ} (hR : 0 < R) (p : ι → Vec d) (ρ : ι → ℝ)
    {x y : Vec d} (hx : x ∈ ballMinusClosedBalls z R p ρ)
    (hy : y ∈ ballMinusClosedBalls z R p ρ) : vecEuclideanNorm (y - x) ≤ 2 * R := by
  have hxr := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx.1
  have hyr := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy.1
  have heq : y - x = (y - z) + -(x - z) := by abel
  rw [heq]
  exact (vecEuclideanNorm_add_le _ _).trans (by rw [vecEuclideanNorm_neg]; linarith)

/-- The squared mean-centered (L^2) estimate on a connected ball with finitely many
pairwise disjoint, strictly interior round obstacles. The constant may depend on
the full geometry, including the widths of the gaps. -/
theorem exists_poincare_sq_on_ballMinusClosedBalls {d : ℕ} {ι : Type*} [Fintype ι]
    (z : Vec d) {R : ℝ} (hR : 0 < R) (p : ι → Vec d) (ρ : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i)
    (hcontained : ∀ i, euclideanClosedBall (p i) (ρ i) ⊆ euclideanBall z R)
    (hdisj : Pairwise fun i j => Disjoint (euclideanClosedBall (p i) (ρ i))
      (euclideanClosedBall (p j) (ρ j)))
    (hconn : IsPreconnected (ballMinusClosedBalls z R p ρ))
    (hne : (ballMinusClosedBalls z R p ρ).Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1Function (ballMinusClosedBalls z R p ρ),
      (∫ x in ballMinusClosedBalls z R p ρ,
        (u x - integralAverage (ballMinusClosedBalls z R p ρ) u) ^ 2) ≤
      C * R ^ 2 * ∫ x in ballMinusClosedBalls z R p ρ, vecNormSq (u.grad x) := by
  let W := ballMinusClosedBalls z R p ρ
  have hW : IsOpen W := (isOpen_euclideanBall _ _).sdiff
    (isClosed_iUnion_of_finite fun _ => isClosed_euclideanClosedBall _ _)
  have hWfin : volume W < ∞ :=
    (measure_mono Set.sdiff_subset).trans_lt (volume_euclideanBall_ne_top z hR.le).lt_top
  obtain ⟨κ, hκ, A, B, hcov, hA, hB, hseg⟩ :=
    exists_segment_cover_ballMinusClosedBalls z hR p ρ hρ hcontained hdisj
  obtain ⟨C, hC, h⟩ := Poincare.exists_poincare_sq_of_segment_cover hW hconn
    (hW.measure_pos _ hne) hWfin A B hcov (fun i => (hA i).1) (fun i => (hA i).2)
    (fun i => (hB i).1.measurableSet) (fun i => (hB i).1.measure_pos _ (hB i).2.1)
    (fun i => (hB i).2.2) hseg (fun _ hx _ hy => ballMinusClosedBalls_diameter z hR p ρ hx hy)
  have hscale : C / R ^ 2 * R ^ 2 = C := by field_simp
  exact ⟨C / R ^ 2, by positivity, fun u => by simpa only [hscale] using h u⟩

/-- Critical Sobolev–Poincaré for a connected ball with finitely many separated,
strictly interior round holes. The constant is allowed to depend on the fixed geometry. -/
theorem exists_critical_sobolev_poincare_on_ballMinusClosedBalls {d : ℕ} (hd : 3 ≤ d)
    {ι : Type} [Fintype ι] (z : Vec d) {R : ℝ} (hR : 0 < R)
    (p : ι → Vec d) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hcontained : ∀ i, euclideanClosedBall (p i) (ρ i) ⊆ euclideanBall z R)
    (hdisj : Pairwise fun i j => Disjoint (euclideanClosedBall (p i) (ρ i))
      (euclideanClosedBall (p j) (ρ j)))
    (hconn : IsPreconnected (ballMinusClosedBalls z R p ρ))
    (hne : (ballMinusClosedBalls z R p ρ).Nonempty) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ u : H1Function (ballMinusClosedBalls z R p ρ),
      eLpNormOn (ballMinusClosedBalls z R p ρ) (ENNReal.ofReal (sobolevConjugate d 2))
        (fun x => u x - integralAverage (ballMinusClosedBalls z R p ρ) u) ≤
      C * euclideanFieldELpNormOn (ballMinusClosedBalls z R p ρ) 2 u.grad := by
  let W := ballMinusClosedBalls z R p ρ
  have hW : IsOpen W := (isOpen_euclideanBall _ _).sdiff
    (isClosed_iUnion_of_finite fun _ => isClosed_euclideanClosedBall _ _)
  have hWfin : volume W < ∞ :=
    (measure_mono Set.sdiff_subset).trans_lt (volume_euclideanBall_ne_top z hR.le).lt_top
  obtain ⟨κ, hκ, A, B, hcov, hA, hB, hseg⟩ :=
    exists_segment_cover_ballMinusClosedBalls z hR p ρ hρ hcontained hdisj
  exact Poincare.exists_critical_sobolev_of_segment_cover hd hW hconn
    (hW.measure_pos _ hne) hWfin A B hcov (fun i => (hA i).1) (fun i => (hA i).2)
    (fun i => (hB i).1.measurableSet) (fun i => (hB i).1.measure_pos _ (hB i).2.1)
    (fun i => (hB i).2.2) hseg (mul_pos (by norm_num) hR)
    (fun _ hx _ hy => ballMinusClosedBalls_diameter z hR p ρ hx hy)

end IsotropicDrift.Foundations
