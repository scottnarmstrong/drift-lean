/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Clearing.AnnularOperator
public import IsotropicDrift.Foundations.Extension.Density
import IsotropicDrift.Foundations.Clearing.RemovalGeometry
import IsotropicDrift.Proofs.Clearing.AnnularPadding
import IsotropicDrift.Proofs.Clearing.ClosedParents
import IsotropicDrift.Proofs.Clearing.CrescentInward
import IsotropicDrift.Proofs.Clearing.Localization
import IsotropicDrift.Proofs.Clearing.RetainedGeometry
import IsotropicDrift.Proofs.Clearing.Standing
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The processed crescents of the annular recursion

Each processed crescent is the shell of its ball with at most `d` older parent
balls removed (Section 8), hence its energy tests are limits of
ambient smooth functions (Section 8). -/

public section

open PDE Set MeasureTheory IsotropicDrift.Foundations
open IsotropicDrift.Foundations.Clearing

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Under the standing smallness assumptions the processed crescents of the
annular recursion have local inward directions. -/
theorem exists_clearing_annular_inward (hd : 3 ≤ d) :
    ∃ gMax : ℝ, 0 < gMax ∧
      ∀ (κ : KitConstants d) (p : ConstructionParams d), κ.Standing p →
        49 ≤ κ.RStar →
        κ.gStar ≤ 2 * cRad d * cAttach d * (3 : ℝ) ^ (-100 : ℝ) →
        κ.gStar ≤ (1000000 * ((d : ℝ) + 1))⁻¹ →
        κ.gStar ≤ gMax →
      ∀ (n : ℕ) (Bs : Set (Label d)), IsFixedObstacleBalls p n Bs →
      ∀ (x : Vec d) (R : ℝ) (k : ℕ), ClearHyp p n Bs x R k →
      ∀ F : Finset (Label d), (↑F : Set (Label d)) = labelsMeeting (clearAplus x R) Bs →
      ∀ i : annularProcessed F x R k,
        Extension.HasLocalInwardDirections (annularCrescent i) := by
  obtain ⟨γ, hγ, hInward⟩ := exists_clearing_crescent_inward d
  let gA := 1 / (1000 * (3 : ℝ) ^ (8 : ℝ))
  have hgA : 0 < gA := by
    dsimp [gA]
    positivity
  refine ⟨min γ (min gA (1 / 2)), lt_min hγ (lt_min hgA (by norm_num)), ?_⟩
  intro κ p hStand hRStar hg₁ hg₂ hgMax n Bs hBs x R k hClear F hF i
  have hR := hClear.1
  obtain ⟨hSep, hm, hg, hgs⟩ := fixed_geometry_bounds_of_standing hStand hRStar hg₁ hg₂
  obtain ⟨hBalls, hGap, hSpace⟩ := clearing_retained_spacing hd hBs hSep hm hg hgs
  have hgκ := hStand.2.2.2.1.trans hgMax
  have hgγ : gHole p.S ≤ γ := hgκ.trans (min_le_left _ _)
  have hgA' : gHole p.S ≤ gA := hgκ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgHalf : gHole p.S ≤ 1 / 2 :=
    hgκ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSmall := annular_retained_radius_le hd hBs hClear hgA'
  have hFB : (↑F : Set (Label d)) ⊆ Bs := fun a ha => by
    rw [hF] at ha
    exact ha.1
  have hpos (a : F) : 0 < a.val.radius := (hBalls a.val (hFB a.property)).1
  have hgen (a : F) : 9 ≤ a.val.generation := (hBalls a.val (hFB a.property)).2.1
  have hCover (a : Label d) (ha : a ∈ Bs)
      (hh : (euclideanClosedBall a.center a.radius ∩ clearAplus x R).Nonempty) :
      a ∈ F := by
    have hr := (hBalls a ha).1
    rw [← Finset.mem_coe, hF]
    obtain ⟨y, hy, hyA⟩ := hh
    rw [← clearing_closure_eBall hr] at hy
    obtain ⟨z, hzA, hzB⟩ := mem_closure_iff.mp hy (clearAplus x R) (isOpen_eAnnulus _ _ _) hyA
    exact ⟨ha, z, hzB, hzA⟩
  have hSub := clearing_annular_removal_support (x := x) hR F k hClear.2.1
    (fun a ha => (hBalls a (hFB ha)).1)
    (fun a ha b hb h => (hGap a (hFB ha) b (hFB hb) h).trans
      (mul_le_mul_of_nonneg_right hgHalf (hBalls b (hFB hb)).1.le))
    (fun a ha h => hSmall a (hFB ha) h)
  have hdis (a b : F) (hab : a ≠ b) (he : a.val.generation = b.val.generation) :
      Disjoint (euclideanBall a.val.center (2 * a.val.radius))
        (euclideanBall b.val.center (2 * b.val.radius)) := by
    have hsp := hSpace a.val (hFB a.property) b.val (hFB b.property)
      (fun h => hab (Subtype.ext h)) he
    have hlo := (show (2 : ℝ) ≤ κ.RStar by linarith only [hRStar]).trans hStand.2.2.1
    have htwo := (mul_le_mul_of_nonneg_right hlo (add_pos (hpos a) (hpos b)).le).trans hsp
    refine Set.disjoint_left.mpr fun y hya hyb => ?_
    have h₁ := (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos two_pos (hpos a))).mp hya
    have h₂ := (mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos two_pos (hpos b))).mp hyb
    have htri := vecEuclideanNorm_add_le (a.val.center - y) (y - b.val.center)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm a.val.center y] at htri
    linarith only [htri, htwo, h₁, h₂]
  have hdouble : euclideanBall i.val.val.center (2 * i.val.val.radius) ⊆ clearAplus x R :=
    ((euclideanBall_subset_euclideanClosedBall _ _).trans
      ((removal_processed_support (fun a : F => a.val.center) (fun a => a.val.radius)
        (fun a => a.val.generation) k (closure (clearA x R))).2 i.val i.property)).trans hSub
  obtain ⟨I, c, r, hI, hang, hpar⟩ := clearing_closed_parents_in_finite_family hd hBs hSep hm
    hg hgs hFB hCover i.val.property hdouble
  have hold := inter_olderObstacle_processed (p := fun a : F => a.val.center)
    (ρ := fun a => a.val.radius) (j := fun a => a.val.generation) (k := k)
    (S₀ := closure (clearA x R)) hpos hgen hdis i
  have h := hInward i.val.val.center i.val.val.radius (gHole p.S) (hpos i.val) hg.le hgγ I c r
    hI hang
  have he : annularCrescent i = euclideanBall i.val.val.center (2 * i.val.val.radius) \
      (euclideanClosedBall i.val.val.center i.val.val.radius ∪
        ⋃ l : I, euclideanClosedBall (c l) (r l)) := by
    have hB := hold.trans hpar
    ext y
    unfold annularCrescent
    refine and_congr_right fun hy => not_congr (or_congr_right ?_)
    have hy' := Set.ext_iff.mp hB y
    exact ⟨fun hh => (hy'.mp ⟨hy, hh⟩).2, fun hh => (hy'.mpr ⟨hy, hh⟩).2⟩
  rw [he]
  exact h

end IsotropicDrift.Construction
