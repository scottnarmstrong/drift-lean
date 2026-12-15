/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovariance.Motion
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Proofs.FixedObstacle.Covariance
import IsotropicDrift.Proofs.Enlargement.Covariance
import IsotropicDrift.Proofs.Fill.QuotientCovariance
import IsotropicDrift.Foundations.RunObligations.HoleCovariance

/-!
# The obstacles, holes and enlargements of a moved hierarchy (Section 11)

The holes with their root generations, the old obstacle, the fixed obstacle of the holes, the
dilated families `𝒲_i` (Proposition `p.enlargement`(d)) and the quotient distances
(Lemma `l.quotient`(c)) commute with `x ↦ O x + z`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

namespace UpdCovMotion

variable {d : ℕ} (g : UpdCovMotion d)

/-! ### Labelled balls -/

theorem lbRadius (B : LBall d) : (mapBall g.T B).radius = B.radius := by
  unfold mapBall
  rfl

theorem lbCenter (B : LBall d) : (mapBall g.T B).center = g.T B.center := by
  unfold mapBall
  rfl

theorem lbGeneration (B : LBall d) :
    (mapBall g.T B).label.generation = B.label.generation := by
  unfold mapBall mapLabel
  rfl

theorem image_ball (B : LBall d) : g.T '' B.ball = (mapBall g.T B).ball := by
  unfold LBall.ball
  rw [g.image_eBall, g.lbCenter, g.lbRadius]

theorem image_ballsUnion (Bs : Set (LBall d)) :
    g.T '' ballsUnion Bs = ballsUnion (mapBall g.T '' Bs) := by
  unfold ballsUnion
  rw [image_iUnion₂, biUnion_image]
  exact iUnion₂_congr fun B _ => g.image_ball B

theorem toLabel_mapBall (B : LBall d) :
    LBall.toLabel (mapBall g.T B) = g.lab (LBall.toLabel B) := by
  unfold LBall.toLabel
  rw [g.lbCenter, g.lbRadius, g.lbGeneration]
  rfl

theorem image_toLabel_mapBall (Bs : Set (LBall d)) :
    LBall.toLabel '' (mapBall g.T '' Bs) = g.lab '' (LBall.toLabel '' Bs) := by
  rw [image_image, image_image]
  exact image_congr fun B _ => g.toLabel_mapBall B

theorem nominalList_lab (H : Set (Label d)) :
    nominalList (g.lab '' H) = mapBall g.T '' nominalList H := by
  unfold nominalList
  rw [image_image, image_image]
  rfl

theorem holeList_lab (H : Set (Label d)) :
    holeList (g.lab '' H) = mapBall g.T '' holeList H := by
  unfold holeList
  rw [image_image, image_image]
  rfl

theorem ballsSet_lab (Us : Set (Label d)) : ballsSet (g.lab '' Us) = g.T '' ballsSet Us := by
  unfold ballsSet
  rw [image_iUnion₂, biUnion_image]
  refine iUnion₂_congr fun β _ => ?_
  rw [g.image_eBall]
  rfl

theorem obstacleSet_lab (Us : Set (Label d)) :
    obstacleSet (g.lab '' Us) = g.T '' obstacleSet Us := by
  unfold obstacleSet
  rw [g.ballsSet_lab, g.image_closure]

theorem image_connectedComponentIn (W : Set (Vec d)) {x : Vec d} (hx : x ∈ W) :
    g.T '' connectedComponentIn W x = connectedComponentIn (g.T '' W) (g.T x) :=
  g.T.image_connectedComponentIn hx

/-! ### Hierarchies with bounded generations -/

variable {H : Set (Label d)} {n : ℕ}

private theorem gen_nominal (hn : ∀ β ∈ H, β.generation ≤ n) :
    ∀ B ∈ nominalList H, B.label.generation ≤ n := by
  rintro _ ⟨β, hβ, rfl⟩
  exact hn β hβ

private theorem gen_holeList (hn : ∀ β ∈ H, β.generation ≤ n) :
    ∀ B ∈ holeList H, B.label.generation ≤ n := by
  rintro _ ⟨β, hβ, rfl⟩
  exact hn β hβ

theorem obstacleBalls_nominal (hn : ∀ β ∈ H, β.generation ≤ n) (t : ℝ) :
    obstacleBalls t (nominalList (g.lab '' H)) =
      mapBall g.T '' obstacleBalls t (nominalList H) := by
  rw [g.nominalList_lab]
  exact obstacleBalls_map_homeomorph g.T g.norm_T_sub t _ n (gen_nominal hn)

theorem obstacleBalls_holeList (hn : ∀ β ∈ H, β.generation ≤ n) (t : ℝ) :
    obstacleBalls t (holeList (g.lab '' H)) = mapBall g.T '' obstacleBalls t (holeList H) := by
  rw [g.holeList_lab]
  exact obstacleBalls_map_homeomorph g.T g.norm_T_sub t _ n (gen_holeList hn)

theorem oldBalls_lab (p : ConstructionParams d) (hn : ∀ β ∈ H, β.generation ≤ n) :
    oldBalls p (g.lab '' H) = g.lab '' oldBalls p H := by
  unfold oldBalls retainedLabels
  rw [g.obstacleBalls_nominal hn, g.image_toLabel_mapBall]

theorem holeBalls_lab (p : ConstructionParams d) (hn : ∀ β ∈ H, β.generation ≤ n) :
    holeBalls p (g.lab '' H) = g.lab '' holeBalls p H := by
  unfold holeBalls retainedLabels
  rw [g.obstacleBalls_holeList hn, g.image_toLabel_mapBall]

theorem oldObstacle_lab (p : ConstructionParams d) (hn : ∀ β ∈ H, β.generation ≤ n) :
    oldObstacle p (g.lab '' H) = g.T '' oldObstacle p H := by
  unfold oldObstacle oldObstacleSet fixedObstacle
  rw [g.obstacleBalls_nominal hn, g.image_ballsUnion]

theorem Vext_lab (p : ConstructionParams d) (hn : ∀ β ∈ H, β.generation ≤ n) :
    Vext p (g.lab '' H) = g.T '' Vext p H := by
  unfold Vext
  rw [g.oldObstacle_lab p hn, g.image_compl, g.image_closure]

theorem holes_lab (p : ConstructionParams d) (hn : ∀ β ∈ H, β.generation ≤ n) :
    holes p (g.lab '' H) = g.hole '' holes p H := by
  change holeSet (mapLabel g.T '' H) = _
  rw [holeSet_image g.T g.norm_T_sub H n hn]
  rfl

theorem hole_mem_holes {p : ConstructionParams d} (hn : ∀ β ∈ H, β.generation ≤ n) {D : Hole d} :
    g.hole D ∈ holes p (g.lab '' H) ↔ D ∈ holes p H := by
  rw [g.holes_lab p hn, g.hole.injective.mem_set_image]

private theorem higherUnion_map (Bs : Set (LBall d)) (k : ℕ) :
    higherUnion (mapBall g.T '' Bs) k = g.T '' higherUnion Bs k := by
  unfold higherUnion
  rw [g.image_ballsUnion]
  congr 1
  ext B
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hk⟩
    exact ⟨A, ⟨hA, by rwa [g.lbGeneration] at hk⟩, rfl⟩
  · rintro ⟨A, ⟨hA, hk⟩, rfl⟩
    exact ⟨⟨A, hA, rfl⟩, by rwa [g.lbGeneration]⟩

private theorem mapBall_injective : Function.Injective (mapBall (d := d) g.T) := by
  intro A B h
  have h' := congrArg (mapBall g.T.symm) h
  have e (C : LBall d) : mapBall g.T.symm (mapBall g.T C) = C := by
    cases C with
    | mk β x r => cases β; simp [mapBall, mapLabel]
  rwa [e, e] at h'

private theorem isRootIn_map (Bs : Set (LBall d)) (U : Set (Vec d)) (R : LBall d) :
    IsRootIn (mapBall g.T '' Bs) (g.T '' U) (mapBall g.T R) ↔ IsRootIn Bs U R := by
  unfold IsRootIn IsRootBall
  refine and_congr g.mapBall_injective.mem_set_image (and_congr ?_ ?_)
  · rw [g.higherUnion_map, g.lbGeneration, g.lbCenter, g.lbRadius, ← g.image_eBall,
      ← image_inter g.T.injective, image_eq_empty]
  · rw [← g.image_ball, image_subset_image_iff g.T.injective]

private theorem hasRootGeneration_map (Bs : Set (LBall d)) (D : Hole d) (k : ℕ) :
    HasRootGeneration (mapBall g.T '' Bs) (g.hole D) k ↔ HasRootGeneration Bs D k := by
  constructor
  · rintro ⟨R, hR, hc, hr, hk⟩
    obtain ⟨A, hA, rfl⟩ := hR.1
    refine ⟨A, (g.isRootIn_map _ _ _).mp hR, g.T.injective ?_, ?_, ?_⟩
    · rwa [g.lbCenter] at hc
    · rwa [g.lbRadius] at hr
    · rwa [g.lbGeneration] at hk
  · rintro ⟨R, hR, hc, hr, hk⟩
    refine ⟨mapBall g.T R, (g.isRootIn_map _ _ _).mpr hR, ?_, ?_, ?_⟩
    · rw [g.lbCenter, ← hc]
      rfl
    · rw [g.lbRadius]
      exact hr
    · rw [g.lbGeneration]
      exact hk

theorem holeGen_hole (p : ConstructionParams d) (hn : ∀ β ∈ H, β.generation ≤ n) (D : Hole d) :
    holeGen p (g.lab '' H) (g.hole D) = holeGen p H D := by
  unfold holeGen holeRootGen
  rw [g.obstacleBalls_holeList hn]
  congr 1
  ext k
  exact g.hasRootGeneration_map _ _ _

theorem dilatedBalls_lab (p : ConstructionParams d) (m : ℕ) (H : Set (Label d)) (i : Fin 8) :
    dilatedBalls p m (g.lab '' H) i = g.lab '' dilatedBalls p m H i := by
  unfold dilatedBalls
  rw [← g.image_toLabel_mapBall]
  refine congrArg (LBall.toLabel '' ·) ?_
  refine wBalls_map_homeomorph g.T g.O.mulVecLin (fun x y => g.T_sub x y) (fun x => ?_) m H i
  exact g.norm_O x

theorem dilatedSet_lab (p : ConstructionParams d) (m : ℕ) (H : Set (Label d)) (i : Fin 8) :
    dilatedSet p m (g.lab '' H) i = g.T '' dilatedSet p m H i := by
  unfold dilatedSet
  rw [g.dilatedBalls_lab, g.ballsSet_lab]

/-! ### Quotient distances -/

/-- A family of closed balls described by a property of labels, moved by the motion. -/
theorem quotientDist_move {F F' : Set (Vec d × ℝ)}
    (hF : F' = (fun b : Vec d × ℝ => (g.T b.1, b.2)) '' F) (x y : Vec d) :
    quotientDistBalls F' (g.T x) (g.T y) = quotientDistBalls F x y := by
  rw [hF]
  exact fill_quotientDistBalls_map g.T g.norm_T_sub F x y

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
