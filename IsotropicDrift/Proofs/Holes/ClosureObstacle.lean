/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
public import Homogenization.Geometry.SignedPermutation
public import PDEFoundation.Ambient.Matrix
import IsotropicDrift.Proofs.Holes.ClosureAdmissible
import IsotropicDrift.Proofs.Holes.ReflectionTiles
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.TileLocality
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reflected fixed obstacles
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
variable {n : ℕ} {H HQ : Set (Label d)} {L : Set (LBall d)} {A t : ℝ}

private theorem admissible_subfamily (hH : IsAdmissibleHierarchy S n H) (hsub : HQ ⊆ H) :
    IsAdmissibleHierarchy S n HQ := by
  refine ⟨⟨fun β hβ => hH.1.1 β (hsub hβ), ?_⟩,
    fun β hβ γ hγ => hH.2.1 β (hsub hβ) γ (hsub hγ),
    fun β hβ => hH.2.2.1 β (hsub hβ), ?_⟩
  · intro W hW
    exact (hH.1.2 W hW).subset fun _ hβ => ⟨hsub hβ.1, hβ.2⟩
  · intro k y
    exact (Set.encard_le_encard (show
      {β ∈ HQ | β.generation = k ∧ β.center ∈ cube y (S.r k)} ⊆
        {β ∈ H | β.generation = k ∧ β.center ∈ cube y (S.r k)} from
      fun _ hβ => ⟨hsub hβ.1, hβ.2⟩)).trans (hH.2.2.2 k y)

private theorem reflected_ball_in_tile {y : PDE.Vec d} {h : ℝ} {β : Label d}
    (ε : Fin d → SignType) (hb : eBall β.center (K.rSep * β.radius) ⊆ cube y h) :
    eBall (reflectPoint y h ε β.center) (K.rSep * β.radius) ⊆
      cube (fun i => y i + (ε i : ℝ) * h) h := by
  intro x hx
  have hx' : reflectPoint y h ε x ∈ eBall β.center (K.rSep * β.radius) := by
    change PDE.vecEuclideanNorm (reflectPoint y h ε x - β.center) < _
    rw [← reflectPoint_preserves_euclidean_dist y h ε, reflectPoint_involutive]
    exact hx
  have hm := reflectPoint_image_cube y h ε (hb hx')
  rwa [reflectPoint_involutive] at hm

private theorem member_reach_in_tile {y : PDE.Vec d} {h : ℝ}
    (hSep : (2 * 12 ^ d + 4) * (2 * cAttach d) ≤ K.rSep)
    (hA : A ≤ 2 * cAttach d) (hH : IsAdmissibleHierarchy S n HQ)
    (hm : ∀ β ∈ HQ, eBall β.center (K.rSep * β.radius) ⊆ cube y h)
    (hL : IsRescaledList HQ A L)
    (ε : Fin d → SignType) {B : LBall d} (hB : B ∈ mapBall (reflectPoint y h ε) '' L) :
    eBall B.center ((2 * 12 ^ d + 3) * B.radius) ⊆
      cube (fun i => y i + (ε i : ℝ) * h) h := by
  obtain ⟨b, hb, rfl⟩ := hB
  obtain ⟨hbHQ, _, hbr, hbc⟩ := hL.2 b hb
  let f := reflectPoint y h ε
  let C : ℝ := 2 * 12 ^ d + 3
  have hC : 0 ≤ C := by unfold C; positivity
  have hrad := (hH.1.1 b.label hbHQ).1.le
  apply Subset.trans _ (reflected_ball_in_tile ε (hm b.label hbHQ))
  intro x hx
  change PDE.vecEuclideanNorm (x - f b.center) < C * b.radius at hx
  change PDE.vecEuclideanNorm (x - f b.label.center) < K.rSep * b.label.radius
  calc
    _ ≤ PDE.vecEuclideanNorm (x - f b.center) +
        PDE.vecEuclideanNorm (f b.center - f b.label.center) := euclidean_dist_triangle _ _ _
    _ < C * b.radius + A * b.label.radius :=
      add_lt_add_of_lt_of_le hx
        ((reflectPoint_preserves_euclidean_dist y h ε _ _).trans_le hbc)
    _ ≤ C * (A * b.label.radius) + A * b.label.radius :=
      add_le_add (mul_le_mul_of_nonneg_left hbr hC) le_rfl
    _ = ((C + 1) * A) * b.label.radius := by ring
    _ ≤ K.rSep * b.label.radius := by
      have h₁ := mul_le_mul_of_nonneg_left hA (show 0 ≤ C + 1 by positivity)
      have h₂ : C + 1 = 2 * 12 ^ d + 4 := by unfold C; ring
      rw [h₂] at h₁ ⊢
      exact mul_le_mul_of_nonneg_right (h₁.trans hSep) hrad

private theorem fixedObstacle_reflectPoint {y : PDE.Vec d} {h : ℝ}
    (hL : IsRescaledList HQ A L)
    (hP : ∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
      IsAdmissibleHierarchy S n (mapLabel (PDE.matVecMul R) '' HQ) ∧
        obstacleBalls t (mapBall (PDE.matVecMul R) '' L) =
          mapBall (PDE.matVecMul R) '' obstacleBalls t L)
    (hT : ∀ (H' : Set (Label d)) (L' : Set (LBall d)),
      IsAdmissibleHierarchy S n H' → IsRescaledList H' A L' → ∀ v : PDE.Vec d,
        obstacleBalls t (mapBall (· + v) '' L') = mapBall (· + v) '' obstacleBalls t L')
    (ε : Fin d → SignType) :
    fixedObstacle t (mapBall (reflectPoint y h ε) '' L) =
      reflectPoint y h ε '' fixedObstacle t L := by
  obtain ⟨R, v, hR, he⟩ := reflectPoint_as_signedPermutation y h ε
  let f := PDE.matVecMul R
  have hf : ∀ a b, PDE.vecEuclideanNorm (f a - f b) = PDE.vecEuclideanNorm (a - b) := by
    intro a b
    have hd := reflectPoint_preserves_euclidean_dist y h ε a b
    rw [he] at hd
    change PDE.vecEuclideanNorm ((f a + v) - (f b + v)) = _ at hd
    rwa [show (f a + v) - (f b + v) = f a - f b by abel] at hd
  have hfinj : Function.Injective f := by
    intro a b hab
    apply (reflectPoint_involutive y h ε).injective
    rw [he]
    exact congrArg (· + v) hab
  obtain ⟨hPH, hPL⟩ := hP R hR
  have htrans := hT _ _ hPH (mapBall_rescaled hfinj hf hL) v
  have hcomp (Bs : Set (LBall d)) :
      mapBall (· + v) '' (mapBall f '' Bs) = mapBall (reflectPoint y h ε) '' Bs := by
    rw [Set.image_image, he]
    rfl
  have hob : obstacleBalls t (mapBall (reflectPoint y h ε) '' L) =
      mapBall (reflectPoint y h ε) '' obstacleBalls t L := by
    rw [← hcomp L, htrans, hPL, hcomp]
  change ballsUnion (obstacleBalls t _) = _ '' ballsUnion (obstacleBalls t L)
  rw [hob]
  exact ballsUnion_mapBall (reflectPoint_involutive y h ε).surjective
    (reflectPoint_preserves_euclidean_dist y h ε) _

/-- Conditional on `fixed_obstacle_attached`, `fixed_ball_reach`, `fixed_decision_reach`, `fixed_translate`, and `fixed_permute` (unproved):
**`l.closure`, reflected obstacle** (Section 7). -/
theorem closure_obstacle_of_fixed_locality_and_covariance (hd : 3 ≤ d)
    (hAttached : ForFixedLists d fun _ _ S _ H _ L t =>
      (∀ c ∈ L, {Q ∈ retained t L | Q.ball.label = c.label}.Subsingleton) ∧
      (∀ Q ∈ retained t L, ∃ c ∈ L, Q.ball.label = c.label ∧
        (Q.ball = c.dilate t ∨ Q.ball.center ∈
          frontier (ballsUnion (higherRetained t L c.label.generation)))) ∧
      IsAttachedUnion S H 0 (obstacleBalls t L) ∧
      ∀ Q ∈ retained t L,
        (IsRootBall (obstacleBalls t L) Q.ball ↔ ∃ c ∈ L, Q.ball = c.dilate t) ∧
        (IsRootBall (obstacleBalls t L) Q.ball ↔ Q.parents = ∅))
    (hReach : ForFixedLists d fun _ _ _ _ _ _ L t => ∀ c ∈ L, ∀ Q ∈ retained t L,
      Q.ball.label = c.label → Q.ball.ball ⊆ eBall c.center ((2 * 12 ^ d + 3) * c.radius))
    (hDecision : ForFixedLists d fun _ _ S n _ A L t => ∀ (H' : Set (Label d)) (L' : Set (LBall d)),
      IsAdmissibleHierarchy S n H' → IsRescaledList H' A L' → ∀ c ∈ L, c ∈ L' →
      ballsMeeting (eBall c.center (2 * 12 ^ d * c.radius))
          (higherRetained t L c.label.generation) =
        ballsMeeting (eBall c.center (2 * 12 ^ d * c.radius))
          (higherRetained t L' c.label.generation) →
      {Q ∈ retained t L | Q.ball.label = c.label} =
        {Q ∈ retained t L' | Q.ball.label = c.label})
    (hTranslate : ForFixedLists d fun _ _ S n H _ L t => ∀ v : PDE.Vec d,
      IsAdmissibleHierarchy S n (mapLabel (· + v) '' H) ∧
        obstacleBalls t (mapBall (· + v) '' L) = mapBall (· + v) '' obstacleBalls t L)
    (hPermute : ForFixedLists d fun _ _ S n H _ L t => ∀ R : PDE.Mat d,
      Homogenization.IsSignedPermutationMatrix R →
      IsAdmissibleHierarchy S n (mapLabel (PDE.matVecMul R) '' H) ∧
        obstacleBalls t (mapBall (PDE.matVecMul R) '' L) =
          mapBall (PDE.matVecMul R) '' obstacleBalls t L) :
    ForClosureLists d fun _ _ _ _ y h HQ => ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cAttach d →
      ∀ L : Set (LBall d), IsRescaledList HQ A L → ∀ t : ℝ, 1.05 ≤ t → t ≤ 2.50 →
      fixedObstacle t (reflectedList y h L) =
        ⋃ ε : Fin d → SignType, reflectPoint y h ε '' fixedObstacle t L := by
  let C : ℝ := (2 * 12 ^ d + 4) * (2 * cAttach d)
  have hsep : ForHierarchyScales d fun K _ _ => max 1 C ≤ K.rSep :=
    forHierarchyScales_of_threshold (max 1 C) fun _ h _ _ _ => ⟨0, fun _ _ => h⟩
  have hReflection := closure_admissible hd
  apply (hsep.and (hReflection.and (hAttached.and (hReach.and
    (hDecision.and (hTranslate.and hPermute)))))).mono
  intro K α S ⟨hSep, hRef, hF, hR, hD, hT, hP⟩ n H hH y h hh HQ hHQ hm hCount
    A hA₁ hA₂ L hL t ht₁ ht₂
  have hQ := admissible_subfamily hH hHQ
  have hFull := hRef n H hH y h hh HQ hHQ hm hCount
  have hrSep : 0 < K.rSep := zero_lt_one.trans_le ((le_max_left _ _).trans hSep)
  have hCenter (β : Label d) (hβ : β ∈ HQ) : β.center ∈ cube y h :=
    hm β hβ (eBall_center_mem (mul_pos hrSep (hQ.1.1 β hβ).1))
  let f (ε : Fin d → SignType) := reflectPoint y h ε
  let G (ε : Fin d → SignType) := mapLabel (f ε) '' HQ
  let M (ε : Fin d → SignType) := mapBall (f ε) '' L
  have hTile (ε : Fin d → SignType) : IsAdmissibleHierarchy S n (G ε) :=
    admissible_subfamily hFull (fun β hβ => mem_iUnion.mpr ⟨ε, hβ⟩)
  have hTileList (ε : Fin d → SignType) : IsRescaledList (G ε) A (M ε) :=
    mapBall_rescaled (reflectPoint_involutive y h ε).injective
      (reflectPoint_preserves_euclidean_dist y h ε) hL
  have hAllList : IsRescaledList (reflectedLabels y h HQ) A (⋃ ε, M ε) :=
    reflectPoint_rescaled hh hCenter hL
  have hFixed := hF n _ hFull A hA₁ hA₂ _ hAllList t ht₁ ht₂
  have hLocal ε := hF n _ (hTile ε) A hA₁ hA₂ _ (hTileList ε) t ht₁ ht₂
  have hCover ε (b : LBall d) (hb : b ∈ M ε) :=
    member_reach_in_tile ((le_max_right 1 C).trans hSep) hA₂ hQ hm hL ε hb
  have hContain :
      fixedObstacle t (⋃ ε, M ε) = ⋃ ε, fixedObstacle t (M ε) := by
    apply fixedObstacle_iUnion_of_tile_locality
      (E := fun b => eBall b.center (2 * 12 ^ d * b.radius))
      (reflected_cubes_disjoint y hh) n
    · intro ε b hb
      exact (hTile ε).1.1 b.label ((hTileList ε).2 b hb).1 |>.2.2
    · intro ε b hb
      have hr := ((hTile ε).1.1 b.label ((hTileList ε).2 b hb).1).1.le.trans
        ((hTileList ε).2 b hb).2.1
      exact (eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by linarith : (2 * 12 ^ d : ℝ) ≤
        2 * 12 ^ d + 3) hr)).trans (hCover ε b hb)
    · intro Q hQ
      obtain ⟨b, hb, he, _⟩ := hFixed.2.1 Q hQ
      obtain ⟨ε, hb⟩ := mem_iUnion.mp hb
      exact ⟨ε, b, hb, he⟩
    · intro ε Q hQ
      obtain ⟨b, hb, he, _⟩ := (hLocal ε).2.1 Q hQ
      exact ⟨b, hb, he⟩
    · intro ε b hb Q hQ he
      exact (hR n _ hFull A hA₁ hA₂ _ hAllList t ht₁ ht₂ b
        (mem_iUnion.mpr ⟨ε, hb⟩) Q hQ he).trans (hCover ε b hb)
    · intro ε b hb
      exact hD n _ hFull A hA₁ hA₂ _ hAllList t ht₁ ht₂ _
        (M ε) (hTile ε) (hTileList ε) b (mem_iUnion.mpr ⟨ε, hb⟩) hb
  change fixedObstacle t (⋃ ε, M ε) = _
  rw [hContain]
  congr 1
  funext ε
  exact fixedObstacle_reflectPoint hL (hP n HQ hQ A hA₁ hA₂ L hL t ht₁ ht₂)
    (fun H' L' hH' hL' v => (hT n H' hH' A hA₁ hA₂ L' hL' t ht₁ ht₂ v).2) ε

end IsotropicDrift.Construction

end
