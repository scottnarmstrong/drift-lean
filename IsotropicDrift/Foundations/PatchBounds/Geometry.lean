/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.HoleGeometry
import IsotropicDrift.Foundations.PatchCore.WeightGeometry
import IsotropicDrift.Foundations.PatchCore.CutoffSupport
import IsotropicDrift.Foundations.PatchCore.CutoffGeometry
import IsotropicDrift.Foundations.PatchCore.LiftGeometry
import IsotropicDrift.Foundations.PatchCore.ObstacleBoundary
import IsotropicDrift.Proofs.Enlargement.ScaleBounds
import IsotropicDrift.Proofs.GeometryLinks.Links
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Separation
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.HolesAreComponents
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# The geometry of the compact correction

The geometric facts of the proof of Lemma `l.patch` (Section 11) used by the two
bounds: the hole `D`, the other holes meeting `B_{1.4}`, their annuli `A_j⁺`, root generations and
the fixed obstacle `K`.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace IsotropicDrift.Foundations.PatchBounds

open Construction PDE PatchCore

variable {d : ℕ}

/-- The other holes of `H` that meet `B_{1.4}(D)` (Section 11, the index set `I`). -/
@[expose] def patchNeighbors (p : ConstructionParams d) (H : Set (Label d))
    (D : Hole d) : Set (Hole d) :=
  {D' ∈ holes p H | D' ≠ D ∧ (D'.carrier ∩ eBall D.rootCenter (1.4 * D.rootRadius)).Nonempty}

/-- The geometric facts of Section 11 at the hole `D` of the hierarchy `H` at
stage `n`. It is a conclusion, proved in `patch_geometry`. -/
structure PatchGeometry (p : ConstructionParams d) (n : ℕ) (H : Set (Label d)) (D : Hole d) :
    Prop where
  finite : (patchNeighbors p H D).Finite
  notMem : D ∉ patchNeighbors p H D
  hole : ∀ j ∈ insert D (patchNeighbors p H D), j ∈ holes p H
  radius_pos : ∀ j ∈ holes p H, 0 < j.rootRadius
  carrier_sub : D.carrier ⊆ eBall D.rootCenter (1.01 * D.rootRadius)
  ball_sub : ∀ j ∈ insert D (patchNeighbors p H D),
    eBall j.rootCenter (1.62 * j.rootRadius) ⊆ eBall D.rootCenter (1.65 * D.rootRadius)
  support : ∀ j ∈ insert D (patchNeighbors p H D),
    tsupport (holeCutoff p H j) ⊆ eBall j.rootCenter (1.39 * j.rootRadius)
  gen : ∀ j ∈ insert D (patchNeighbors p H D), holeGen p H j ∈ Finset.Icc 9 (n + 1)
  gen_lt : ∀ j ∈ patchNeighbors p H D, holeGen p H j < holeGen p H D
  stage : 8 ≤ n
  separated : ∀ i ∈ insert D (patchNeighbors p H D), ∀ j ∈ insert D (patchNeighbors p H D),
    i ≠ j → holeGen p H i = holeGen p H j →
      Disjoint (clearAplus i.rootCenter i.rootRadius) (clearAplus j.rootCenter j.rootRadius)
  fixed : IsFixedObstacleBalls p n (holeBalls p H)
  clear : ∀ j ∈ insert D (patchNeighbors p H D),
    ClearHyp p n (holeBalls p H) j.rootCenter j.rootRadius (holeGen p H j)
  small : ∀ j ∈ insert D (patchNeighbors p H D), ∀ β ∈ holeBalls p H,
    (closure (eBall β.center β.radius) ∩ clearAplus j.rootCenter j.rootRadius).Nonempty →
      β.radius ≤ etaExt d * (j.rootRadius / 200)
  const_on_component : ∀ j ∈ holes p H, ∀ D' ∈ holes p H,
    ∃ b : ℝ, EqOn (holeCutoff p H j) (fun _ => b) D'.carrier
  one_on : EqOn (holeCutoff p H D) (fun _ => 1) D.carrier
  zero_on : ∀ D' ∈ holes p H, D' ≠ D → ∀ x ∈ D'.carrier,
    (∏ᶠ j ∈ patchNeighbors p H D, (1 - holeCutoff p H j x)) * holeCutoff p H D x = 0
  disjoint_support : ∀ i ∈ patchNeighbors p H D, ∀ j ∈ patchNeighbors p H D, i ≠ j →
    holeGen p H i = holeGen p H j →
      Disjoint (tsupport (holeCutoff p H i)) (tsupport (holeCutoff p H j))
  const_support : ∀ i ∈ holes p H, ∀ j : Hole d, holeGen p H i < holeGen p H j →
    EqOn (holeCutoff p H j) (fun _ => holeCutoff p H j i.rootCenter)
      (tsupport (holeCutoff p H i))
  carrier_balls : (⋃ D' ∈ holes p H, D'.carrier) = ballsSet (holeBalls p H)
  null : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ obstacleSet (holeBalls p H) →
    x ∈ ballsSet (holeBalls p H)
  vext : (obstacleSet (holeBalls p H))ᶜ ⊆ Vext p H

private theorem etaExt_pos (hd : 3 ≤ d) : 0 < etaExt d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hc : 0 < cRad d := cRad_pos d
  unfold etaExt cZero
  positivity

private theorem patch_gHole_small (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => gHole S ≤ etaExt d / 200 := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  obtain ⟨N, hN⟩ := enlargement_gHole_threshold (d := d) (K := K) hα
    (div_pos (etaExt_pos hd) (show (0 : ℝ) < 200 by norm_num))
  exact ⟨N, hN⟩

/-- Roots of the same generation are far apart (Section 11, l.hierarchy(a)). -/
private theorem patch_root_separation (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, D' ≠ D →
        holeRootGen H D = holeRootGen H D' →
          4 * (D.rootRadius + D'.rootRadius) ≤
            vecEuclideanNorm (D.rootCenter - D'.rootCenter) := by
  have hsep : ForHierarchyScales d fun K α S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cRad d * cAttach d → ∀ L : Set (LBall d), IsRescaledList H A L →
        (∀ c ∈ L, ∀ c' ∈ L, c.label ≠ c'.label → c.label.generation = c'.label.generation →
          (K.rSep / A - 1) * (c.radius + c'.radius) ≤
            vecEuclideanNorm (c.center - c'.center)) ∧
        100 * (2 * cRad d * cAttach d) ≤ K.rSep := by
    apply forHierarchyScales_of_threshold (100 * (2 * cRad d * cAttach d))
    intro K hSep α _ _
    have hA₀ : 0 ≤ 2 * cRad d * cAttach d :=
      mul_nonneg (mul_nonneg (by norm_num) (cRad_pos d).le)
        (zero_le_one.trans (one_le_cAttach d))
    obtain ⟨N, hN⟩ := hierarchy_separation_threshold (α := α) (K := K) hd
      ((le_mul_of_one_le_left hA₀ (by norm_num : (1 : ℝ) ≤ 100)).trans hSep)
    exact ⟨N, fun S hS n H hH A hA hAm L hL => ⟨(hN S hS n H hH A hA hAm L hL).2, hSep⟩⟩
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (holeGen_spec hd) (ForHierarchyScales.and (holes_are_components hd)
      hsep)))
  intro K α S ⟨hRoots, hGen, hComp, hSep⟩ n H hH D hD D' hD' hne heq
  have hrad : (5 : ℝ) ≤ cRad d := by
    unfold cRad
    have hpow : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
    linarith only [hpow]
  have hAttach : cRad d ≤ cAttach d :=
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  obtain ⟨⟨β, hβ, hc, hr, hg⟩, _, hin, _⟩ := hRoots n H hH D hD
  obtain ⟨⟨β', hβ', hc', hr', hg'⟩, _, hin', _⟩ := hRoots n H hH D' hD'
  have hgen : β.generation = holeRootGen H D := (hGen n H hH D hD).2 _ hg
  have hgen' : β'.generation = holeRootGen H D' := (hGen n H hH D' hD').2 _ hg'
  have hp := (hH.1.1 β hβ).1
  have hp' := (hH.1.1 β' hβ').1
  have hR : 0 < D.rootRadius := by
    rw [hr]; exact mul_pos (by norm_num) (mul_pos (cRad_pos d) hp)
  have hR' : 0 < D'.rootRadius := by
    rw [hr']; exact mul_pos (by norm_num) (mul_pos (cRad_pos d) hp')
  have hlab : β ≠ β' := by
    intro he
    have hcent : D.rootCenter = D'.rootCenter := by rw [hc, hc', he]
    have h1 : D.rootCenter ∈ D.carrier := hin (eBall_center_mem hR)
    have h2 : D.rootCenter ∈ D'.carrier := hcent ▸ hin' (eBall_center_mem hR')
    obtain ⟨hcar, hinj⟩ := (hComp n H hH).1
    obtain ⟨x, hx, hxe⟩ : D.carrier ∈ components (fixedObstacle 2.50 (holeList H)) :=
      hcar ▸ mem_image_of_mem _ hD
    obtain ⟨y, hy, hye⟩ : D'.carrier ∈ components (fixedObstacle 2.50 (holeList H)) :=
      hcar ▸ mem_image_of_mem _ hD'
    have hcarrier : D.carrier = D'.carrier := by
      rw [← hxe] at h1 ⊢
      rw [← hye] at h2 ⊢
      exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    exact hne (hinj hD' hD hcarrier.symm)
  let A : ℝ := 3 * cRad d
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith only [hrad]
  have hAm : A ≤ 2 * cRad d * cAttach d := by
    have h : (3 : ℝ) ≤ 2 * cAttach d := by linarith only [hrad, hAttach]
    have := mul_le_mul_of_nonneg_left h (cRad_pos d).le
    dsimp only [A]
    linarith only [this]
  let c : LBall d := ⟨β, D.rootCenter, D.rootRadius⟩
  let c' : LBall d := ⟨β', D'.rootCenter, D'.rootRadius⟩
  have hmem : ∀ b ∈ ({c, c'} : Set (LBall d)), b = c ∨ b = c' := fun b hb => by
    simpa only [mem_insert_iff, mem_singleton_iff] using hb
  have hentry : ∀ (γ : Label d), γ ∈ H → ∀ (x : Vec d) (ρ : ℝ), x = γ.center →
      ρ = 3 * (cRad d * γ.radius) →
      γ ∈ H ∧ γ.radius ≤ ρ ∧ ρ ≤ A * γ.radius ∧
        vecEuclideanNorm (x - γ.center) ≤ A * γ.radius := by
    intro γ hγ x ρ hx hρ
    have hpos := (hH.1.1 γ hγ).1
    refine ⟨hγ, ?_, ?_, ?_⟩
    · rw [hρ, ← mul_assoc]
      exact le_mul_of_one_le_left hpos.le (by linarith only [hrad])
    · rw [hρ, mul_assoc]
    · rw [hx, sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg (zero_le_one.trans hA1) hpos.le
  have hL : IsRescaledList H A ({c, c'} : Set (LBall d)) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb he
      rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl
      · rfl
      · exact (hlab he).elim
      · exact (hlab he.symm).elim
      · rfl
    · intro b hb
      rcases hmem b hb with rfl | rfl
      · exact hentry β hβ _ _ hc hr
      · exact hentry β' hβ' _ _ hc' hr'
  have h := (hSep n H hH A hA1 hAm _ hL).1 c (mem_insert _ _) c'
    (mem_insert_of_mem _ (mem_singleton _)) hlab (by
      change β.generation = β'.generation
      rw [hgen, hgen', heq])
  have hcoef : 4 ≤ K.rSep / A - 1 := by
    have hA0 : 0 < A := zero_lt_one.trans_le hA1
    have h5 : 5 * A ≤ K.rSep := by
      refine le_trans ?_ (hSep n H hH A hA1 hAm _ hL).2
      have h1 : (15 : ℝ) ≤ 200 * cAttach d := by linarith only [hrad, hAttach]
      have := mul_le_mul_of_nonneg_left h1 (cRad_pos d).le
      dsimp only [A]
      linarith only [this]
    have := (le_div_iff₀ hA0).mpr h5
    linarith only [this]
  exact (mul_le_mul_of_nonneg_right hcoef (add_nonneg hR.le hR'.le)).trans h

private theorem patch_ballsSet_retained (t : ℝ) (L : Set (LBall d)) :
    ballsSet (retainedLabels t L) = fixedObstacle t L := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, ⟨B, hB, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
    exact mem_ballsUnion_iff.mpr ⟨B, hB, hx⟩
  · intro hx
    obtain ⟨B, hB, hx⟩ := mem_ballsUnion_iff.mp hx
    exact mem_iUnion₂_of_mem (show B.toLabel ∈ retainedLabels t L from ⟨B, hB, rfl⟩) hx

/-- The geometric facts of the compact correction hold for all admissible hierarchy scales. -/
theorem patch_geometry (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S =>
      ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (H : Set (Label d)),
        IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
          PatchGeometry ⟨K, E, α, S, η, Lam⟩ n H D := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (ForHierarchyScales.and (holes_are_components hd)
    (ForHierarchyScales.and (patch_neighbors_finite hd)
    (ForHierarchyScales.and (neighbor_ball_subset_of_meets_patch_ball hd)
    (ForHierarchyScales.and (holeCutoff_tsupport_subset hd)
    (ForHierarchyScales.and (patch_clearHyp hd)
    (ForHierarchyScales.and (hole_gen_lt_and_radius_le_of_meets_patch_ball hd)
    (ForHierarchyScales.and (patch_root_separation hd)
    (ForHierarchyScales.and (patch_gHole_small hd)
    (ForHierarchyScales.and (holeCutoff_eqOn_holes hd)
    (ForHierarchyScales.and (patch_same_generation_disjoint_support hd)
    (ForHierarchyScales.and (holeCutoff_eqOn_tsupport_lower hd)
    (ForHierarchyScales.and (patch_fixedObstacle_ae_open hd) (obstacle_nesting hd))))))))))))))
  intro K α S ⟨hRoots, hComp, hFin, hNear, hSupp, hClear, hLt, hSep, hg, hEq, hDis, hLow,
    hNull, hNest⟩ E η Lam n H hH D hD
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hpos : ∀ j ∈ holeSet H, 0 < j.rootRadius := by
    intro j hj
    obtain ⟨⟨β, hβ, _, hr, _⟩, _⟩ := hRoots n H hH j hj
    rw [hr]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  have hole : ∀ j ∈ insert D (patchNeighbors p H D), j ∈ holeSet H := by
    rintro j (rfl | hj)
    exacts [hD, hj.1]
  have hfin : (patchNeighbors p H D).Finite := hFin n H hH D hD
  have hballs : ∀ j ∈ insert D (patchNeighbors p H D),
      eBall j.rootCenter (1.62 * j.rootRadius) ⊆
        eBall D.rootCenter (1.65 * D.rootRadius) := by
    rintro j (rfl | hj)
    · exact eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) (hpos _ hD).le)
    · have h := (hNear n H hH D hD j hj.1 hj.2.1 hj.2.2).2
      exact (eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) (hpos _ hj.1).le)).trans
        (h.trans (eBall_mono_radius _
          (mul_le_mul_of_nonneg_right (by norm_num) (hpos _ hD).le)))
  have hclear : ∀ j ∈ holeSet H,
      ClearHyp p n (holeBalls p H) j.rootCenter j.rootRadius (holeGen p H j) := fun j hj =>
    (hClear E η Lam n H hH j hj).2.1
  have hlt : ∀ j ∈ patchNeighbors p H D, holeGen p H j < holeGen p H D := by
    intro j hj
    refine (hLt n H hH D hD j hj.1 hj.2.1 (hj.2.2.mono (inter_subset_inter_right _ ?_))).1
    exact eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) (hpos _ hD).le)
  have hcar : (⋃ D' ∈ holeSet H, D'.carrier) = fixedObstacle 2.50 (holeList H) := by
    obtain ⟨he, _⟩ := (hComp n H hH).1
    apply Set.Subset.antisymm
    · refine iUnion₂_subset fun D' hD' => ?_
      obtain ⟨x, _, hx⟩ : D'.carrier ∈ components (fixedObstacle 2.50 (holeList H)) :=
        he ▸ mem_image_of_mem _ hD'
      rw [← hx]
      exact connectedComponentIn_subset _ _
    · intro x hx
      have : connectedComponentIn (fixedObstacle 2.50 (holeList H)) x ∈
          Hole.carrier '' holeSet H := he.symm ▸ ⟨x, hx, rfl⟩
      obtain ⟨D', hD', he'⟩ := this
      exact mem_iUnion₂_of_mem hD' (he' ▸ mem_connectedComponentIn hx)
  have hcarb : (⋃ D' ∈ holes p H, D'.carrier) = ballsSet (holeBalls p H) :=
    hcar.trans (patch_ballsSet_retained _ _).symm
  refine
    { finite := hfin
      notMem := fun h => h.2.1 rfl
      hole := hole
      radius_pos := hpos
      carrier_sub := (hRoots n H hH D hD).2.2.2
      ball_sub := hballs
      support := fun j hj => hSupp E η Lam n H hH j (hole j hj)
      gen := fun j hj => Finset.mem_Icc.mpr
        ⟨(hclear j (hole j hj)).2.1, (hclear j (hole j hj)).2.2.1⟩
      gen_lt := hlt
      stage := by
        have h := hclear D hD
        have h1 := h.2.1
        have h2 := h.2.2.1
        omega
      separated := ?_
      fixed := (hClear E η Lam n H hH D hD).1
      clear := fun j hj => hclear j (hole j hj)
      small := ?_
      const_on_component := ?_
      one_on := (hEq E η Lam n H hH D hD).1
      zero_on := ?_
      disjoint_support := fun i hi j hj hne heq =>
        hDis E η Lam n H hH i hi.1 j hj.1 hne.symm heq.symm
      const_support := fun i hi j hij => hLow E η Lam n H hH i hi j hij
      carrier_balls := hcarb
      null := hNull E η Lam n _ (hClear E η Lam n H hH D hD).1
      vext := ?_ }
  · intro i hi j hj hne heq
    have h := hSep n H hH i (hole i hi) j (hole j hj) hne.symm heq
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    change _ ∧ vecEuclideanNorm (x - i.rootCenter) < 1.62 * i.rootRadius at hx
    change _ ∧ vecEuclideanNorm (x - j.rootCenter) < 1.62 * j.rootRadius at hx'
    have ht := euclidean_dist_triangle i.rootCenter x j.rootCenter
    have hs : vecEuclideanNorm (i.rootCenter - x) = vecEuclideanNorm (x - i.rootCenter) := by
      rw [← neg_sub, vecEuclideanNorm_neg]
    rw [hs] at ht
    linarith only [h, ht, hx.2, hx'.2, hpos i (hole i hi), hpos j (hole j hj)]
  · intro j hj β hβ hm
    have h := (hClear E η Lam n H hH j (hole j hj)).2.2 β hβ hm
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right hg (hpos j (hole j hj)).le
    exact this.trans_eq (by ring)
  · intro j hj D' hD'
    by_cases h : D' = j
    · subst h
      exact ⟨1, (hEq E η Lam n H hH D' hD').1⟩
    · exact ⟨_, ((hEq E η Lam n H hH j hj).2 D' hD' h).1⟩
  · intro D' hD' hne x hx
    by_cases h : D' ∈ patchNeighbors p H D
    · have h1 : holeCutoff p H D' x = 1 := (hEq E η Lam n H hH D' hD').1 hx
      rw [finprod_mem_eq_finite_toFinset_prod _ hfin,
        Finset.prod_eq_zero (hfin.mem_toFinset.mpr h) (by rw [h1, sub_self]), zero_mul]
    · have hx14 : x ∉ eBall D.rootCenter (1.4 * D.rootRadius) := fun hx14 =>
        h ⟨hD', hne, ⟨x, hx, hx14⟩⟩
      have h0 : holeCutoff p H D x = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hs => hx14 ?_
        exact eBall_mono_radius _ (mul_le_mul_of_nonneg_right (by norm_num) (hpos _ hD).le)
          (hSupp E η Lam n H hH D hD hs)
      rw [h0, mul_zero]
  · change (obstacleSet (holeBalls p H))ᶜ ⊆ (closure (oldObstacleSet H))ᶜ
    refine compl_subset_compl.mpr (closure_mono ?_)
    exact ((hNest n H hH).2.1.trans (hNest n H hH).2.2).trans_eq hcarb

end IsotropicDrift.Foundations.PatchBounds
