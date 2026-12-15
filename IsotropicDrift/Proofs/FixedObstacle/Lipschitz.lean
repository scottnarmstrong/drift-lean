/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.FixedObstacle.Deletion
import IsotropicDrift.Proofs.FixedObstacle.Descent
import IsotropicDrift.Proofs.FixedObstacle.EarlierNormals
import IsotropicDrift.Proofs.FixedObstacle.Existence
import IsotropicDrift.Proofs.FixedObstacle.Retention
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import IsotropicDrift.Proofs.FixedObstacle.SphereGraph
import IsotropicDrift.Proofs.FixedObstacle.UniqueBirth
import IsotropicDrift.Foundations.GeomGram.SumDirection
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Lipschitz boundaries of fixed-obstacle components
-/

public section

open PDE Set Filter IsotropicDrift.Foundations
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem component_eq_ballsUnion {Bs : Set (LBall d)} {D : Set (Vec d)}
    (hpos : ∀ B ∈ Bs, 0 < B.radius) (hD : D ∈ components (ballsUnion Bs)) :
    D = ballsUnion {B ∈ Bs | B.ball ⊆ D} := by
  obtain ⟨x, _, rfl⟩ := hD
  ext y
  constructor
  · intro hy
    obtain ⟨B, hB, hyB⟩ := mem_ballsUnion.mp (connectedComponentIn_subset _ _ hy)
    have hBC : B.ball ⊆ connectedComponentIn (ballsUnion Bs) y :=
      (isPreconnected_eBall (hpos B hB)).subset_connectedComponentIn hyB
        (fun z hz => mem_ballsUnion.mpr ⟨B, hB, hz⟩)
    exact mem_ballsUnion.mpr ⟨B, ⟨hB, connectedComponentIn_eq hy ▸ hBC⟩, hyB⟩
  · intro hy
    obtain ⟨B, hB, hyB⟩ := mem_ballsUnion.mp hy
    exact hB.2 hyB

private theorem abs_sup'_diff_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : ι → Vec d → ℝ} {M : ℝ}
    (hφ : ∀ i x y, |φ i x - φ i y| ≤ M * vecEuclideanNorm (x - y)) (x y : Vec d) :
    |Finset.univ.sup' Finset.univ_nonempty (fun i => φ i x) -
      Finset.univ.sup' Finset.univ_nonempty (fun i => φ i y)| ≤ M * vecEuclideanNorm (x - y) := by
  let F (z : Vec d) := Finset.univ.sup' Finset.univ_nonempty (fun i => φ i z)
  have hf (x y : Vec d) : F x - F y ≤ M * vecEuclideanNorm (x - y) := by
    apply sub_le_iff_le_add.mpr
    unfold F
    apply Finset.sup'_le
    intro i hi
    have hle : φ i y ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => φ i y) :=
      Finset.le_sup' (fun i => φ i y) hi
    have hdiff := (le_abs_self (φ i x - φ i y)).trans (hφ i x y)
    linarith only [hle, hdiff]
  have h₁ := hf x y
  have h₂ := hf y x
  rw [vecEuclideanNorm_sub_comm y x] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂], h₁⟩

private theorem lipschitzBoundary_ballsUnion {Bs : Set (LBall d)}
    (hloc : LocallyFinite fun B : Bs => B.val.ball)
    (hpos : ∀ B ∈ Bs, 0 < B.radius)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : (d : ℝ) * ε ≤ 1 / 200)
    (hangle : ∀ B ∈ Bs, ∀ D ∈ Bs, B ≠ D → ∀ q ∈ frontier B.ball,
      q ∈ frontier D.ball → |vecDot (radialDir B.center q) (radialDir D.center q)| ≤ ε)
    (hd : 0 < d) : HasLipschitzBoundary (ballsUnion Bs) := by
  classical
  intro q hq
  let S := {B : Bs | q ∈ closure B.val.ball}
  have hcomp : S.Finite := hloc.closure.point_finite q
  let I := ↥S
  let b (i : I) : LBall d := i.val.val
  let : Fintype I := hcomp.fintype
  have hB (i : I) : b i ∈ Bs := i.val.property
  have hfront (i : I) : q ∈ frontier (b i).ball := by
    have hopen : IsOpen (b i).ball := isOpen_eBall _ _
    rw [frontier, hopen.interior_eq]
    exact ⟨i.property, fun hi => mem_frontier_outside (isOpen_ballsUnion _) hq
      (mem_ballsUnion.mpr ⟨b i, hB i, hi⟩)⟩
  have hinc (i : I) := norm_sub_eq_radius_of_mem_frontier (hfront i)
  have hne : Nonempty I := by
    obtain ⟨B, hB, hqB⟩ := exists_ball_of_mem_frontier hloc hq
    exact ⟨⟨⟨B, hB⟩, frontier_subset_closure hqB⟩⟩
  let v (i : I) := radialDir (b i).center q
  have hunit (i : I) : vecEuclideanNorm (v i) = 1 :=
    norm_radialDir_of_norm_eq (hpos _ (hB i)) (hinc i)
  have hp : Pairwise fun i j : I => |vecDot (v i) (v j)| ≤ ε := by
    intro i j hij
    exact hangle _ (hB i) _ (hB j) (fun he => hij (Subtype.ext (Subtype.ext he))) q
      (hfront i) (hfront j)
  let e := normalizedSum v
  obtain ⟨_, he, _⟩ := le_vecDot_normalizedSum_of_dim v hunit hε hp hsmall (by norm_num)
  have heDot (i : I) : 0 < vecDot (q - (b i).center) e := by
    have hdir := le_vecDot_normalizedSum_ninetyNine v hunit hε hp hsmall i
    have hpro := mul_pos (hpos _ (hB i)) ((div_pos (by norm_num)
      (Real.sqrt_pos.mpr (by exact_mod_cast hd))).trans_le hdir)
    have h := vecEuclideanNorm_mul_vecDot_radialDir (b i).center q e
    rw [hinc i, vecDot_comm e (q - (b i).center),
      vecDot_comm e (radialDir (b i).center q)] at h
    exact h ▸ hpro
  choose M φ hM hφ hwin using fun i : I => ball_subgraph_nhds (hpos _ (hB i)) he
    (hinc i) (heDot i)
  let F (x : Vec d) := Finset.univ.sup' Finset.univ_nonempty (fun i => φ i x)
  let C := Finset.univ.sup' Finset.univ_nonempty M
  have hall : ∀ᶠ x in 𝓝 q, ∀ i : I,
      (x ∈ (b i).ball ↔ vecDot x e < φ i (x - vecDot x e • e)) := eventually_all.mpr hwin
  have hex : ∀ᶠ x in 𝓝 q, ∀ B : Bs, q ∉ closure B.val.ball → x ∉ closure B.val.ball := by
    have h : ∀ᶠ x in 𝓝 q, x ∈ ⋂ (i : Bs) (_ : q ∉ closure i.val.ball), (closure i.val.ball)ᶜ :=
      hloc.closure.iInter_compl_mem_nhds (fun _ => isClosed_closure) q
    exact h.mono fun _ hx B hB' => mem_iInter₂.mp hx B hB'
  have hchart : ∀ᶠ x in 𝓝 q, (x ∈ ballsUnion Bs ↔ vecDot x e < F (x - vecDot x e • e)) := by
    filter_upwards [hall, hex] with x hx hxe
    change x ∈ ballsUnion Bs ↔ vecDot x e < Finset.univ.sup' _ _
    rw [Finset.lt_sup'_iff]
    constructor
    · intro hxU
      obtain ⟨B, hB', hxB⟩ := mem_ballsUnion.mp hxU
      have hqB : q ∈ closure B.ball := by
        by_contra hf
        exact hxe ⟨B, hB'⟩ hf (subset_closure hxB)
      let i : I := ⟨⟨B, hB'⟩, hqB⟩
      exact ⟨i, Finset.mem_univ _, (hx i).mp hxB⟩
    · rintro ⟨i, _, hi⟩
      exact mem_ballsUnion.mpr ⟨b i, hB i, (hx i).mpr hi⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hchart
  refine ⟨e, he, r, hr, C, F, ?_, ?_⟩
  · intro x y
    exact abs_sup'_diff_le (fun i a b => (hφ i a b).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' M (Finset.mem_univ i))
        (vecEuclideanNorm_nonneg _))) x y
  · intro x hx
    have hx' : dist x q < r := (norm_le_vecEuclideanNorm (x - q)).trans_lt hx
    exact hsub (Metric.mem_ball.mpr hx')

/-- **`p.fixed`(e)** (Section 7). -/
theorem fixed_lipschitz (hd : 3 ≤ d) :
    ForFixedLists d fun _ _ _ _ _ _ L t =>
      ∀ D ∈ components (fixedObstacle t L), HasLipschitzBoundary D := by
  apply forHierarchyScales_fixed_geometry
  intro K α S hsep hm hg hgs n H hH A _ hA L hL t ht ht' D hD
  let Bs := {B ∈ obstacleBalls t L | B.ball ⊆ D}
  have hpos (B : LBall d) (hB : B ∈ obstacleBalls t L) := retained_member_pos hd hH hL ht ht' hB
  have hBpos : ∀ B ∈ Bs, 0 < B.radius := fun B hB => hpos B hB.1
  have he : D = ballsUnion Bs := component_eq_ballsUnion hpos hD
  have hinj : Set.InjOn LBall.label (obstacleBalls t L) := by
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hl
    exact congrArg Retained.ball (retained_label_injOn hd hH hL hA ht ht' hsep hm hg hgs hP hQ hl)
  have hloc := locallyFinite_retained_of_injOn hd hH hL hA ht ht'
    (show Bs ⊆ obstacleBalls t L from fun _ h => h.1) (hinj.mono fun _ h => h.1)
  rw [he]
  refine lipschitzBoundary_ballsUnion hloc hBpos (ε := 5 * gHole S) (by positivity) (by linarith only [hgs, hg])
    ?_ (by omega)
  intro B hB B' hB' hne q hq hq'
  have forall_higher {C : LBall d} (hC : C ∈ obstacleBalls t L) : C ∈ higherRetained t L 0 := by
    have hβ := (retained_member_bounds hd hH hL hA ht ht' hC).1
    exact ⟨hC, (by omega : 0 < 9).trans_le (hH.1.1 _ hβ).2.1⟩
  have hsinj : Set.InjOn LBall.label (higherRetained t L 0) := hinj.mono fun _ h => h.1
  apply near_normal_dot_of_earlier_births hd hH hL hA ht ht' hsep hm hg.le
    ((small_gHole hg hgs).trans (by norm_num)) hsinj
    ?_ (forall_higher hB.1) (forall_higher hB'.1) hne hq hq'
  · rw [sub_self, vecEuclideanNorm_zero_vec]
    exact mul_nonneg (by positivity) (le_min (hBpos _ hB).le (hBpos _ hB').le)
  · intro c hc _ Q hQ hnear
    exact ((fixed_insertion_geometry hd hH hL hA ht ht' hsep hm hg hgs c hc).2 Q hQ hnear).2.1

end IsotropicDrift.Construction
