/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import Mathlib.Topology.LocallyFinite
import IsotropicDrift.Proofs.FixedObstacle.Decision
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Nat.Find

/-!
# Existence of insertion outcomes for locally finite higher balls
-/

public section

open Filter Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem eBall_eq_euclideanBall {x : PDE.Vec d} {r : ℝ} (hr : 0 < r) :
    eBall x r = PDE.euclideanBall x r :=
  Set.ext fun _ => (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm

theorem norm_sub_eq_radius_of_mem_frontier {B : LBall d} {q : PDE.Vec d}
    (hq : q ∈ frontier B.ball) : PDE.vecEuclideanNorm (q - B.center) = B.radius := by
  have hc : Continuous (fun x => PDE.vecEuclideanNorm (x - B.center)) :=
    PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  have hsub : closure B.ball ⊆ closedEBall B.center B.radius :=
    closure_minimal (fun x hx => show PDE.vecEuclideanNorm (x - B.center) ≤ B.radius from
      le_of_lt hx) (isClosed_le hc continuous_const)
  have hle := hsub (frontier_subset_closure hq)
  have hnot : q ∉ B.ball := by
    have hb : IsOpen B.ball := isOpen_eBall _ _
    rw [frontier, hb.interior_eq] at hq
    exact hq.2
  exact le_antisymm hle (le_of_not_gt hnot)

theorem mem_frontier_of_mem_frontier_ball {higher : Set (LBall d)} {B : LBall d}
    {p : PDE.Vec d} (hB : B ∈ higher) (hp : p ∈ frontier B.ball)
    (hn : p ∉ ballsUnion higher) : p ∈ frontier (ballsUnion higher) := by
  rw [frontier, (isOpen_ballsUnion higher).interior_eq]
  exact ⟨closure_mono (fun x hx => mem_ballsUnion.mpr ⟨B, hB, hx⟩)
    (frontier_subset_closure hp), hn⟩

theorem exists_ball_of_mem_frontier {higher : Set (LBall d)}
    (hloc : LocallyFinite fun B : higher => B.val.ball) {q : PDE.Vec d}
    (hq : q ∈ frontier (ballsUnion higher)) : ∃ B ∈ higher, q ∈ frontier B.ball := by
  have hu : ballsUnion higher = ⋃ B : higher, B.val.ball := by
    ext x
    simp only [mem_ballsUnion, mem_iUnion, Subtype.exists, exists_prop]
  have hq' := frontier_subset_closure hq
  rw [hu, hloc.closure_iUnion] at hq'
  obtain ⟨B, hB⟩ := mem_iUnion.mp hq'
  refine ⟨B, B.property, ?_⟩
  have hball : IsOpen B.val.ball := isOpen_eBall _ _
  rw [frontier, hball.interior_eq]
  refine ⟨hB, fun hx => ?_⟩
  rw [frontier, (isOpen_ballsUnion higher).interior_eq] at hq
  exact hq.2 (mem_ballsUnion.mpr ⟨B, B.property, hx⟩)

private theorem exists_frontier_in_eBall_of_crossing {U : Set (PDE.Vec d)} (hU : IsOpen U)
    {z x y : PDE.Vec d} {r : ℝ} (hr : 0 < r) (hx : x ∈ eBall z r) (hxU : x ∈ U)
    (hy : y ∈ eBall z r) (hyU : y ∉ U) :
    ∃ p ∈ eBall z r, p ∈ frontier U := by
  by_contra! h
  have hcover : eBall z r ⊆ U ∪ (closure U)ᶜ := by
    intro p hp
    specialize h p hp
    rw [frontier, hU.interior_eq, Set.mem_sdiff, not_and_or] at h
    exact h.symm.imp (fun hh => not_not.mp hh) id
  have hconn : IsPreconnected (eBall z r) := by
    rw [eBall_eq_euclideanBall hr]
    exact (PDE.convex_euclideanBall z r).isPreconnected
  rcases hconn.subset_or_subset hU isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hcover with hs | hs
  · exact hyU (hs hy)
  · exact hs hx (subset_closure hxU)

theorem exists_singleton_admissible (hd : 1 ≤ d) {higher : Set (LBall d)}
    (hloc : LocallyFinite fun B : higher => B.val.ball)
    {z : PDE.Vec d} {ρ t : ℝ} (hρ : 0 < ρ) (ht : t ≤ 2.50)
    (hnot : ¬ eBall z (t * ρ) ⊆ ballsUnion higher)
    (hnear : ∃ y ∈ ballsUnion higher, PDE.vecEuclideanNorm (z - y) < 6 * ρ) :
    ∃ J : Finset (LBall d), J.card = 1 ∧ IsAdmissibleStratum higher z ρ J := by
  obtain ⟨y, hyU, hy⟩ := hnear
  obtain ⟨x, hx, hxU⟩ := not_subset.mp hnot
  have hx' : x ∈ eBall z (6 * ρ) :=
    (show PDE.vecEuclideanNorm (x - z) < t * ρ from hx).trans_le
      (mul_le_mul_of_nonneg_right (ht.trans (by norm_num)) hρ.le)
  have hy' : y ∈ eBall z (6 * ρ) := by
    simpa only [eBall, mem_ofPred_eq, PDE.vecEuclideanNorm_sub_comm y] using hy
  obtain ⟨q, hq, hqU⟩ := exists_frontier_in_eBall_of_crossing (isOpen_ballsUnion higher)
    (mul_pos (by norm_num) hρ) hy' hyU hx' hxU
  obtain ⟨B, hB, hqB⟩ := exists_ball_of_mem_frontier hloc hqU
  classical
  refine ⟨{B}, Finset.card_singleton B, ?_, ?_, q, ?_, ?_⟩
  · simpa only [Finset.card_singleton] using hd
  · simpa only [Finset.coe_singleton, singleton_subset_iff] using hB
  · exact ⟨hqU, mem_iInter₂.mpr fun C hC => (Finset.mem_singleton.mp hC).symm ▸ hqB⟩
  · rw [Finset.card_singleton, pow_one]
    exact (show PDE.vecEuclideanNorm (q - z) < 6 * ρ from hq).trans
      (mul_lt_mul_of_pos_right (by norm_num) hρ)

theorem isClosed_sphereStratum (U : Set (PDE.Vec d)) (J : Finset (LBall d)) :
    IsClosed (sphereStratum U J) :=
  isClosed_frontier.inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_frontier)

theorem stratum_has_nearest {U : Set (PDE.Vec d)} {J : Finset (LBall d)}
    {z q : PDE.Vec d} (hq : q ∈ sphereStratum U J) :
    ∃ p ∈ sphereStratum U J, ∀ x ∈ sphereStratum U J,
      PDE.vecEuclideanNorm (p - z) ≤ PDE.vecEuclideanNorm (x - z) := by
  let R := PDE.vecEuclideanNorm (q - z)
  let W := sphereStratum U J ∩ closedEBall z R
  have hC : Continuous (fun x => PDE.vecEuclideanNorm (x - z)) :=
    PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  have hclosed : IsClosed W := (isClosed_sphereStratum _ _).inter
    (isClosed_le hC continuous_const)
  have hsub : W ⊆ Metric.closedBall z R := fun x hx =>
    Metric.mem_closedBall.mpr ((PDE.norm_le_vecEuclideanNorm (x - z)).trans hx.2)
  have hcompact : IsCompact W := (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn
    (show W.Nonempty from ⟨q, hq, show PDE.vecEuclideanNorm (q - z) ≤ R from le_rfl⟩) hC.continuousOn
  refine ⟨p, hp.1, fun x hx => ?_⟩
  by_cases hl : PDE.vecEuclideanNorm (x - z) ≤ R
  · exact hmin (show x ∈ W from ⟨hx, hl⟩)
  · exact hp.2.trans (le_of_not_ge hl)

theorem exists_outcome_of_not_swallowed (hd : 1 ≤ d) {t : ℝ} {higher : Set (LBall d)}
    {c : LBall d} (hc : 0 < c.radius) (ht : t ≤ 2.50)
    (hloc : LocallyFinite fun B : higher => B.val.ball)
    (hnot : ¬ eBall c.center (t * c.radius) ⊆ ballsUnion higher) :
    ∃ Q : Retained d, IsInsertionOutcome t higher c Q := by
  classical
  by_cases hfar : ∀ y ∈ ballsUnion higher, 6 * c.radius ≤ PDE.vecEuclideanNorm (c.center - y)
  · exact ⟨⟨c.dilate t, ∅⟩, rfl, hnot, Or.inl ⟨hfar, rfl⟩⟩
  · push Not at hfar
    obtain ⟨J₁, hcard₁, hJ₁⟩ := exists_singleton_admissible hd hloc hc ht hnot hfar
    let P (m : ℕ) := ∃ J : Finset (LBall d),
      J.card = m ∧ IsAdmissibleStratum higher c.center c.radius J
    have hP : P 1 := ⟨J₁, hcard₁, hJ₁⟩
    obtain ⟨J, hcard, hJ⟩ := Nat.findGreatest_spec hd hP
    obtain ⟨q, hq, _⟩ := hJ.2.2
    obtain ⟨p, hp, hmin⟩ := stratum_has_nearest hq
    refine ⟨⟨⟨c.label, p, (12 ^ J.card + 3) * c.radius⟩, J⟩,
      rfl, hnot, Or.inr ⟨hfar, hJ, ?_, hp, hmin, rfl⟩⟩
    intro I hI
    exact (Nat.le_findGreatest (P := P) hI.1 ⟨I, rfl, hI⟩).trans_eq hcard.symm

end IsotropicDrift.Construction
