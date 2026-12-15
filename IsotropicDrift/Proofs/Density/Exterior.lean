/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GeometryInterface
import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.FixedObstacle.AttachedUnion
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Connected.Clopen

/-!
# Positive volume of the old-obstacle exterior

The old obstacle has bounded components separated by a positive distance.
Its open exterior therefore has positive volume, so an almost-everywhere
operator norm bound on that exterior has a nonnegative bound.
-/

public section

open PDE MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem closure_eBall_ne_univ (hd : 0 < d) (c : Vec d) (r : ℝ) :
    closure (eBall c r) ≠ univ := by
  let i : Fin d := ⟨0, hd⟩
  let x : Vec d := fun j => c j + (|r| + 1)
  have hc : Continuous (fun y : Vec d => vecEuclideanNorm (y - c)) :=
    continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  have hcl : closure (eBall c r) ⊆ {y | vecEuclideanNorm (y - c) ≤ r} :=
    closure_minimal (fun _ hy => (show vecEuclideanNorm (_ - c) < r from hy).le)
      (isClosed_le hc continuous_const)
  intro h
  have hx := hcl (show x ∈ closure (eBall c r) by rw [h]; exact mem_univ _)
  have hcoord := norm_le_pi_norm (x - c) i
  have hnorm := norm_le_vecEuclideanNorm (x - c)
  change |c i + (|r| + 1) - c i| ≤ ‖x - c‖ at hcoord
  rw [add_sub_cancel_left, abs_of_nonneg (by positivity)] at hcoord
  exact (not_le_of_gt (by linarith only [le_abs_self r] : r < |r| + 1)) (hcoord.trans (hnorm.trans hx))

private theorem exterior_nonempty_of_attached (hd : 0 < d)
    {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α} {Bs : Set (LBall d)}
    (hB : AttachedClauseII S Bs) (hR : ∀ R ∈ Bs, 1 ≤ R.radius) :
    (closure (ballsUnion Bs))ᶜ.Nonempty := by
  let W := ballsUnion Bs
  by_cases hW : W = ∅
  · rw [show ballsUnion Bs = ∅ from hW, closure_empty, compl_empty]
    exact ⟨0, mem_univ _⟩
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hW
  let D := connectedComponentIn W x
  let E := W \ D
  have hD : D ∈ components W := ⟨x, hx, rfl⟩
  have hDx : x ∈ D := mem_connectedComponentIn hx
  obtain ⟨R, hRin, _⟩ := (hB.1 D hD).1
  have hsep : D ×ˢ E ⊆ {z : Vec d × Vec d | 1 ≤ vecEuclideanNorm (z.1 - z.2)} := by
    rintro ⟨y, z⟩ ⟨hy, hzW, hzD⟩
    let D' := connectedComponentIn W z
    have hz : z ∈ D' := mem_connectedComponentIn hzW
    have hD' : D' ∈ components W := ⟨z, hzW, rfl⟩
    have hne : D ≠ D' := fun h => hzD (h ▸ hz)
    obtain ⟨R', hR'in, _⟩ := (hB.1 D' hD').1
    have h := hB.2 D hD D' hD' hne R R' hRin hR'in y hy z hz
    exact (show (1 : ℝ) ≤ 1.2 * min R.radius R'.radius from
      le_trans (by norm_num : (1 : ℝ) ≤ 1.2 * 1)
        (mul_le_mul_of_nonneg_left (le_min (hR R hRin.1) (hR R' hR'in.1)) (by norm_num))).trans h
  have hsep' : closure D ×ˢ closure E ⊆ {z : Vec d × Vec d | 1 ≤ vecEuclideanNorm (z.1 - z.2)} := by
    rw [← closure_prod_eq]
    exact closure_minimal hsep (isClosed_le continuous_const
      (continuous_vecEuclideanNorm.comp (continuous_fst.sub continuous_snd)))
  have hdis : Disjoint (closure D) (closure E) := by
    refine disjoint_left.2 fun y hD' hE' => ?_
    have h := hsep' (show (y, y) ∈ closure D ×ˢ closure E from ⟨hD', hE'⟩)
    change 1 ≤ vecEuclideanNorm (y - y) at h
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl] at h
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) h
  have hDE : D ∪ E = W := union_sdiff_cancel (connectedComponentIn_subset _ _)
  by_contra he
  have hWcl : closure W = univ := by
    exact compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp he)
  have hU : closure D ∪ closure E = univ := by rwa [← closure_union, hDE]
  have hcompl : closure D = (closure E)ᶜ := by
    ext y
    refine ⟨fun hy he => disjoint_left.mp hdis hy he, fun hy => ?_⟩
    exact (show y ∈ closure D ∪ closure E by rw [hU]; exact mem_univ _).resolve_right hy
  have hopen : IsOpen (closure D) := hcompl ▸ isClosed_closure.isOpen_compl
  have huniv := IsClopen.eq_univ ⟨isClosed_closure, hopen⟩ ⟨x, subset_closure hDx⟩
  apply closure_eBall_ne_univ hd R.center ((1 + 10 * Real.sqrt (gHole S)) * R.radius)
  exact univ_subset_iff.mp (huniv ▸ closure_mono ((hB.1 D hD).2 R hRin))

/-- The exterior on which the update controls the skew correction has positive volume. -/
theorem exterior_volume_pos (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ n H, IsAdmissibleHierarchy S n H →
      0 < volume ((closure (oldObstacleSet H))ᶜ) := by
  have hF := fixed_obstacle_attached hd
  unfold ForFixedLists at hF
  refine ForHierarchyScales.mono hF ?_
  intro K α S hfixed n H hH
  let Bs := obstacleBalls 2.50 (nominalList H)
  have hA : (1 : ℝ) ≤ 2 * cAttach d := by linarith only [one_le_cAttach d]
  have h := (hfixed n H hH 1 le_rfl hA _ (nominalList_isRescaledList hH.1) 2.50
    (by norm_num) le_rfl).2.2.1
  have hRad (R : LBall d) (hR : R ∈ Bs) : 1 ≤ R.radius := by
    obtain ⟨hlabel, hr, _, _⟩ := h.1.2 R hR
    have hScale (n : ℕ) : 1 ≤ S.r n := one_le_pow₀ (by norm_num)
    have hδ : 0 ≤ K.tau α := (K.tau_pos S.one_lt_alpha).le
    exact (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (hScale _) (mul_nonneg (by norm_num) hδ)) (hScale _)).trans
      ((hH.2.2.1 R.label hlabel).1) |>.trans hr
  exact isClosed_closure.isOpen_compl.measure_pos volume
    (exterior_nonempty_of_attached (by omega) h.2.2 hRad)

end IsotropicDrift.Construction

end
