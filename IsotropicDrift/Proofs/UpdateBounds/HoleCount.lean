/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Foundations.PatchCore.HoleGeometry
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# At most `n + 1` holes act at a point (Section 11)

The balls `B_{1.41 r_D}(x_D)` of the holes of one root generation are disjoint, and the root
generations of the holes of `ℋ_n` are at most `n`; so a sum over holes of functions supported in
these balls has at most `n + 1` nonzero terms at every point.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The holes of a stage are countable (locally finite). -/
theorem holes_countable {p : ConstructionParams d} {n : ℕ} {st : State d}
    (hG : UpdResGeom p n st) : (holes p st.labels).Countable := by
  have hsub : holes p st.labels ⊆ ⋃ k : ℕ, {D ∈ holes p st.labels |
      D.rootCenter ∈ Metric.ball (0 : PDE.Vec d) k} := by
    intro D hD
    obtain ⟨k, hk⟩ := exists_nat_gt (dist D.rootCenter (0 : PDE.Vec d))
    exact mem_iUnion.mpr ⟨k, hD, Metric.mem_ball.mpr hk⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun k => ?_)
  exact (hG.finite _ Metric.isBounded_ball).countable

/-- A sum over a set of terms which are nonzero for at most one index per value of `g ≤ n`. -/
theorem abs_finsum_mem_le {ι : Type*} {S : Set ι} {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) {g : ι → ℕ}
    {n : ℕ} (hg : ∀ i ∈ S, f i ≠ 0 → g i ≤ n)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, f i ≠ 0 → f j ≠ 0 → g i = g j → i = j)
    (hb : ∀ i ∈ S, |f i| ≤ A) : |∑ᶠ i ∈ S, f i| ≤ (n + 1) * A := by
  classical
  set T := S ∩ Function.support f with hT
  have hTfin : T.Finite := by
    refine Set.Finite.of_injOn (f := g) (t := Set.Iio (n + 1)) (fun i hi => ?_) ?_
      (Set.finite_Iio _)
    · exact Nat.lt_succ_of_le (hg i hi.1 hi.2)
    · intro i hi j hj hij
      exact hinj i hi.1 j hj.1 hi.2 hj.2 hij
  rw [← finsum_mem_inter_support, ← hT, finsum_mem_eq_finite_toFinset_sum _ hTfin]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcard : hTfin.toFinset.card ≤ n + 1 := by
    have hmap : Finset.card hTfin.toFinset ≤ (Finset.range (n + 1)).card := by
      refine Finset.card_le_card_of_injOn g (fun i hi => ?_) ?_
      · exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (hg i (hTfin.mem_toFinset.mp hi).1 (hTfin.mem_toFinset.mp hi).2)))
      · intro i hi j hj hij
        exact hinj i (hTfin.mem_toFinset.mp hi).1 j (hTfin.mem_toFinset.mp hj).1
          (hTfin.mem_toFinset.mp hi).2 (hTfin.mem_toFinset.mp hj).2 hij
    simpa using hmap
  calc ∑ i ∈ hTfin.toFinset, |f i| ≤ ∑ _i ∈ hTfin.toFinset, A :=
        Finset.sum_le_sum fun i hi => hb i (hTfin.mem_toFinset.mp hi).1
    _ = (hTfin.toFinset.card : ℝ) * A := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) + 1) * A := by
        refine mul_le_mul_of_nonneg_right ?_ hA
        exact_mod_cast hcard

private theorem meets_of_balls_overlap {D D' : Hole d}
    (hR' : 0 < D'.rootRadius) (hRle : D'.rootRadius ≤ D.rootRadius)
    (hD' : eBall D'.rootCenter D'.rootRadius ⊆ D'.carrier)
    {x : PDE.Vec d} (hx : x ∈ eBall D.rootCenter (1.41 * D.rootRadius))
    (hx' : x ∈ eBall D'.rootCenter (1.41 * D'.rootRadius)) :
    (D'.carrier ∩ eBall D.rootCenter (2.2 * D.rootRadius)).Nonempty := by
  let y := D'.rootCenter + (0.7 : ℝ) • (x - D'.rootCenter)
  have hy : y - D'.rootCenter = (0.7 : ℝ) • (x - D'.rootCenter) := add_sub_cancel_left _ _
  have hyx : y - x = (-0.3 : ℝ) • (x - D'.rootCenter) := by
    rw [show (-0.3 : ℝ) = 0.7 - 1 by norm_num, sub_smul, one_smul]
    dsimp only [y]
    abel
  change PDE.vecEuclideanNorm (x - D.rootCenter) < _ at hx
  change PDE.vecEuclideanNorm (x - D'.rootCenter) < _ at hx'
  refine ⟨y, hD' ?_, ?_⟩
  · change PDE.vecEuclideanNorm (y - D'.rootCenter) < _
    rw [hy, PDE.vecEuclideanNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7)]
    linarith only [hx', hR']
  · change PDE.vecEuclideanNorm (y - D.rootCenter) < _
    have ht := euclidean_dist_triangle y x D.rootCenter
    rw [hyx, PDE.vecEuclideanNorm_smul, abs_of_neg (by norm_num : (-0.3 : ℝ) < 0)] at ht
    linarith only [ht, hx, hx', hRle, hR']

/-- The balls `B_{1.41 r_D}(x_D)` of two holes of one root generation are disjoint (Section 11). -/
theorem same_generation_balls_disjoint (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, ∀ D' ∈ holeSet H, D' ≠ D → holeRootGen H D' = holeRootGen H D →
        Disjoint (eBall D.rootCenter (1.41 * D.rootRadius))
          (eBall D'.rootCenter (1.41 * D'.rootRadius)) := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (hole_roots hd)
    (Foundations.PatchCore.hole_gen_lt_and_radius_le_of_meets_patch_ball hd))
  intro K α S ⟨hRoots, hnear⟩ n H hH D hD D' hD' hne hgen
  obtain ⟨⟨β, hβ, _, hR, _⟩, _, hin, _⟩ := hRoots n H hH D hD
  obtain ⟨⟨β', hβ', _, hR', _⟩, _, hin', _⟩ := hRoots n H hH D' hD'
  have hpos : 0 < D.rootRadius := by
    rw [hR]
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β hβ).1)
  have hpos' : 0 < D'.rootRadius := by
    rw [hR']
    exact mul_pos (by norm_num) (mul_pos (cRad_pos d) (hH.1.1 β' hβ').1)
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  rcases le_total D'.rootRadius D.rootRadius with h | h
  · have hm := meets_of_balls_overlap hpos' h hin' hx hx'
    exact (ne_of_lt (hnear n H hH D hD D' hD' hne hm).1) hgen
  · have hm := meets_of_balls_overlap hpos h hin hx' hx
    exact (ne_of_lt (hnear n H hH D' hD' D hD hne.symm hm).1) hgen.symm

/-- The root generations of the holes of `ℋ_n` are at most `n`. -/
theorem holeRootGen_le (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ D ∈ holeSet H, holeRootGen H D ≤ n := by
  apply ForHierarchyScales.mono (hole_roots hd)
  intro K α S hRoots n H hH D hD
  obtain ⟨⟨β, hβ, _, _, hroot⟩, _⟩ := hRoots n H hH D hD
  exact (Nat.sInf_le hroot).trans (hH.1.1 β hβ).2.2

end IsotropicDrift.Construction

end
