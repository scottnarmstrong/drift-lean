/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
import IsotropicDrift.Proofs.UpdateRecords.Witness
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# Finitely many labels of an admissible hierarchy meet a bounded set (`p.records`(v), Section 13)

The centers of an admissible hierarchy are locally finite and the radii of the labels of the
finitely many generations `≤ n` are bounded (`d.hierarchy`(ii)), so only finitely many labels have
a ball meeting a bounded set.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem recMeas_one_le_cRad (d : ℕ) : 1 ≤ cRad d := by
  unfold cRad
  have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [hp]

/-- Only finitely many labels of an admissible hierarchy have a ball meeting a bounded set. -/
theorem labelsMeeting_finite {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    {n : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H) {V : Set (PDE.Vec d)}
    (hV : Bornology.IsBounded V) : (labelsMeeting V H).Finite := by
  obtain ⟨M, hM⟩ := hV.subset_closedBall (0 : PDE.Vec d)
  set B : ℝ := ∑ g ∈ Finset.range (n + 1), S.r (g - 1) ^ (-(2.25 * K.tau α)) * S.r g with hB
  have hterm : ∀ g, 0 ≤ S.r (g - 1) ^ (-(2.25 * K.tau α)) * S.r g := fun g =>
    mul_nonneg (Real.rpow_nonneg (hierarchy_radius_pos S _).le _) (hierarchy_radius_pos S g).le
  have hrad : ∀ β ∈ H, β.radius ≤ B := by
    intro β hβ
    have hgen : β.generation ≤ n := (hH.1.1 β hβ).2.2
    have h1 := (hH.2.2.1 β hβ).2
    have hpos := (hH.1.1 β hβ).1
    have h2 : β.radius ≤ cRad d * β.radius := le_mul_of_one_le_left hpos.le (recMeas_one_le_cRad d)
    calc β.radius ≤ S.r (β.generation - 1) ^ (-(2.25 * K.tau α)) * S.r β.generation :=
          h2.trans h1
      _ ≤ B := Finset.single_le_sum (f := fun g => S.r (g - 1) ^ (-(2.25 * K.tau α)) * S.r g)
          (fun g _ => hterm g) (Finset.mem_range.mpr (Nat.lt_succ_of_le hgen))
  refine (hH.1.2 (Metric.closedBall 0 (M + B)) Metric.isBounded_closedBall).subset ?_
  rintro β ⟨hβ, x, hx, hxV⟩
  refine ⟨hβ, ?_⟩
  have hxn : dist x 0 ≤ M := Metric.mem_closedBall.mp (hM hxV)
  have hd1 : dist β.center x ≤ PDE.vecEuclideanNorm (β.center - x) :=
    UpdateRecords.dist_le_euclidean _ _
  have hd2 : PDE.vecEuclideanNorm (β.center - x) = PDE.vecEuclideanNorm (x - β.center) :=
    PDE.vecEuclideanNorm_sub_comm _ _
  have hd3 : PDE.vecEuclideanNorm (x - β.center) < β.radius := hx
  have h4 := hrad β hβ
  rw [Metric.mem_closedBall]
  calc dist β.center 0 ≤ dist β.center x + dist x 0 := dist_triangle _ _ _
    _ ≤ M + B := by linarith only [hd1, hd2, hd3, h4, hxn]

end IsotropicDrift.Construction

end
