/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import PDEFoundation.Geometry.EuclideanBall.Topology
import IsotropicDrift.Foundations.UnitCore.OldBallSize
import IsotropicDrift.Foundations.UnitCore.RepairGeometry

/-!
# Observation distances and old ball sizes in repair

The bounds for the two uses of the capacitary decay claim in
Section 13, follow from (c), (d), and (T3). The point is
outside each candidate contracted to its nominal scale.
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations.UnitCore

open Construction

variable {d N J : ℕ}

/-- The exterior of the 1.01-candidate balls misses the original cores.
It gives the two core observation distances needed for the old radii
bound and for the cap on the profile. -/
theorem repair_observation_geometry {z : Vec d} {R s : ℝ} (hs : 4 < s)
    (y : Fin N → Vec d) (ρ : Fin N → ℝ) (c : Fin J → Vec d) (t : Fin J → ℝ)
    (f : Fin N → Fin J) (hρ : ∀ i, 0 < ρ i) (ht : ∀ j, 0 < t j)
    (hcore : ∀ i, euclideanBall (y i) (s * ρ i) ⊆ euclideanClosedBall (c (f i)) (t (f i))) :
    let W := euclideanBall z (2 * R)
    let X := W \ ⋃ j, euclideanBall (c j) (1.01 * t j)
    let Ω := W \ ⋃ i, euclideanClosedBall (y i) (3.5 * ρ i)
    X ⊆ Ω ∧ (∀ x ∈ X, ∀ j, x ≠ c j) ∧
    ∀ x ∈ X, ∀ i, s * ρ i ≤ vecEuclideanNorm (x - y i) ∧
      0.01 * t (f i) ≤ vecEuclideanNorm (x - y i) := by
  intro W X Ω
  have hdist (x : Vec d) (hx : x ∈ X) (i : Fin N) :
      s * ρ i ≤ vecEuclideanNorm (x - y i) ∧ 0.01 * t (f i) ≤ vecEuclideanNorm (x - y i) :=
    observation_distances_of_core_in_candidate
      (mul_pos ((by norm_num : (0 : ℝ) < 4).trans hs) (hρ i)) (ht (f i)) (hcore i)
      (fun hm => hx.2 (mem_iUnion.mpr ⟨f i, hm⟩))
  refine ⟨?_, ?_, hdist⟩
  · intro x hx
    refine ⟨hx.1, fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    have hle := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le
      (mul_nonneg (by norm_num) (hρ i).le)).mp hi
    have hlt := mul_lt_mul_of_pos_right hs (hρ i)
    linarith only [hle, (hdist x hx i).1, hlt, hρ i]
  · intro x hx j he
    exact hx.2 (mem_iUnion.mpr ⟨j, he ▸
      center_mem_euclideanBall (c j) (mul_pos (by norm_num) (ht j))⟩)

/-- The strict padding of the core still permits the line-92 cutoff size
condition, by the component size in (T3). -/
theorem old_radius_on_padded_core_collar {d : ℕ} (hd : 0 < d)
    {K : Set (Vec d)} {β : Label d} (hβ : 0 < β.radius)
    (hball : euclideanBall β.center (2.50 * β.radius) ⊆ K)
    {y : Vec d} {ρ : ℝ} (hρ : 0 < ρ)
    (hdiam : ∀ x ∈ K ∩ (euclideanClosedBall y (4 * ρ) \ euclideanBall y (2 * ρ)),
      ∀ v ∈ connectedComponentIn K x, ∀ w ∈ connectedComponentIn K x,
        vecEuclideanNorm (v - w) ≤ 0.00032 * ρ)
    (hmeet : (closedEBall β.center (2.10 * β.radius) ∩
      (euclideanBall y (1.14 * (3.501 * ρ)) \ euclideanClosedBall y (3.501 * ρ))).Nonempty) :
    2.10 * β.radius ≤ 0.0001 * (3.501 * ρ) := by
  obtain ⟨x, hxβ, hxcol⟩ := hmeet
  have hxK : x ∈ K := hball ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr
    ((show vecEuclideanNorm (x - β.center) ≤ 2.10 * β.radius from hxβ).trans_lt
      (by linarith only [hβ])))
  have h := four_mul_old_radius_le_of_component hd hβ hball hxβ
    (hdiam x ⟨hxK, padded_core_collar_subset hρ hxcol⟩)
  linarith only [h, hρ]

end IsotropicDrift.Foundations.UnitCore
