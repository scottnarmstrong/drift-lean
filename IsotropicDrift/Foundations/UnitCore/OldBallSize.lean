/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import PDEFoundation.Geometry.EuclideanBall.Topology

/-!
# Old ball sizes in a core annulus

The component diameter part of (T3) in Section 13, bounds
the radii of old labels whose closed 2.10-balls touch a core collar.
The inclusion of the 2.50-balls in the obstacle is p.fixed(b).
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations.UnitCore

open Construction

/-- The component diameter bounds four times the nominal label radius.
The two test points lie strictly in the 2.50-ball. -/
theorem four_mul_old_radius_le_of_component {d : ℕ} (hd : 0 < d)
    {K : Set (Vec d)} {β : Label d} (hβ : 0 < β.radius)
    (hball : euclideanBall β.center (2.50 * β.radius) ⊆ K)
    {x : Vec d} (hx : x ∈ closedEBall β.center (2.10 * β.radius)) {b : ℝ}
    (hdiam : ∀ y ∈ connectedComponentIn K x, ∀ y' ∈ connectedComponentIn K x,
      vecEuclideanNorm (y - y') ≤ b) : 4 * β.radius ≤ b := by
  classical
  let i : Fin d := ⟨0, hd⟩
  let e : Vec d := Pi.single i 1
  have he : vecEuclideanNorm e = 1 := by
    have hs : vecNormSq e = 1 := by
      rw [vecNormSq_eq_sum_sq, Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e, hj]
      · simp
    rw [vecEuclideanNorm, hs, Real.sqrt_one]
  let v : Vec d := (2 * β.radius) • e
  let z₁ := β.center + v
  let z₂ := β.center - v
  have hv : vecEuclideanNorm v = 2 * β.radius := by
    rw [show v = (2 * β.radius) • e from rfl, vecEuclideanNorm_smul, he, mul_one,
      abs_of_nonneg (by positivity)]
  let A := euclideanBall β.center (2.50 * β.radius)
  have hA (y : Vec d) : y ∈ A ↔ vecEuclideanNorm (y - β.center) < 2.50 * β.radius :=
    mem_euclideanBall_iff_vecEuclideanNorm_lt (mul_pos (by norm_num) hβ)
  have hxA : x ∈ A := (hA x).mpr
    ((show vecEuclideanNorm (x - β.center) ≤ 2.10 * β.radius from hx).trans_lt
      (by linarith only [hβ]))
  have hz₁ : z₁ ∈ A := (hA z₁).mpr (by
    rw [show z₁ - β.center = v from add_sub_cancel_left _ _, hv]
    linarith only [hβ])
  have hz₂ : z₂ ∈ A := (hA z₂).mpr (by
    rw [vecEuclideanNorm_sub_comm, show β.center - z₂ = v from sub_sub_cancel _ _, hv]
    linarith only [hβ])
  have hcomp : A ⊆ connectedComponentIn K x :=
    (convex_euclideanBall _ _).isPreconnected.subset_connectedComponentIn hxA hball
  have hz : z₁ - z₂ = (4 * β.radius) • e := by
    ext j
    change β.center j + 2 * β.radius * e j - (β.center j - 2 * β.radius * e j) = _
    change _ = 4 * β.radius * e j
    ring
  simpa only [hz, vecEuclideanNorm_smul, he, mul_one, abs_of_nonneg (show 0 ≤ 4 * β.radius by positivity)]
    using hdiam z₁ (hcomp hz₁) z₂ (hcomp hz₂)

end IsotropicDrift.Foundations.UnitCore
