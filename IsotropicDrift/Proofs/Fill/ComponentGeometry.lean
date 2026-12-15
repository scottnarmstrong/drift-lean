/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.ScalarFill
public import IsotropicDrift.Proofs.Fill.CutAnchoring
import IsotropicDrift.Proofs.Hierarchy.Volume
import PDEFoundation.Geometry.ConvexDomain
import Mathlib.Tactic.Positivity

/-!
# Geometry of the component domain

The sampling and update balls are compactly separated from the exterior
of the full component union. Thus the cut test can use the data domain
and the exterior anchor can use the original window.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Every fill union is open. -/
theorem isOpen_fillBalls (I : Set (Label d)) (p : ℝ) : IsOpen (fillBalls I p) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

/-- A finite fill union has finite volume. -/
theorem volume_fillBalls_ne_top {I : Set (Label d)} (hI : I.Finite) (p : ℝ) :
    volume (fillBalls I p) ≠ ⊤ :=
  measure_biUnion_ne_top hI (fun _ _ => volume_eBall_ne_top _ _)

/-- The underlying windows of the cut case are nonempty and convex. -/
theorem IsFillWindow.convex_nonempty {U : Set (Vec d)} (hU : IsFillWindow U) :
    Convex ℝ U ∧ U.Nonempty := by
  rcases hU.2 with ⟨z, s, hs, rfl⟩ | ⟨z, s, hs, rfl⟩
  · constructor
    · exact convex_pi (fun _ _ => convex_Ioo _ _)
    · refine ⟨z, fun i _ => ?_⟩
      exact ⟨sub_lt_self _ (half_pos hs), lt_add_of_pos_right _ (half_pos hs)⟩
  · have he : eBall z s = euclideanBall z s := by
      ext x
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt hs).symm
    rw [he]
    exact ⟨(isOpenBoundedConvexDomain_euclideanBall z hs).convex, euclideanBall_nonempty z hs⟩

/-- Fill unions are monotone in the dilation factor when their label radii
are nonnegative. -/
theorem fillBalls_mono_radius {I : Set (Label d)} (hI : ∀ β ∈ I, 0 ≤ β.radius)
    {p q : ℝ} (hpq : p ≤ q) : fillBalls I p ⊆ fillBalls I q := by
  intro x hx
  obtain ⟨β, hβ, hxβ⟩ := mem_iUnion₂.mp hx
  have ha : 0 ≤ cRad d * β.radius :=
    mul_nonneg (by unfold cRad; positivity) (hI β hβ)
  exact mem_iUnion₂.mpr ⟨β, hβ,
    (show vecEuclideanNorm (x - β.center) < p * (cRad d * β.radius) from hxβ).trans_le
      (mul_le_mul_of_nonneg_right hpq ha)⟩

/-- The closed update ball of a label lies in the full component union. -/
theorem closedFillBall_subset_componentUnion {I : Set (Label d)} {β : Label d}
    (hβ : β ∈ I) (hβr : 0 < β.radius) :
    closedEBall β.center (3.50 * (cRad d * β.radius)) ⊆ fillBalls I 3.6 := by
  intro x hx
  have ha : 0 < cRad d * β.radius := mul_pos (by unfold cRad; positivity) hβr
  exact mem_iUnion₂.mpr ⟨β, hβ,
    (show vecEuclideanNorm (x - β.center) ≤ 3.50 * (cRad d * β.radius) from hx).trans_lt
      (mul_lt_mul_of_pos_right (by norm_num) ha)⟩

/-- The exterior anchor attached to a cut label. The same rule gives no
anchors when the data domain is the full component union. -/
@[expose] noncomputable def componentFillAnchor (U D : Set (Vec d)) (β : Label d) :
    Option (Set (Vec d)) :=
  open scoped Classical in
  let r := cRad d * β.radius
  if closedEBall β.center (3.50 * r) ⊆ D then none
  else some (eAnnulus β.center (3.30 * r) (3.58 * r) \ closure U)

/-- The cut anchor has the bounds of Section 8 and lies off the data domain. -/
theorem componentFillAnchor_spec {I : Set (Label d)} (hI : I.Finite)
    {U : Set (Vec d)} (hU : IsOpen U) (hconv : Convex ℝ U) (hne : U.Nonempty)
    {β : Label d} (hβ : β ∈ I) (hβr : 0 < β.radius) {Z : Set (Vec d)}
    (hZ : componentFillAnchor U (U ∩ fillBalls I 3.6) β = some Z) :
    let A := eAnnulus β.center (3.30 * (cRad d * β.radius)) (3.58 * (cRad d * β.radius))
    Z ⊆ A ∧ 0 < volume Z ∧ volume Z ≠ ⊤ ∧
      volume A ≤ ENNReal.ofReal ((358 : ℝ) ^ d) * volume Z ∧ Disjoint Z U := by
  dsimp only
  classical
  let r := cRad d * β.radius
  let A := eAnnulus β.center (3.30 * r) (3.58 * r)
  have ha : 0 < r := mul_pos (by unfold cRad; positivity) hβr
  have hcut : ¬ closedEBall β.center (3.50 * r) ⊆ U := by
    intro h
    have hh := subset_inter h (closedFillBall_subset_componentUnion hβ hβr)
    rw [componentFillAnchor, ite_eq_left hh] at hZ
    cases hZ
  have hcut' : ¬ closedEBall β.center (3.50 * r) ⊆ U ∩ fillBalls I 3.6 :=
    fun h => hcut (h.trans inter_subset_left)
  rw [componentFillAnchor, ite_eq_right hcut', Option.some_inj] at hZ
  subst Z
  obtain ⟨y, hy⟩ := exists_fillExterior_ball hU hconv hne ha hcut
  have hZpos := (pos_iff_ne_zero.mpr (volume_eBall_pos y (by positivity : 0 < 0.01 * r))).trans_le
    (measure_mono hy)
  have hAs : A ⊆ fillBalls I 3.6 := fun x hx => mem_iUnion₂.mpr ⟨β, hβ,
    (show vecEuclideanNorm (x - β.center) < 3.58 * r from hx.2).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) ha.le)⟩
  exact ⟨sdiff_subset, hZpos, ne_top_of_le_ne_top (volume_fillBalls_ne_top hI 3.6)
    (measure_mono (sdiff_subset.trans hAs)), fillExterior_volume_ratio hU hconv hne ha hcut,
    Set.disjoint_left.mpr (fun _ hx hy' => hx.2 (subset_closure hy'))⟩

end IsotropicDrift.Construction

end
