/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.ObstacleNesting
import IsotropicDrift.Proofs.Hierarchy.HalfVolume
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import IsotropicDrift.Proofs.UnitB.HarnackGeom
import IsotropicDrift.Foundations.HarnackCore.BallTools
import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The exterior `V_ext` of an admissible hierarchy has positive volume

`V_ext` is the complement of the closure of the old obstacle `𝒦(ℋ)`, which lies in `B_{2.6}[ℋ]`
(`obstacle_nesting`). The family of balls is locally finite, so `closure B_{2.6}[ℋ]` differs from
`B_{2.6}[ℋ]` by a null set, and `l.hierarchy`(c) (`hierarchy_half_volume`) gives a large ball
at least half of which lies outside `B_{2.6}[ℋ]`. This discharges the hypothesis `hvol` of
`chi_log_sum` (Section 14, Section 11).
-/

public section

open Set MeasureTheory Filter PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
  {n : ℕ} {H : Set (Label d)}

private theorem vv_radius_le (hH : IsAdmissibleHierarchy S n H) {β : Label d} (hβ : β ∈ H) :
    β.radius ≤ (cRad d)⁻¹ * (gammaStar S * S.r n) := by
  have h := label_radius_le_stage_mul S hH hβ
  have hγ := (gammaStar_pos S).le
  have hmono := (stage_radius_strictMono S).monotone (hH.1.1 _ hβ).2.2
  rw [inv_mul_eq_div, le_div_iff₀ (cRad_pos d), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left hmono hγ)

private theorem vv_locallyFinite (hH : IsAdmissibleHierarchy S n H) {θ : ℝ} (hθ : 0 < θ) :
    LocallyFinite (fun β : H => eBall β.val.center (θ * β.val.radius)) := by
  intro x
  let R := θ * ((cRad d)⁻¹ * (gammaStar S * S.r n))
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
  have hfin := hH.1.2 (Metric.closedBall x (R + 1)) Metric.isBounded_closedBall
  apply hfin.of_injOn (f := fun β : H => β.val)
  · rintro β ⟨y, hyβ, hyx⟩
    refine ⟨β.property, Metric.mem_closedBall.mpr ?_⟩
    have hy := Metric.mem_ball.mp hyx
    have hb : ‖β.val.center - y‖ ≤ R := by
      refine (norm_le_vecEuclideanNorm _).trans ?_
      rw [vecEuclideanNorm_sub_comm]
      exact (show vecEuclideanNorm (y - β.val.center) < θ * β.val.radius from hyβ).le.trans
        (mul_le_mul_of_nonneg_left (vv_radius_le hH β.property) hθ.le)
    rw [dist_eq_norm] at hy ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb hy.le)
  · exact fun β _ γ _ h => Subtype.ext h

private theorem vv_ball_closure (hH : IsHierarchy n H) {θ : ℝ} (hθ : 0 < θ) (β : H) :
    closure (eBall β.val.center (θ * β.val.radius)) =
      closedEBall β.val.center (θ * β.val.radius) :=
  closure_ball_eq_closedEBall (B := ⟨β.val, β.val.center, θ * β.val.radius⟩)
    (mul_pos hθ (hH.1 _ β.property).1)

private theorem vv_closure_ballUnion (hH : IsAdmissibleHierarchy S n H) {θ : ℝ} (hθ : 0 < θ) :
    closure (ballUnion θ H) = ⋃ β : H, closedEBall β.val.center (θ * β.val.radius) := by
  change closure (⋃ β ∈ H, eBall β.center (θ * β.radius)) = _
  have he : (⋃ β ∈ H, eBall β.center (θ * β.radius)) =
      ⋃ β : H, eBall β.val.center (θ * β.val.radius) := by
    ext x
    simp only [mem_iUnion, Subtype.exists, exists_prop]
  rw [he, (vv_locallyFinite hH hθ).closure_iUnion]
  simp only [vv_ball_closure hH.1 hθ]

/-- The frontier of a locally finite union of balls of an admissible hierarchy is null. -/
private theorem vv_frontier_null (hH : IsAdmissibleHierarchy S n H) {θ : ℝ} (hθ : 0 < θ) :
    volume (closure (ballUnion θ H) \ ballUnion θ H) = 0 := by
  have hpos (β : H) : 0 < θ * β.val.radius := mul_pos hθ (hH.1.1 _ β.property).1
  have hne (β : H) : (eBall β.val.center (θ * β.val.radius)).Nonempty := by
    refine ⟨β.val.center, ?_⟩
    change vecEuclideanNorm (β.val.center - β.val.center) < _
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hpos β
  let inst := (vv_locallyFinite hH hθ).encodable hne
  refine measure_mono_null (t := ⋃ β : H, frontier (eBall β.val.center (θ * β.val.radius))) ?_ ?_
  · rw [vv_closure_ballUnion hH hθ]
    intro x hx
    obtain ⟨β, hβ⟩ := mem_iUnion.mp hx.1
    refine mem_iUnion.mpr ⟨β, ?_⟩
    refine ⟨vv_ball_closure hH.1 hθ β ▸ hβ, fun h => hx.2 ?_⟩
    exact mem_iUnion₂.mpr ⟨β.val, β.property, interior_subset h⟩
  · apply measure_iUnion_null_iff.mpr
    intro β
    rw [Foundations.HarnackCore.eBall_eq_euclideanBall _ (hpos β)]
    exact (convex_euclideanBall _ _).addHaar_frontier volume

/-- `V_ext` has positive volume for an admissible hierarchy (Section 11; `l.hierarchy`(c)). -/
theorem vext_volume_pos (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → 0 < volume (closure (oldObstacleSet H))ᶜ := by
  refine ((hierarchy_half_volume hd).and (obstacle_nesting hd)).mono ?_
  intro K α S ⟨hhalf, hnest⟩ n H hH
  have hRad : 1 ≤ cRad d := by
    unfold cRad
    have hp : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [hp]
  have hAtt : cRad d < cAttach d := (cRad_lt_mAttach_pow_lt_cAttach hd).1.trans
    (cRad_lt_mAttach_pow_lt_cAttach hd).2
  have hθ1 : (1 : ℝ) ≤ 2.6 := by norm_num
  have hθ2 : (2.6 : ℝ) ≤ 6 * cRad d * cAttach d := by
    nlinarith only [hRad, hAtt]
  set R : ℝ := (cRad d)⁻¹ * (gammaStar S * S.r n) with hR
  have hR0 : 0 ≤ R := mul_nonneg (inv_nonneg.mpr (cRad_pos d).le)
    (mul_nonneg (gammaStar_pos S).le (stage_radius_pos S n).le)
  set s : ℝ := 4 * 2.6 * R + 1 with hs
  have hspos : 0 < s := by rw [hs]; positivity
  have hsmall : ∀ β ∈ H, (eBall β.center (2.6 * β.radius) ∩ eBall (0 : Vec d) s).Nonempty →
      2.6 * β.radius ≤ s / 4 := by
    intro β hβ _
    have h1 := mul_le_mul_of_nonneg_left (vv_radius_le hH hβ) (by norm_num : (0 : ℝ) ≤ 2.6)
    rw [← hR] at h1
    rw [hs]
    linarith only [h1, hR0]
  have h := hhalf n H hH 0 s hspos 2.6 hθ1 hθ2 hsmall
  have hball : 0 < volume (eBall (0 : Vec d) s) := by
    exact harnack_volume_eBall_pos hspos
  have hhalf_pos : 0 < volume (eBall (0 : Vec d) s) / 2 :=
    ENNReal.div_pos hball.ne' (by norm_num)
  have hsub : eBall (0 : Vec d) s \ ballUnion 2.6 H ⊆
      (closure (oldObstacleSet H))ᶜ ∪ (closure (ballUnion 2.6 H) \ ballUnion 2.6 H) := by
    intro x ⟨_, hx⟩
    by_cases hc : x ∈ closure (ballUnion 2.6 H)
    · exact Or.inr ⟨hc, hx⟩
    · exact Or.inl fun hcl => hc (closure_mono (hnest n H hH).2.1 hcl)
  have hnull := vv_frontier_null hH (θ := 2.6) (by norm_num)
  have hle := (measure_mono (μ := (volume : Measure (Vec d))) hsub).trans (measure_union_le _ _)
  rw [hnull, add_zero] at hle
  exact lt_of_lt_of_le hhalf_pos (h.trans hle)

end IsotropicDrift.Construction

end
