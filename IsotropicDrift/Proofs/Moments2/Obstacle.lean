/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Holes
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.KitObstacle
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.BallUnion
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Enlargement.Inclusions
import IsotropicDrift.Proofs.FixedObstacle.Containment
import IsotropicDrift.Proofs.Holes.RemovedSubsetHoles
import IsotropicDrift.Proofs.Holes.ObstacleComponents
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# The obstacles and removed sets read by Steps 2 and 3

Local finiteness of the balls of an admissible hierarchy, and the inclusions of
`p.enlargement`(c), `d.bigobstacle` and `p.fixed`(b) used at Section 14:
`B_{2.5}[ℋ] ⊆ 𝒦(ℋ)`, `𝒰_n ⊆ B_{1.51}[ℋ]`, `𝒲_4 ⊆ B_{1.51}[ℋ]`, `𝒰_n ⊆ ⋃𝒟(ℋ)` and
`⋃𝒟(ℋ) ⊆ ⋃ B̄_{3.1 r̂_β}(x_β)`.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α} {n : ℕ}
  {H : Set (Label d)}

/-- The nominal radii of an admissible hierarchy at stage `n` are at most `r_n`. -/
theorem mom_label_radius_le (hα : 1 < α) (hH : IsAdmissibleHierarchy S n H) {β : Label d}
    (hβ : β ∈ H) : cRad d * β.radius ≤ S.r n := by
  have hgen := (hH.1.1 β hβ).2.2
  have h := (hH.2.2.1 β hβ).2
  have hτ : 0 ≤ K.tau α := by
    have h1 := K.gammaA_pos
    exact le_min (by norm_num) (le_min (by linarith only [hα]) (by linarith only [h1]))
  have h1 : S.r (β.generation - 1) ^ (-(2.25 * K.tau α)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hierarchy_radius_one_le S _)
      (neg_nonpos.mpr (mul_nonneg (by norm_num) hτ))
  calc
    _ ≤ S.r (β.generation - 1) ^ (-(2.25 * K.tau α)) * S.r β.generation := h
    _ ≤ 1 * S.r β.generation :=
      mul_le_mul_of_nonneg_right h1 (hierarchy_radius_pos S _).le
    _ ≤ S.r n := by rw [one_mul]; exact hierarchy_radius_mono S hgen

/-- A family of closed balls `B̄_{θ r̃_β}(x_β)`, `β ∈ ℋ' ⊆ ℋ`, has closed union. -/
theorem mom_isClosed_closed_balls (hα : 1 < α) (hH : IsAdmissibleHierarchy S n H) {θ : ℝ}
    (hθ : 0 ≤ θ) {H' : Set (Label d)} (hsub : H' ⊆ H) :
    IsClosed (⋃ β ∈ H', closedEBall β.center (θ * β.radius)) := by
  rw [biUnion_eq_iUnion]
  refine LocallyFinite.isClosed_iUnion ?_ fun β =>
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  have hfin := hH.1.2 (Metric.closedBall x (θ * S.r n + 1)) Metric.isBounded_closedBall
  refine (hfin.preimage (f := fun β : H' => β.val) Subtype.val_injective.injOn).subset ?_
  rintro ⟨β, hβ⟩ ⟨z, hz, hzx⟩
  refine ⟨hsub hβ, Metric.mem_closedBall.mpr ?_⟩
  have hrad : β.radius ≤ S.r n := by
    have hcR : 1 ≤ cRad d := by
      unfold cRad
      have : (0 : ℝ) ≤ 12 ^ d := by positivity
      linarith only [this]
    exact (le_mul_of_one_le_left (hH.1.1 β (hsub hβ)).1.le hcR).trans
      (mom_label_radius_le hα hH (hsub hβ))
  have h1 : dist β.center z ≤ θ * S.r n := by
    rw [dist_eq_norm, norm_sub_rev]
    exact (norm_le_vecEuclideanNorm _).trans
      (le_trans hz (mul_le_mul_of_nonneg_left hrad hθ))
  have h2 : dist z x ≤ 1 := (Metric.mem_ball.mp hzx).le
  exact (dist_triangle β.center z x).trans (add_le_add h1 h2)

/-- The inclusions among the obstacle, the removed sets and the holes of an admissible
hierarchy used by Steps 2 and 3 (Section 7). -/
theorem mom_obstacle_inclusions (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      ballUnion 2.5 H ⊆ oldObstacleSet H ∧
        ballsUnion (removedBalls H n) ⊆ ballUnion 1.51 H ∧
        ballsSet (LBall.toLabel '' wBalls n H 4) ⊆ ballUnion 1.51 H ∧
        ballsUnion (removedBalls H n) ⊆ ⋃ D ∈ holeSet H, D.carrier ∧
        (⋃ D ∈ holeSet H, D.carrier) ⊆
          ⋃ β ∈ H, closedEBall β.center (3.1 * (cRad d * β.radius)) := by
  have h1 := removed_subset_holes_of_enlargement_inclusions hd (enlargement_inclusions hd)
  have h2 := enlargement_inclusions hd
  have h3 := fixed_sandwich hd
  unfold ForEnlargement ForFixedLists ForHierarchyScales at *
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_)
    (eventuallyDim_and h1 (eventuallyDim_and h2 h3))
  obtain ⟨h1, h2, h3⟩ := h
  have hsm : ∀ᶠ m in Filter.atTop, ∀ᶠ η in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ S : ScaleParameters K α, S.mBase = m → gHole S ≤ 1 / 10 ^ 8 := by
    obtain ⟨M, hM⟩ := hierarchy_scale_threshold (K := K) hα
      (2 * cRad d * cAttach d * 10 ^ 8) (by
        have : 0 < cRad d := by unfold cRad; positivity
        have : 0 < cAttach d := by
          unfold cAttach mAttach
          exact pow_pos (by positivity) _
        positivity)
      (K.tau α / 4) (by
        have h1 := K.gammaA_pos
        exact div_pos (lt_min (by norm_num)
          (lt_min (by linarith only [hα]) (by linarith only [h1]))) (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop M] with m hm
    refine Filter.Eventually.of_forall fun _ S hS => ?_
    have h := hM S (hS ▸ hm) 0
    have hr := hierarchy_radius_pos S 0
    have hc : 0 ≤ 2 * cRad d * cAttach d := by
      have : 0 ≤ cRad d := by unfold cRad; positivity
      have : 0 ≤ cAttach d := by
        unfold cAttach mAttach
        exact pow_nonneg (by positivity) _
      positivity
    unfold gHole gammaStar
    rw [show -(K.tau α) / 4 = -(K.tau α / 4) by ring, Real.rpow_neg hr.le,
      ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hr _)]
    linarith only [h]
  have e1 := h1 α hα hαd
  have e2 := h2 α hα hαd
  have e3 := h3 α hα hαd
  unfold EventuallyScales at *
  filter_upwards [e1, e2, e3, hsm] with m a1 a2 a3 a5
  filter_upwards [a1, a2, a3, a5] with η b1 b2 b3 b5
  intro S hS n H hH
  have hH' : IsAdmissibleHierarchy S (n + 1) H :=
    ⟨⟨fun β hβ => ⟨(hH.1.1 β hβ).1, (hH.1.1 β hβ).2.1,
      (hH.1.1 β hβ).2.2.trans n.le_succ⟩, hH.1.2⟩, hH.2⟩
  have hnom : IsRescaledList H 1 (nominalList H) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨β, _, rfl⟩ _ ⟨β', _, rfl⟩ h
      change β = β' at h
      rw [h]
    · rintro _ ⟨β, hβ, rfl⟩
      have hr := (hH.1.1 β hβ).1.le
      refine ⟨hβ, le_rfl, (one_mul _).ge, ?_⟩
      change vecEuclideanNorm (β.center - β.center) ≤ 1 * β.radius
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, one_mul]
      exact hr
  have hcA : 1 ≤ cAttach d := by
    unfold cAttach mAttach
    exact one_le_pow₀ (by
      have := Real.sqrt_nonneg (2 * ((d : ℝ) + 1))
      linarith only [this])
  have hcR : 1 ≤ cRad d := by
    unfold cRad
    have : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [this]
  have hhole : IsRescaledList H (1.2 * cRad d) (holeList H) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨β, _, rfl⟩ _ ⟨β', _, rfl⟩ h
      change β = β' at h
      rw [h]
    · rintro _ ⟨β, hβ, rfl⟩
      have hr := (hH.1.1 β hβ).1.le
      refine ⟨hβ, ?_, (mul_assoc _ _ _).ge, ?_⟩
      · change β.radius ≤ 1.2 * (cRad d * β.radius)
        have := le_mul_of_one_le_left hr hcR
        linarith only [this, hr]
      · change vecEuclideanNorm (β.center - β.center) ≤ 1.2 * cRad d * β.radius
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hcR)) hr
  refine ⟨?_, (b1 S hS n H hH).1, ?_, ?_, ?_⟩
  · have hs := (b3 S hS n H hH 1 le_rfl (by linarith only [hcA]) _ hnom 2.5 (by norm_num)
      (by norm_num)).1
    unfold oldObstacleSet
    rw [show (2.50 : ℝ) = 2.5 by norm_num]
    refine Subset.trans (fun x hx => ?_) hs
    obtain ⟨β, hβ, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨⟨β, β.center, β.radius⟩, ⟨β, hβ, rfl⟩, hx⟩
  · have hw := (b2 S hS n H hH').1
    refine Subset.trans (fun x hx => ?_) (hw.trans ?_)
    · obtain ⟨β, ⟨B, hB, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨B, hB, hx⟩
    · intro x hx
      obtain ⟨β, hβ, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨β, hβ.1, hx⟩
  · exact fun x hx => (b1 S hS n H hH).2 ((b1 S hS n H hH).1 hx)
  · intro x hx
    obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hx
    have hA : 1 ≤ 1.2 * cRad d := by linarith only [hcR]
    have hRA : cRad d ≤ cAttach d :=
      ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
    have hA2 : 1.2 * cRad d ≤ 2 * cAttach d := by linarith only [hRA, hcR]
    have hs := (b3 S hS n H hH _ hA hA2 _ hhole 2.5 (by norm_num) (by norm_num)).2
    have hxK : x ∈ fixedObstacle 2.5 (holeList H) := by
      obtain ⟨y, _, he⟩ := hD.1
      rw [← he] at hxD
      rw [show (2.5 : ℝ) = 2.50 by norm_num]
      exact connectedComponentIn_subset _ _ hxD
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.mp (hs hxK)
    obtain ⟨β, hβ, rfl⟩ := hc
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    have hsq : Real.sqrt (gHole S) ≤ 1 / 10 ^ 4 := by
      refine (Real.sqrt_le_left (by norm_num)).mpr ?_
      refine (b5 S hS).trans (by norm_num)
    have hr : 0 ≤ cRad d * β.radius :=
      mul_nonneg (zero_le_one.trans hcR) (hH.1.1 β hβ).1.le
    have hfac : (1 + 10 * Real.sqrt (gHole S)) * 2.5 * (1.2 * (cRad d * β.radius)) ≤
        3.1 * (cRad d * β.radius) := by
      have h : (1 + 10 * Real.sqrt (gHole S)) * 2.5 * 1.2 ≤ 3.1 := by linarith only [hsq]
      have h' := mul_le_mul_of_nonneg_right h hr
      linarith only [h']
    change vecEuclideanNorm (x - β.center) ≤ 3.1 * (cRad d * β.radius)
    exact (le_of_lt hx).trans hfac

end IsotropicDrift.Construction

end
