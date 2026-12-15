/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.HalfVolume
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.FixedObstacle.Sphere
import Mathlib.Analysis.Convex.Measure

/-!
# The quotient cutoff and exterior half-volume

The Lipschitz, flatness, inner inclusion, and volume statements from
Section 9, before transporting the hierarchy to unit scale.
-/

public section

open PDE PDE.Ch4Infra Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
  {n : ℕ} {H : Set (Label d)}

/-- The rescaled list giving the closed balls in the quotient cutoff. -/
@[expose] def harnackQuotientList (H : Set (Label d)) : Set (LBall d) :=
  (fun β : Label d => (⟨β, β.center, 2.10 * β.radius⟩ : LBall d)) '' H

theorem harnackQuotientList_isRescaledList (hH : IsHierarchy n H) :
    IsRescaledList H 2.10 (harnackQuotientList H) := by
  constructor
  · rintro _ ⟨β, _, rfl⟩ _ ⟨γ, _, rfl⟩ he
    congr
  · rintro _ ⟨β, hβ, rfl⟩
    have hr := (hH.1 β hβ).1
    refine ⟨hβ, le_mul_of_one_le_left hr.le (by norm_num), le_rfl, ?_⟩
    change vecEuclideanNorm (β.center - β.center) ≤ 2.10 * β.radius
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    positivity

/-- The quotient distance to the origin in the original coordinates. -/
@[expose] noncomputable def harnackQuotient (H : Set (Label d)) (x : Vec d) : ℝ :=
  quotientDistBalls (ballsOfList (harnackQuotientList H)) x 0

private theorem label_bound (hH : IsAdmissibleHierarchy S n H) (β : H) :
    β.val.radius ≤ (cRad d)⁻¹ * (gammaStar S * S.r n) := by
  have h := label_radius_le_stage_mul S hH β.property
  have hγ := (gammaStar_pos S).le
  have hmono := (stage_radius_strictMono S).monotone (hH.1.1 _ β.property).2.2
  rw [inv_mul_eq_div, le_div_iff₀ (cRad_pos d), mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left hmono hγ)

private theorem harnack_open_family_locallyFinite (hH : IsAdmissibleHierarchy S n H) :
    LocallyFinite (fun β : H => eBall β.val.center (2.10 * β.val.radius)) := by
  intro x
  let R := 2.10 * ((cRad d)⁻¹ * (gammaStar S * S.r n))
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, ?_⟩
  have hfin := hH.1.2 (Metric.closedBall x (R + 1)) Metric.isBounded_closedBall
  apply hfin.of_injOn (f := fun β : H => β.val)
  · rintro β ⟨y, hyβ, hyx⟩
    refine ⟨β.property, Metric.mem_closedBall.mpr ?_⟩
    have hy := Metric.mem_ball.mp hyx
    have hb : ‖β.val.center - y‖ ≤ R := by
      refine (norm_le_vecEuclideanNorm _).trans ?_
      rw [vecEuclideanNorm_sub_comm]
      exact (show vecEuclideanNorm (y - β.val.center) < 2.10 * β.val.radius from hyβ).le.trans
        (mul_le_mul_of_nonneg_left (label_bound hH β) (by norm_num))
    rw [dist_eq_norm] at hy ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb hy.le)
  · exact fun β _ γ _ h => Subtype.ext h

private theorem harnack_ball_closure (hH : IsHierarchy n H) (β : H) :
    closure (eBall β.val.center (2.10 * β.val.radius)) =
      closedEBall β.val.center (2.10 * β.val.radius) :=
  closure_ball_eq_closedEBall (B := ⟨β.val, β.val.center, 2.10 * β.val.radius⟩)
    (mul_pos (by norm_num) (hH.1 _ β.property).1)

theorem harnack_closure_ballUnion (hH : IsAdmissibleHierarchy S n H) :
    closure (ballUnion 2.10 H) = ⋃ β : H, closedEBall β.val.center (2.10 * β.val.radius) := by
  change closure (⋃ β ∈ H, eBall β.center (2.10 * β.radius)) = _
  have he : (⋃ β ∈ H, eBall β.center (2.10 * β.radius)) =
      ⋃ β : H, eBall β.val.center (2.10 * β.val.radius) := by
    ext x
    simp only [mem_iUnion, Subtype.exists, exists_prop]
  rw [he, (harnack_open_family_locallyFinite hH).closure_iUnion]
  simp only [harnack_ball_closure hH.1]

private theorem harnack_frontier_null (hH : IsAdmissibleHierarchy S n H) :
    volume (closure (ballUnion 2.10 H) \ ballUnion 2.10 H) = 0 := by
  have hpos (β : H) : 0 < 2.10 * β.val.radius := mul_pos (by norm_num) (hH.1.1 _ β.property).1
  have hne (β : H) : (eBall β.val.center (2.10 * β.val.radius)).Nonempty := by
    refine ⟨β.val.center, ?_⟩
    change vecEuclideanNorm (β.val.center - β.val.center) < _
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact hpos β
  let inst := (harnack_open_family_locallyFinite hH).encodable hne
  refine measure_mono_null (t := ⋃ β : H, frontier (eBall β.val.center (2.10 * β.val.radius))) ?_ ?_
  · rw [harnack_closure_ballUnion hH]
    intro x hx
    obtain ⟨β, hβ⟩ := mem_iUnion.mp hx.1
    refine mem_iUnion.mpr ⟨β, ?_⟩
    refine ⟨harnack_ball_closure hH.1 β ▸ hβ, fun h => hx.2 ?_⟩
    exact mem_iUnion₂.mpr ⟨β.val, β.property, interior_subset h⟩
  · apply measure_iUnion_null_iff.mpr
    intro β
    rw [Foundations.HarnackCore.eBall_eq_euclideanBall _ (hpos β)]
    exact (convex_euclideanBall _ _).addHaar_frontier volume

private theorem harnack_closed_family_locallyFinite (hH : IsAdmissibleHierarchy S n H) :
    IsLocallyFiniteBalls (ballsOfList (harnackQuotientList H)) := by
  intro W hW
  have hl := (harnack_open_family_locallyFinite hH).closure
  have hfin := hl.finite_nonempty_inter_compact hW.isCompact_closure
  refine (hfin.image (fun β : H => (β.val.center, 2.10 * β.val.radius))).subset ?_
  rintro _ ⟨⟨_, ⟨β, hβ, rfl⟩, rfl⟩, hB⟩
  refine ⟨⟨β, hβ⟩, ?_, rfl⟩
  change (closure (eBall β.center (2.10 * β.radius)) ∩ closure W).Nonempty
  rw [harnack_ball_closure hH.1 (β := ⟨β, hβ⟩)]
  exact hB.mono (inter_subset_inter_right _ subset_closure)

/-- The quotient distance is 1-Lipschitz and constant on each of the closed
dilated balls, as in Section 9. -/
theorem harnackQuotient_lipschitz_flat (hH : IsAdmissibleHierarchy S n H) :
    EucLip 1 (harnackQuotient H) ∧
      ∀ β ∈ H, ∀ x ∈ closedEBall β.center (2.10 * β.radius),
        ∀ y ∈ closedEBall β.center (2.10 * β.radius), harnackQuotient H x = harnackQuotient H y := by
  let F := ballsOfList (harnackQuotientList H)
  obtain ⟨hl, hc⟩ := quotientDist_lipschitz_constant F (harnack_closed_family_locallyFinite hH)
    {0} isClosed_singleton (singleton_nonempty _)
  simp only [quotientDistSet_singleton] at hl hc
  have hle (x y : Vec d) : harnackQuotient H x ≤ harnackQuotient H y + vecEuclideanNorm (x - y) := by
    have h := hl x y
    rw [← ENNReal.ofReal_add (quotientDistBalls_nonneg F y _) (vecEuclideanNorm_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (quotientDistBalls_nonneg F y _) (vecEuclideanNorm_nonneg _))).mp h
  refine ⟨fun x y => ?_, fun β hβ x hx y hy => ?_⟩
  · rw [one_mul, abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add.mpr (by simpa only [add_comm] using hle x y),
      sub_le_iff_le_add.mpr (by simpa only [vecEuclideanNorm_sub_comm y x, add_comm] using hle y x)⟩
  · exact (ENNReal.ofReal_eq_ofReal_iff (quotientDistBalls_nonneg F x _)
      (quotientDistBalls_nonneg F y _)).mp
      (hc (β.center, 2.10 * β.radius) ⟨⟨β, β.center, 2.10 * β.radius⟩, ⟨β, hβ, rfl⟩, rfl⟩ x hx y hy)

/-- The inner inclusion in Section 9 follows from the direct edge to zero. -/
theorem harnackQuotient_le_norm (H : Set (Label d)) (x : Vec d) :
    harnackQuotient H x ≤ vecEuclideanNorm x := by
  refine (quotientDistBalls_le_paidLength (P := [x, 0]) _ ⟨rfl, rfl⟩).trans ?_
  rw [paidLength_cons_cons, show paidLength (ballsOfList (harnackQuotientList H)) [0] = 0 from rfl,
    add_zero]
  split_ifs
  · exact vecEuclideanNorm_nonneg _
  · rw [vecEuclideanNorm_sub_comm, sub_zero]

/-- Every composition is flat a.e. inside the closed union, as in
Section 9. -/
theorem classicalGradient_comp_harnackQuotient_eq_zero (hH : IsAdmissibleHierarchy S n H)
    (g : ℝ → ℝ) :
    ∀ᵐ x ∂volume, x ∈ closure (ballUnion 2.10 H) → classicalGradient (g ∘ harnackQuotient H) x = 0 := by
  have hNull := harnack_frontier_null hH
  have hae : ∀ᵐ x ∂volume, x ∉ closure (ballUnion 2.10 H) \ ballUnion 2.10 H := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hNull
  filter_upwards [hae] with x hx hxcl
  have hxU : x ∈ ballUnion 2.10 H := by by_contra h; exact hx ⟨hxcl, h⟩
  obtain ⟨β, hβ, hxb⟩ := mem_iUnion₂.mp hxU
  have ho : IsOpen (eBall β.center (2.10 * β.radius)) := by
    exact isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  have he : (g ∘ harnackQuotient H) =ᶠ[𝓝 x] (fun _ => g (harnackQuotient H x)) := by
    filter_upwards [ho.mem_nhds hxb] with y hy
    apply congrArg g
    exact (harnackQuotient_lipschitz_flat hH).2 β hβ y (show vecEuclideanNorm (y - β.center) ≤ _ from le_of_lt hy)
      x (show vecEuclideanNorm (x - β.center) ≤ _ from le_of_lt hxb)
  funext i
  rw [classicalGradient_apply, he.fderiv_eq]
  simp only [fderiv_fun_const, zero_apply, Pi.zero_apply]

/-- The exterior half-volume estimate at any center and radius for which the
meeting balls satisfy the size condition of `l.hierarchy`(c). -/
theorem harnack_exterior_half_volume (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ n (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (x : Vec d) (r : ℝ), 0 < r →
      (∀ β ∈ H, (eBall β.center (2.10 * β.radius) ∩ eBall x r).Nonempty → 2.10 * β.radius ≤ r / 4) →
      ENNReal.ofReal (1 / 2) * volume (eBall x r) ≤ volume (eBall x r \ closure (ballUnion 2.10 H)) := by
  apply (hierarchy_half_volume hd).mono
  intro _ _ _ hvol n H hH x r hr hsize
  have hcRad : 1 ≤ cRad d := by
    unfold cRad
    have h : (0 : ℝ) ≤ 12 ^ d := by positivity
    linarith only [h]
  have hθ : 2.10 ≤ 6 * cRad d * cAttach d := by
    have hmul := one_le_mul_of_one_le_of_one_le hcRad (one_le_cAttach d)
    linarith only [hmul, show 6 * cRad d * cAttach d = 6 * (cRad d * cAttach d) by ring]
  have hHvol := hvol n H hH x r hr 2.10 (by norm_num) hθ hsize
  have he : (eBall x r \ ballUnion 2.10 H : Set (Vec d)) =ᵐ[volume]
      eBall x r \ closure (ballUnion 2.10 H) := by
    have hae : ∀ᵐ y ∂volume, y ∉ closure (ballUnion 2.10 H) \ ballUnion 2.10 H := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using harnack_frontier_null hH
    filter_upwards [hae] with y hy
    exact propext ⟨fun hy' => ⟨hy'.1, fun hh => hy ⟨hh, hy'.2⟩⟩,
      fun hy' => ⟨hy'.1, fun hh => hy'.2 (subset_closure hh)⟩⟩
  rw [measure_congr he, div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos
    (by norm_num : (0 : ℝ) < 2)] at hHvol
  simpa only [one_div] using hHvol

end IsotropicDrift.Construction

end
