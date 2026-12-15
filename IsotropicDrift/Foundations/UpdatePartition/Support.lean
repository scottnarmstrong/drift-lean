/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales

/-!
# Support and constancy of the update partition

The geometric assertions of Section 11.
-/

public section

open Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem outer_factor_le_one (hd : 3 ≤ d) :
    Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) ≤ 1 := by
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  rw [zpow_neg, ← div_eq_mul_inv, div_le_one (by positivity)]
  rw [← Real.rpow_intCast, ← Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 3) hs]
  exact Int.le_ceil _

private theorem varpi_eq_zero_of_far (hd : 3 ≤ d) {st : State d} {s : ℝ}
    (hs : 0 < s) {z : Fin d → ℤ} {x : PDE.Vec d}
    (h : 1.005 * s ≤ quotientDistBalls
      {q | ∃ β ∈ st.labels, q = (β.center, 4 * (cRad d * β.radius))} x (latticePoint z)) :
    varpiRamp st s z x = 0 := by
  unfold varpiRamp ramp
  have hcoef : 0 < Real.sqrt (d : ℝ) *
      (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) := by
    have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hout := mul_le_mul_of_nonneg_right (outer_factor_le_one hd) hs.le
  rw [one_mul] at hout
  have hden : 0 ≤ Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * s -
      0.75 * Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * s := by
    have hm := mul_pos hcoef hs
    linarith only [hm]
  rw [max_eq_left]
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith only [hout, h, hs]) hden)

private theorem isClosed_closed_ball (x : PDE.Vec d) (s : ℝ) :
    IsClosed (closedEBall x s) := by
  exact isClosed_le (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

/-- Support of the numerator of the partition in Section 11. -/
theorem varpiRamp_tsupport_subset_threshold (hd : 3 ≤ d)
    {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α)
    (hsep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      ∀ (n : ℕ) (st : State d) (s : ℝ),
      IsAdmissibleHierarchy S n st.labels → S.r n ≤ s / 1000 →
      (∀ β ∈ st.labels, 4 * (cRad d * β.radius) ≤ S.r n) →
      ∀ z : Fin d → ℤ, tsupport (varpiRamp st s z) ⊆ eBall (latticePoint z) (1.02 * s) := by
  obtain ⟨N, hN⟩ := quotient_paid_threshold hd hα hsep
  refine ⟨N, ?_⟩
  intro S hS n st s hH hr hcap z
  have hrpos := hierarchy_radius_pos S n
  have hs : 0 < s := by linarith only [hr, hrpos]
  let A := 4 * cRad d
  let L : Set (LBall d) := (fun β : Label d => (⟨β, β.center, A * β.radius⟩ : LBall d)) '' st.labels
  have hc : 2 ≤ cRad d := by unfold cRad; have : (0 : ℝ) ≤ 12 ^ d := by positivity
                             linarith only [this]
  have hA : 1 ≤ A := by dsimp [A]; linarith only [hc]
  have hAttach : 2 ≤ cAttach d := hc.trans
    ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2).le
  have hAle : A ≤ 2 * cRad d * cAttach d := by
    dsimp [A]
    linarith only [mul_le_mul_of_nonneg_left hAttach (show 0 ≤ 2 * cRad d by positivity)]
  have hL : IsRescaledList st.labels A L := by
    constructor
    · rintro _ ⟨β, _, rfl⟩ _ ⟨β', _, rfl⟩ h
      change β = β' at h
      rw [h]
    · rintro _ ⟨β, hβ, rfl⟩
      have hb : 0 ≤ β.radius := le_trans (mul_nonneg (Real.rpow_nonneg (hierarchy_radius_pos S _).le _)
        (hierarchy_radius_pos S _).le) (hH.2.2.1 β hβ).1
      refine ⟨hβ, le_mul_of_one_le_left hb hA, le_rfl, ?_⟩
      rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact mul_nonneg (zero_le_one.trans hA) hb
  have hF : ballsOfList L =
      {q | ∃ β ∈ st.labels, q = (β.center, 4 * (cRad d * β.radius))} := by
    ext q
    constructor
    · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      exact ⟨β, hβ, by dsimp [A]; rw [mul_assoc]⟩
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨_, ⟨β, hβ, rfl⟩, by dsimp [A]; rw [mul_assoc]⟩
  have hmeet : meetingRadius (ballsOfList L) (univ : Set (PDE.Vec d)) ≤ ENNReal.ofReal (S.r n) := by
    rw [hF]
    exact iSup_le fun q => iSup_le fun ⟨β, hβ, hq⟩ => iSup_le fun _ => by
      rw [hq]
      exact ENNReal.ofReal_le_ofReal (hcap β hβ)
  have hsupport : Function.support (varpiRamp st s z) ⊆ closedEBall (latticePoint z) (1.019 * s) := by
    intro x hx
    by_contra hn
    change ¬ PDE.vecEuclideanNorm (x - latticePoint z) ≤ 1.019 * s at hn
    have hdist := lt_of_not_ge hn
    have hsmall : 1000 * meetingRadius (ballsOfList L) (univ : Set (PDE.Vec d)) ≤
        ENNReal.ofReal (PDE.vecEuclideanNorm (x - latticePoint z)) := by
      refine (mul_le_mul_of_nonneg_left hmeet (show (0 : ℝ≥0∞) ≤ 1000 from bot_le)).trans ?_
      rw [show (1000 : ℝ≥0∞) = ENNReal.ofReal 1000 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1000)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hr, hs, hdist])
    have hq : 1.005 * s ≤ quotientDistBalls (ballsOfList L) x (latticePoint z) := by
      apply le_quotientDistBalls (ballsOfList L)
      intro P hP
      exact (by linarith only [hs, hdist] : 1.005 * s ≤
        0.99 * PDE.vecEuclideanNorm (x - latticePoint z)).trans
        ((hN S hS n st.labels hH A hA hAle L hL univ x (latticePoint z) P hP
          (fun _ _ => mem_univ _)).2 hsmall)
    rw [hF] at hq
    exact hx (varpi_eq_zero_of_far hd hs hq)
  exact (closure_minimal hsupport (isClosed_closed_ball _ _)).trans
    (fun x hx => by
      change PDE.vecEuclideanNorm (x - latticePoint z) < 1.02 * s
      change PDE.vecEuclideanNorm (x - latticePoint z) ≤ 1.019 * s at hx
      linarith only [hx, hs])

/-- The support inclusion of Section 11, for the partition of Section 11. -/
theorem etaPart_tsupport_subset (hd : 3 ≤ d) :
    ForHierarchyScales d fun _ _ S => ∀ (n : ℕ) (st : State d) (s : ℝ),
      IsAdmissibleHierarchy S n st.labels → S.r n ≤ s / 1000 →
      (∀ β ∈ st.labels, 4 * (cRad d * β.radius) ≤ S.r n) →
      ∀ z : Fin d → ℤ, tsupport (etaPart st s z) ⊆ eBall (latticePoint z) (1.02 * s) := by
  apply forHierarchyScales_of_threshold (90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d))
  intro K hsep α hα _
  obtain ⟨N, hN⟩ := varpiRamp_tsupport_subset_threshold hd hα hsep
  refine ⟨N, fun S hS n st s hH hr hcap z => ?_⟩
  apply (closure_mono ?_).trans (hN S hS n st s hH hr hcap z)
  intro x hx hzero
  exact hx (by simp only [etaPart, hzero, zero_div])

/-- Constancy on the collapsed balls in Section 11. -/
theorem etaPart_eq_on_collapsedBall (st : State d) (s : ℝ) (z : Fin d → ℤ)
    {β : Label d} (hβ : β ∈ st.labels) {x y : PDE.Vec d}
    (hx : x ∈ closedEBall β.center (4 * (cRad d * β.radius)))
    (hy : y ∈ closedEBall β.center (4 * (cRad d * β.radius))) :
    etaPart st s z x = etaPart st s z y := by
  let F : Set (PDE.Vec d × ℝ) :=
    {q | ∃ β ∈ st.labels, q = (β.center, 4 * (cRad d * β.radius))}
  have hq (w : PDE.Vec d) : quotientDistBalls F x w = quotientDistBalls F y w := by
    have h₁ := quotientDistBalls_le_prefix F x y w
    have h₂ := quotientDistBalls_le_prefix F y x w
    rw [ite_eq_left ⟨_, ⟨β, hβ, rfl⟩, hx, hy⟩, zero_add] at h₁
    rw [ite_eq_left ⟨_, ⟨β, hβ, rfl⟩, hy, hx⟩, zero_add] at h₂
    exact le_antisymm h₁ h₂
  have hv (z' : Fin d → ℤ) : varpiRamp st s z' x = varpiRamp st s z' y := by
    unfold varpiRamp
    rw [hq (latticePoint z')]
  simp only [etaPart, hv]

end IsotropicDrift.Construction
