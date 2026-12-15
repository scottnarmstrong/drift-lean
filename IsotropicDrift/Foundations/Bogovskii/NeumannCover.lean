/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.NeumannReflectionEquation
public import PDEFoundation.Measure.FiniteCoverLp

/-!
# A thin collar and a finite interior cover of the closed ball

The collar is chosen after fixing the desired exponent.
The reflected scalar coefficient is then close to one by continuity.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- Choose a thin collar so the reflected scalar coefficient, after
constant normalization, fits a prescribed interval above one. -/
theorem exists_neumannCollar_scalar_range (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (b M : ℝ), 1 < b ∧ 0 < M ∧
      ∀ x ∈ euclideanBall (0 : Vec d) (Real.sqrt b),
        let k := M * (if vecNormSq x ≤ 1 then 1 else exteriorNeumannWeight x)
        1 ≤ k ∧ k ≤ 1 + η := by
  let ε := min (1 / 4) (η / 4)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε₁ : ε ≤ 1 / 4 := min_le_left _ _
  have hεη : ε ≤ η / 4 := min_le_right _ _
  let f := fun t : ℝ => t ^ 2 * (t⁻¹) ^ d
  have hf : ContinuousAt f 1 :=
    (continuous_id.pow 2).continuousAt.mul ((continuousAt_id.inv₀ one_ne_zero).pow d)
  have h := hf (Metric.ball_mem_nhds (f 1) hε)
  obtain ⟨δ, hδ, hbd⟩ := Metric.mem_nhds_iff.mp h
  let b := 1 + δ
  have hb : 1 < b := by dsimp only [b]; linarith
  let M := (1 - ε)⁻¹
  have hm : 0 < 1 - ε := by linarith
  refine ⟨b, M, hb, inv_pos.mpr hm, ?_⟩
  intro x hx
  have hq : vecNormSq x < b := by
    simpa only [euclideanBall, Set.mem_ofPred_eq, euclideanSqDist, sub_zero,
      Real.sq_sqrt (zero_lt_one.trans hb).le] using hx
  let c := if vecNormSq x ≤ 1 then 1 else exteriorNeumannWeight x
  have hc : |c - 1| ≤ ε := by
    by_cases hq₁ : vecNormSq x ≤ 1
    · simp only [c, ite_eq_left hq₁, sub_self, abs_zero]
      exact hε.le
    · have htm : vecNormSq x ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (not_le.mp hq₁).le)]
        dsimp only [b] at hq
        linarith
      have hp := hbd htm
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hp
      have h1 : f 1 = 1 := by simp [f]
      rw [h1] at hp
      simpa only [c, ite_eq_right hq₁, exteriorNeumannWeight, f] using hp.le
  obtain ⟨hlo, hhi⟩ := abs_le.mp hc
  change 1 ≤ M * c ∧ M * c ≤ 1 + η
  rw [show M * c = c / (1 - ε) by simp only [M, div_eq_mul_inv, mul_comm]]
  constructor
  · apply (le_div_iff₀ hm).mpr
    linarith
  · apply (div_le_iff₀ hm).mpr
    have hεprod : 0 ≤ η * (1 / 4 - ε) := mul_nonneg hη.le (sub_nonneg.mpr hε₁)
    nlinarith

/-- The closed unit ball has a finite cover by radius-halves of
balls of the same fixed radius contained in the enlarged ball. -/
theorem exists_finset_ballCover_collared_unitBall {d : ℕ} {b : ℝ} (hb : 1 < b) :
    ∃ (r : ℝ) (s : Finset (Vec d)), 0 < r ∧
      euclideanBall (0 : Vec d) 1 ⊆ ⋃ c ∈ s, euclideanBall c (r / 2) ∧
      ∀ c ∈ s, euclideanBall c r ⊆ euclideanBall (0 : Vec d) (Real.sqrt b) := by
  classical
  have hR : 1 < Real.sqrt b := by
    have hsq := Real.sq_sqrt (zero_lt_one.trans hb).le
    nlinarith [Real.sqrt_nonneg b]
  let r := (Real.sqrt b - 1) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hR)
  let K := euclideanClosedBall (0 : Vec d) 1
  let U (c : K) := euclideanBall c.1 (r / 2)
  have hCo : K ⊆ ⋃ c : K, U c := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, center_mem_euclideanBall x (half_pos hr)⟩
  obtain ⟨s, hs⟩ := (isCompact_euclideanClosedBall (0 : Vec d) zero_le_one).elim_finite_subcover
    U (fun _ => isOpen_euclideanBall _ _) hCo
  refine ⟨r, s.image Subtype.val, hr, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hs (euclideanBall_subset_euclideanClosedBall _ _ hx))
    exact mem_iUnion₂.mpr ⟨c.1, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hxc⟩
  · intro c hc x hx
    obtain ⟨ĉ, _, rfl⟩ := Finset.mem_image.mp hc
    have hĉ := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le zero_le_one).mp ĉ.2
    have hxc := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hx
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (zero_lt_one.trans hR)).mpr
    have he : x - (0 : Vec d) = (x - ĉ.1) + (ĉ.1 - 0) := by abel
    rw [he]
    exact (vecEuclideanNorm_add_le _ _).trans_lt (by dsimp only [r] at hxc; linarith)

end IsotropicDrift.Foundations.Bogovskii
