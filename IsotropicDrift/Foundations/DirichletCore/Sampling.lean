/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ConstitutiveDefs
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Foundations.CapacityCutoff.Ball
import IsotropicDrift.Foundations.Extension.LocalLipschitz

/-!
# Sampling cutoffs for the constitutive current

The paper, Section 11 and
Section 8.
-/

public section

open MeasureTheory Set PDE PDE.Ch4Infra
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

private theorem quotient_eucLip (A : Set (Vec d × ℝ)) (z : Vec d) :
    EucLip 1 (fun x => quotientDistBalls A x z) := by
  classical
  intro x y
  have hxy := quotientDistBalls_le_prefix A x y z
  have hyx := quotientDistBalls_le_prefix A y x z
  have hstep (v w : Vec d) :
      (if ∃ B ∈ A, v ∈ closedEBall B.1 B.2 ∧ w ∈ closedEBall B.1 B.2 then 0
        else vecEuclideanNorm (w - v)) ≤ vecEuclideanNorm (v - w) := by
    split_ifs
    · exact vecEuclideanNorm_nonneg _
    · exact (vecEuclideanNorm_sub_comm w v).le
  replace hxy := hxy.trans (add_le_add_left (hstep x y) _)
  replace hyx := hyx.trans (add_le_add_left (hstep y x) _)
  rw [vecEuclideanNorm_sub_comm y x] at hyx
  rw [one_mul]
  exact abs_le.mpr ⟨by linarith only [hyx], by linarith only [hxy]⟩

private theorem quotient_eq_on_ball (A : Set (Vec d × ℝ)) {B : Vec d × ℝ}
    (hB : B ∈ A) (z : Vec d) {x y : Vec d} (hx : x ∈ closedEBall B.1 B.2)
    (hy : y ∈ closedEBall B.1 B.2) :
    quotientDistBalls A x z = quotientDistBalls A y z := by
  have hxy := quotientDistBalls_le_prefix A x y z
  have hyx := quotientDistBalls_le_prefix A y x z
  rw [ite_eq_left ⟨B, hB, hx, hy⟩, zero_add] at hxy
  rw [ite_eq_left ⟨B, hB, hy, hx⟩, zero_add] at hyx
  exact le_antisymm hxy hyx

private theorem ramp_eq_scaled (r : ℝ) (hr : 0 < r) (t : ℝ) :
    Construction.ramp (1 / 4) (1 / 2) (t / r) =
      Foundations.HarnackTools.ramp (r / 4) (r / 2) t := by
  unfold Construction.ramp Foundations.HarnackTools.ramp
  have he : ((1 / 2 : ℝ) - t / r) / (1 / 2 - 1 / 4) = (r / 2 - t) / (r / 2 - r / 4) := by
    field_simp
  rw [he, ← max_div_div_right (by linarith only [hr] : 0 ≤ r / 2 - r / 4), zero_div,
    max_min_distrib_left, max_eq_right zero_le_one, max_comm 0]

/-- The fixed sampling cutoff has the amplitude, slope and support from Section 11.
The distance lower bound is the input from the paid-length estimate of `l.quotient(b)`. -/
theorem sampCutoff_bounds (H : Set (Label d)) (s : Label d) (hrs : 0 < s.radius)
    (hfar : ∀ x, (17 / 25 : ℝ) * s.radius < vecEuclideanNorm (x - s.center) →
      (2 / 3 : ℝ) * s.radius ≤ quotientDistBalls
        {q | ∃ s' ∈ sampLabel '' H, s'.generation < s.generation ∧
          q = (s'.center, s'.radius)} x s.center) :
    (∀ x, 0 ≤ sampCutoff H s x ∧ sampCutoff H s x ≤ 1) ∧
    (∃ K : NNReal, LipschitzWith K (sampCutoff H s)) ∧
    HasCompactSupport (sampCutoff H s) ∧
    tsupport (sampCutoff H s) ⊆ eBall s.center s.radius ∧
    (∃ Dζ : Vec d → Vec d, VecMemLp ⊤ univ Dζ ∧
      HasWeakGradientOn univ (sampCutoff H s) Dζ ∧
      ∀ᵐ x ∂volume, vecEuclideanNorm (Dζ x) ≤ 3 / s.radius) ∧
    ∀ s' ∈ sampLabel '' H, s'.generation < s.generation →
      ∃ c : ℝ, ∀ x ∈ eBall s'.center s'.radius, sampCutoff H s x = c := by
  let A : Set (Vec d × ℝ) :=
    {q | ∃ s' ∈ sampLabel '' H, s'.generation < s.generation ∧ q = (s'.center, s'.radius)}
  let q : Vec d → ℝ := fun x => quotientDistBalls A x s.center
  let r : ℝ := 4 / 3 * s.radius
  have hr : 0 < r := mul_pos (by norm_num) hrs
  have heq : sampCutoff H s = fun x => Foundations.HarnackTools.ramp (r / 4) (r / 2) (q x) := by
    funext x
    exact ramp_eq_scaled r hr (q x)
  have hgap : r / 4 < r / 2 := by linarith only [hr]
  obtain ⟨hLip, hval, _, _, hgrad⟩ :=
    Foundations.CapacityCutoff.ramp_comp_capacity_bounds (quotient_eucLip A s.center) hgap
  have hL : 0 ≤ (r / 2 - r / 4)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hgap.le)
  have hsupport : Function.support (sampCutoff H s) ⊆
      {x | vecEuclideanNorm (x - s.center) ≤ (17 / 25 : ℝ) * s.radius} := by
    intro x hx
    change vecEuclideanNorm (x - s.center) ≤ _
    apply le_of_not_gt
    intro h
    apply hx
    rw [heq]
    apply Foundations.HarnackTools.ramp_eq_zero
    exact (show r / 2 = (2 / 3 : ℝ) * s.radius by dsimp only [r]; ring).le.trans (hfar x h)
  have hclosed : IsClosed {x | vecEuclideanNorm (x - s.center) ≤ (17 / 25 : ℝ) * s.radius} :=
    isClosed_le (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  have hts := closure_minimal hsupport hclosed
  have hcompact : IsCompact {x | vecEuclideanNorm (x - s.center) ≤ (17 / 25 : ℝ) * s.radius} := by
    have hp : 0 ≤ (17 / 25 : ℝ) * s.radius := mul_nonneg (by norm_num) hrs.le
    convert isCompact_euclideanClosedBall s.center hp using 1
    ext x
    exact (mem_euclideanClosedBall_iff_vecEuclideanNorm_le hp).symm
  have hts' : tsupport (sampCutoff H s) ⊆ eBall s.center s.radius :=
    hts.trans fun x hx => (show vecEuclideanNorm (x - s.center) ≤ _ from hx).trans_lt
      (by linarith only [hrs])
  have hg : ∀ x, vecEuclideanNorm (classicalGradient (sampCutoff H s) x) ≤ 3 / s.radius := by
    have hscale : (r / 2 - r / 4)⁻¹ = 3 / s.radius := by
      dsimp only [r]
      field_simp
      ring
    rw [heq, ← hscale]
    exact hgrad
  rw [← heq] at hLip
  refine ⟨fun x => by rw [heq]; exact hval x, ⟨_, hLip.lipschitzWith hL⟩,
    hcompact.of_isClosed_subset (isClosed_tsupport _) hts, hts', ?_, ?_⟩
  · refine ⟨classicalGradient (sampCutoff H s), ?_, fun i => hLip.hasWeakPartialDerivOn_univ hL i,
      Filter.Eventually.of_forall hg⟩
    intro i
    apply memLp_top_of_bound (C := 3 / s.radius)
      (measurable_fderiv_apply_const ℝ (sampCutoff H s) (basisVec i)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => (abs_apply_le_vecEuclideanNorm _ i).trans (hg x)
  · intro s' hs' hgen
    have hB : (s'.center, s'.radius) ∈ A := ⟨s', hs', hgen, rfl⟩
    by_cases hpos : 0 < s'.radius
    · refine ⟨sampCutoff H s s'.center, fun x hx => ?_⟩
      have hc : s'.center ∈ closedEBall s'.center s'.radius := by
        change vecEuclideanNorm (s'.center - s'.center) ≤ _
        rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact hpos.le
      have hx' : x ∈ closedEBall s'.center s'.radius := by
        change vecEuclideanNorm (x - s'.center) ≤ s'.radius
        exact (show vecEuclideanNorm (x - s'.center) < s'.radius from hx).le
      unfold sampCutoff
      exact congrArg (fun t => Construction.ramp (1 / 4) (1 / 2) (t / r))
        (quotient_eq_on_ball A hB s.center hx' hc)
    · refine ⟨0, fun x hx => ?_⟩
      exact (hpos ((vecEuclideanNorm_nonneg _).trans_lt hx)).elim

end IsotropicDrift.Foundations.DirichletCore
