/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Quotient
public import IsotropicDrift.Foundations.CapacityCutoff.Ball
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
import IsotropicDrift.Proofs.Hierarchy.QuotientBasic
import IsotropicDrift.Proofs.Hierarchy.QuotientPaid
import Mathlib.Tactic.Linarith

/-!
# Quotient-distance cutoffs for scalar fills

The ramp is applied to the quotient distance to the label center. The
paid-length estimate gives compact containment of its support in the
sampling ball, while free travel gives constancy on earlier balls.
-/

public section

open MeasureTheory Set PDE PDE.Ch4Infra
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The ramp of the quotient distance, with its two endpoints in units of length. -/
@[expose] noncomputable def fillCutoff (F : Set (Vec d × ℝ)) (z : Vec d) (r s : ℝ) : Vec d → ℝ :=
  fun x => Foundations.HarnackTools.ramp r s (quotientDistBalls F x z)

private theorem finite_locallyFinite {F : Set (Vec d × ℝ)} (hF : F.Finite) :
    IsLocallyFiniteBalls F :=
  fun _ _ => hF.subset fun _ h => h.1

private theorem quotientDistBalls_eucLip (F : Set (Vec d × ℝ)) (z : Vec d) :
    EucLip 1 (fun x => quotientDistBalls F x z) := by
  intro x y
  have h (a b : Vec d) : quotientDistBalls F a z ≤
      quotientDistBalls F b z + vecEuclideanNorm (a - b) := by
    refine (quotientDistBalls_le_prefix F a b z).trans ?_
    rw [add_comm, vecEuclideanNorm_sub_comm a b]
    apply add_le_add_right
    split_ifs
    · exact vecEuclideanNorm_nonneg _
    · exact le_rfl
  rw [one_mul, abs_le]
  constructor
  · have hh := h y x
    rw [vecEuclideanNorm_sub_comm y x] at hh
    linarith only [hh]
  · linarith only [h x y]

private theorem quotientDistBalls_le_dist (F : Set (Vec d × ℝ)) (x z : Vec d) :
    quotientDistBalls F x z ≤ vecEuclideanNorm (x - z) := by
  refine (quotientDistBalls_le_paidLength F (P := [x, z]) ⟨rfl, rfl⟩).trans ?_
  rw [paidLength_cons_cons]
  have h : paidLength F [z] = 0 := rfl
  rw [h, add_zero, vecEuclideanNorm_sub_comm x z]
  split_ifs
  · exact vecEuclideanNorm_nonneg _
  · exact le_rfl

/-- The cutoff takes values in `[0,1]`, equals one on the inner closed ball,
and has the gradient bound of the ramp. -/
theorem fillCutoff_ramp_bounds (F : Set (Vec d × ℝ)) (z : Vec d) {r s : ℝ}
    (hrs : r < s) :
    EucLip (s - r)⁻¹ (fillCutoff F z r s) ∧
      (∀ x, 0 ≤ fillCutoff F z r s x ∧ fillCutoff F z r s x ≤ 1) ∧
      (∀ x ∈ closedEBall z r, fillCutoff F z r s x = 1) ∧
      tsupport (fillCutoff F z r s) ⊆ {x | quotientDistBalls F x z ≤ s} ∧
      ∀ x, vecEuclideanNorm (classicalGradient (fillCutoff F z r s) x) ≤ (s - r)⁻¹ := by
  obtain ⟨hLip, hVal, hOne, hSupp, hGrad⟩ :=
    Foundations.CapacityCutoff.ramp_comp_capacity_bounds (quotientDistBalls_eucLip F z) hrs
  exact ⟨hLip, hVal, fun x hx => hOne x ((quotientDistBalls_le_dist F x z).trans hx),
    hSupp, hGrad⟩

/-- A cutoff is constant on each of the closed balls collapsed by the quotient distance. -/
theorem fillCutoff_eq_on_free_ball {F : Set (Vec d × ℝ)} (hF : F.Finite) (z : Vec d)
    (r s : ℝ) {B : Vec d × ℝ} (hB : B ∈ F)
    {x y : Vec d} (hx : x ∈ closedEBall B.1 B.2) (hy : y ∈ closedEBall B.1 B.2) :
    fillCutoff F z r s x = fillCutoff F z r s y := by
  have h := (quotientDist_lipschitz_constant F (finite_locallyFinite hF)
    {z} isClosed_singleton (singleton_nonempty z)).2 B hB x hx y hy
  rw [quotientDistSet_singleton, quotientDistSet_singleton] at h
  exact congrArg (Foundations.HarnackTools.ramp r s)
    ((ENNReal.ofReal_eq_ofReal_iff (quotientDistBalls_nonneg F x z)
      (quotientDistBalls_nonneg F y z)).mp h)

private theorem meetingRadius_le_ofReal_of_ball_radii (F : Set (Vec d × ℝ)) (b : ℝ)
    (h : ∀ B ∈ F, B.2 ≤ b) :
    meetingRadius F (univ : Set (Vec d)) ≤ ENNReal.ofReal b := by
  exact iSup_le fun B => iSup_le fun hB => iSup_le fun _ => ENNReal.ofReal_le_ofReal (h B hB)

/-- A base threshold for the paid-distance bound on the small free balls of a fill cutoff. -/
theorem quotientDistBalls_fill_lower_bound (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (hα : 1 < α)
    (hK : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cRad d * cAttach d →
      ∀ L : Set (LBall d), IsRescaledList H A L →
      ∀ b : ℝ, (∀ B ∈ ballsOfList L, B.2 ≤ b) →
      ∀ x z : Vec d, 1000 * b ≤ vecEuclideanNorm (x - z) →
        0.99 * vecEuclideanNorm (x - z) ≤ quotientDistBalls (ballsOfList L) x z := by
  obtain ⟨N, hN⟩ := quotient_paid_threshold hd hα hK
  refine ⟨N, fun S hS n H hH A hA hA' L hL b hrad x z hx => ?_⟩
  apply le_quotientDistBalls
  intro P hP
  apply (hN S hS n H hH A hA hA' L hL univ x z P hP (fun _ _ => mem_univ _)).2
  have hb' := meetingRadius_le_ofReal_of_ball_radii (ballsOfList L) b hrad
  calc
    _ ≤ 1000 * ENNReal.ofReal b := mul_le_mul_right hb' _
    _ = ENNReal.ofReal (1000 * b) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1000)]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal hx

end IsotropicDrift.Construction

end
