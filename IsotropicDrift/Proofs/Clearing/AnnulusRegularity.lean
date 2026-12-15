/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitClearing
public import IsotropicDrift.Foundations.Extension.Density
import IsotropicDrift.Foundations.Extension.BoundaryGeometry
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The source annulus: inward directions and closure

The energy tests of the annular Neumann problem are limits of ambient smooth
tests (Section 8), and its closure is the seed set of the removal recursion
(Section 8). -/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem clearA_eq_constraints (x : Vec d) {R : ℝ} (hR : 0 < R) :
    clearA x R = ⋃ _j : Unit, {y : Vec d | ∀ i ∈ (Finset.univ : Finset Bool),
      0 < (fun (b : Bool) (z : Vec d) => cond b ((1.60 * R) ^ 2 - euclideanSqDist z x)
        (euclideanSqDist z x - (1.10 * R) ^ 2)) i y} := by
  have hlo : (0 : ℝ) ≤ 1.10 * R := by positivity
  have hhi : (0 : ℝ) < 1.60 * R := by positivity
  ext y
  have hsq : euclideanSqDist y x = vecEuclideanNorm (y - x) ^ 2 := by
    unfold euclideanSqDist
    exact (vecEuclideanNorm_sq _).symm
  have h₁ : 1.10 * R < vecEuclideanNorm (y - x) ↔
      (1.10 * R) ^ 2 < euclideanSqDist y x := by
    rw [hsq, sq_lt_sq₀ hlo (vecEuclideanNorm_nonneg _)]
  have h₂ : vecEuclideanNorm (y - x) < 1.60 * R ↔
      euclideanSqDist y x < (1.60 * R) ^ 2 := by
    rw [hsq, sq_lt_sq₀ (vecEuclideanNorm_nonneg _) hhi.le]
  change (1.10 * R < vecEuclideanNorm (y - x) ∧ vecEuclideanNorm (y - x) < 1.60 * R) ↔ _
  simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_univ, forall_const, Bool.forall_bool,
    Bool.cond_false, Bool.cond_true, sub_pos, exists_const, h₁, h₂]

/-- The source annulus admits local inward translations. -/
theorem clearing_annulus_inward (x : Vec d) {R : ℝ} (hR : 0 < R) :
    Foundations.Extension.HasLocalInwardDirections (clearA x R) := by
  rw [clearA_eq_constraints x hR]
  have hsm : ContDiff ℝ 1 (fun z : Vec d => euclideanSqDist z x) :=
    (contDiff_euclideanSqDist_left x).of_le (by simp)
  refine Foundations.Extension.hasLocalInwardDirections_iUnion_constraints _ _ (fun b => ?_)
    (fun y _ => ?_)
  · cases b
    · exact hsm.sub contDiff_const
    · exact contDiff_const.sub hsm
  · have hgap : (1.10 * R) ^ 2 < (1.60 * R) ^ 2 :=
      pow_lt_pow_left₀ (by linarith only [hR]) (by positivity) two_ne_zero
    have hder (e : Vec d) : fderiv ℝ (fun z => euclideanSqDist z x) y e =
        2 * vecDot (y - x) e := Foundations.Extension.fderiv_euclideanSqDist_apply x y e
    have hpos (hy : 0 < euclideanSqDist y x) : 0 < vecDot (y - x) (y - x) := hy
    by_cases hin : euclideanSqDist y x - (1.10 * R) ^ 2 = 0
    · have hy : 0 < euclideanSqDist y x := by
        rw [sub_eq_zero.mp hin]
        positivity
      refine ⟨y - x, fun b hb => ?_⟩
      cases b
      · change 0 < fderiv ℝ (fun z => euclideanSqDist z x - (1.10 * R) ^ 2) y (y - x)
        rw [fderiv_sub_const, hder]
        exact mul_pos two_pos (hpos hy)
      · exfalso
        change (1.60 * R) ^ 2 - euclideanSqDist y x = 0 at hb
        linarith only [hb, hin, hgap]
    · refine ⟨-(y - x), fun b hb => ?_⟩
      cases b
      · exact (hin hb).elim
      · change (1.60 * R) ^ 2 - euclideanSqDist y x = 0 at hb
        have hy : 0 < euclideanSqDist y x := by
          rw [← sub_eq_zero.mp hb]
          positivity
        change 0 < fderiv ℝ (fun z => (1.60 * R) ^ 2 - euclideanSqDist z x) y (-(y - x))
        rw [fderiv_const_sub, neg_apply, map_neg, neg_neg, hder]
        exact mul_pos two_pos (hpos hy)

theorem clearing_annulus_isBounded (x : Vec d) {R : ℝ} (hR : 0 < R) :
    Bornology.IsBounded (clearA x R) := by
  refine (Metric.isBounded_ball.subset
    (euclideanBall_subset_supBall (x₀ := x) (R := 1.60 * R) (by positivity))).subset
    fun y hy => ?_
  exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr hy.2

/-- The closure of the source annulus is the closed annulus. -/
theorem closure_clearA (x : Vec d) {R : ℝ} (hR : 0 < R) :
    closure (clearA x R) = {y | 1.10 * R ≤ vecEuclideanNorm (y - x) ∧
      vecEuclideanNorm (y - x) ≤ 1.60 * R} := by
  have hf : Continuous fun y : Vec d => vecEuclideanNorm (y - x) :=
    continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)
  apply Subset.antisymm
  · exact closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩)
      ((isClosed_le continuous_const hf).inter (isClosed_le hf continuous_const))
  · rintro y ⟨h₁, h₂⟩
    set t := vecEuclideanNorm (y - x) with ht
    have htpos : 0 < t := lt_of_lt_of_le (by positivity) h₁
    let c : ℝ → Vec d := fun s => x + (s / t) • (y - x)
    have hc : Continuous c := by
      exact continuous_const.add ((continuous_id.div_const t).smul continuous_const)
    have hct : c t = y := by
      change x + (t / t) • (y - x) = y
      rw [div_self htpos.ne', one_smul, add_sub_cancel]
    have hlt : 1.10 * R < 1.60 * R := by linarith only [hR]
    have hmem : t ∈ closure (Ioo (1.10 * R) (1.60 * R)) := by
      rw [closure_Ioo hlt.ne]
      exact ⟨h₁, h₂⟩
    have hmaps : MapsTo c (Ioo (1.10 * R) (1.60 * R)) (clearA x R) := by
      intro s hs
      have hspos : 0 < s := lt_trans (by positivity) hs.1
      have hn : vecEuclideanNorm (c s - x) = s := by
        change vecEuclideanNorm (x + (s / t) • (y - x) - x) = s
        rw [add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_pos (div_pos hspos htpos),
          ← ht, div_mul_cancel₀ s htpos.ne']
      change 1.10 * R < vecEuclideanNorm (c s - x) ∧ vecEuclideanNorm (c s - x) < 1.60 * R
      rw [hn]
      exact hs
    have h := map_mem_closure hc hmem hmaps
    rwa [hct] at h

end IsotropicDrift.Construction
