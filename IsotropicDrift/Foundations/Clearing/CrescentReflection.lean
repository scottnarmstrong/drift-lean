/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Clearing.CrescentSigns
public import IsotropicDrift.Foundations.Neumann.LevelReflection
public import IsotropicDrift.Foundations.Neumann.CrescentTemplate
public import IsotropicDrift.Foundations.Neumann.TransverseDensity

/-!
# Sobolev reflection from an orthant shell

Section 4 of an earlier version, proof step `e.annular.8`. Reflect the scalar
potential evenly across one flat face. The normal component of the weak
gradient changes sign, while the tangential components reflect evenly.
-/

public section

open Set MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open Poincare Neumann Gluing

variable {d : ℕ}

/-- The normalized round shell is bounded. -/
theorem bounded_unit_annulus : Bornology.IsBounded (roundAnnulus (0 : Vec d) 1 2) :=
  (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) (by norm_num : (0 : ℝ) < 2))
    |>.isBoundedDomain.isBounded |>.subset sdiff_subset

private theorem orthantShell_eq_unitCrescent (I : Finset (Fin d)) :
    orthantShell I 2 = unitCrescent I (ContinuousLinearMap.id ℝ (Vec d)) 0 := by
  ext x
  rw [mem_unitCrescent, Neumann.roundAnnulus_eq_ball_sdiff_closedBall _
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2)]
  simp only [orthantShell, positiveOrthant, mem_inter_iff, mem_ofPred_eq,
    ContinuousLinearMap.id_apply, Pi.zero_apply, zero_mul, add_zero, IsotropicDrift.Foundations.roundAnnulus]

/-- Restrictions of smooth functions approximate Sobolev data on every
reference parent orthant, including at its radial and planar corners. -/
theorem approxW1p_orthantShell (I : Finset (Fin d)) {p : ℝ} (hp : 1 ≤ p)
    (u : W1pFunction (orthantShell I 2) (ENNReal.ofReal p)) :
    TraceLane.ApproxW1p (orthantShell I 2) p u := by
  revert u
  rw [orthantShell_eq_unitCrescent]
  intro u
  apply approxW1p_of_transverse_faces (fun j => contDiff_crescentWall I _ j) ?_
    (fun x _ => reference_crescent_transverse I x) hp u
  exact (bounded_unit_annulus (d := d)).subset
    (fun x hx => by
      have H := (mem_unitCrescent.mp hx).1
      rwa [Neumann.roundAnnulus_eq_ball_sdiff_closedBall _
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2)] at H)

/-- The flat side with an additional positive coordinate is the smaller
orthant shell. -/
theorem orthantShell_insert_eq_levelSide (I : Finset (Fin d)) (i : Fin d) :
    orthantShell (insert i I) 2 = levelSide (orthantShell I 2) (fun x => -x i) 0 true := by
  ext x
  simp only [orthantShell, positiveOrthant, levelSide, mem_inter_iff, mem_ofPred_eq,
    Finset.forall_mem_insert, neg_lt_zero]
  tauto

/-- A coordinate reflection exchanges the two strict sides when that
coordinate has no existing sign constraint. -/
theorem preimage_levelSide_coordinateReflection (I : Finset (Fin d))
    (i : Fin d) (hi : i ∉ I) :
    coordinateReflection ({i} : Finset (Fin d)) ⁻¹'
        levelSide (orthantShell I 2) (fun x => -x i) 0 true =
      levelSide (orthantShell I 2) (fun x => -x i) 0 false := by
  have hch : signChamber (insert i I) ({i} : Finset (Fin d)) 2 =
      levelSide (orthantShell I 2) (fun x => -x i) 0 false := by
    ext x
    rw [mem_signChamber_iff]
    simp only [Finset.forall_mem_insert, Finset.mem_singleton_self, ite_true,
      orthantShell, positiveOrthant, levelSide, mem_inter_iff, mem_ofPred_eq,
      neg_pos]
    have he : (∀ j ∈ I, if j ∈ ({i} : Finset (Fin d)) then x j < 0 else 0 < x j) ↔
        ∀ j ∈ I, 0 < x j := by
      refine forall₂_congr fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp only [Finset.mem_singleton, hji, ite_false]
    rw [he]
    tauto
  rw [← orthantShell_insert_eq_levelSide, ← hch]
  rfl

/-- A coordinate reflection preserves each basis line. -/
theorem coordinateReflection_basisVec (s : Finset (Fin d)) (i : Fin d) :
    coordinateReflection s (basisVec i) = (if i ∈ s then -1 else 1 : ℝ) • basisVec i := by
  funext j
  by_cases hj : j = i
  · subst j
    by_cases hi : i ∈ s <;>
      simp only [coordinateReflection_apply, hi, ite_true, ite_false, basisVec_apply, Pi.smul_apply,
        smul_eq_mul, mul_one]
  · simp only [coordinateReflection_apply, basisVec_apply, hj, ite_false, neg_zero,
      ite_self, Pi.smul_apply, smul_eq_mul, mul_zero]

/-- The reflected gradient has odd normal and even tangential components,
for any number of coordinate reflections. -/
theorem pullbackGradient_coordinateReflection (s : Finset (Fin d)) (G : Vec d → Vec d) :
    pullbackGradient (coordinateReflection s) G =
      fun x => coordinateReflection s (G (coordinateReflection s x)) := by
  funext x i
  change vecDot (G (coordinateReflection s x))
    (fderiv ℝ (coordinateReflection s).toContinuousLinearMap x (basisVec i)) = _
  rw [ContinuousLinearMap.fderiv, ContinuousLinearEquiv.coe_coe,
    coordinateReflection_basisVec, coordinateReflection_apply]
  have h (a : ℝ) (y : Vec d) : vecDot y (a • basisVec i) = a * y i := by
    rw [← vecDot_basisVec_right y i]
    unfold vecDot
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  rw [h]
  split <;> simp

/-- Reflect an orthant-shell Sobolev function across one of its planar faces.
The result is a Sobolev function on the larger shell with the remaining
parent constraints. -/
theorem exists_w1p_reflected_orthantShell_insert (I : Finset (Fin d))
    (i : Fin d) (hi : i ∉ I) {p : ℝ} (hp : 1 ≤ p)
    (u : W1pFunction (orthantShell (insert i I) 2) (ENNReal.ofReal p)) :
    ∃ w : W1pFunction (orthantShell I 2) (ENNReal.ofReal p),
      EqOn w.toFun u.toFun (orthantShell (insert i I) 2) ∧
      EqOn w.grad u.grad (orthantShell (insert i I) 2) ∧
      EqOn w.toFun (u.toFun ∘ coordinateReflection {i})
        (levelSide (orthantShell I 2) (fun x => -x i) 0 false) ∧
      EqOn w.grad (fun x => coordinateReflection {i} (u.grad (coordinateReflection {i} x)))
        (levelSide (orthantShell I 2) (fun x => -x i) 0 false) := by
  revert u
  rw [orthantShell_insert_eq_levelSide]
  intro u
  let U := orthantShell I 2
  let g : Vec d → ℝ := fun x => -x i
  let S := coordinateReflection ({i} : Finset (Fin d))
  have ho := isOpen_orthantShell I 2
  have hg : Continuous g := (continuous_apply i).neg
  have hb : Bornology.IsBounded U :=
    (bounded_unit_annulus (d := d)).subset inter_subset_left
  have hnull : volume {x | g x = 0} = 0 := by
    simpa only [g, neg_eq_zero] using volume_flat_level i 0
  have hS : ContDiffOn ℝ 1 S U := S.toContinuousLinearMap.contDiff.contDiffOn
  have hfix : ∀ x ∈ U, g x = 0 → S x = x := by
    intro x _ hx
    funext j
    by_cases hji : j = i
    · subst j
      have hx0 : x i = 0 := neg_eq_zero.mp hx
      simp only [S, coordinateReflection_apply, Finset.mem_singleton_self, ite_true, hx0, neg_zero]
    · simp only [S, coordinateReflection_apply, Finset.mem_singleton, hji, ite_false]
  have hpre := preimage_levelSide_coordinateReflection I i hi
  have hm : MapsTo S (levelSide U g 0 false) (levelSide U g 0 true) :=
    fun x hx => show x ∈ S ⁻¹' levelSide U g 0 true from hpre.symm ▸ hx
  have hmap : Measure.map S (volumeOn (levelSide U g 0 false)) ≤
      (1 : ℝ≥0∞) • volumeOn (levelSide U g 0 true) := by
    rw [one_smul, ← hpre]
    exact ((measurePreserving_coordinateReflection {i}).restrict_preimage
      (isOpen_levelSide ho hg 0 true).measurableSet).map_eq.le
  have hbound (x : Vec d) (_ : x ∈ levelSide U g 0 false) (j : Fin d) :
      vecEuclideanNorm (fderiv ℝ S x (basisVec j)) ≤ 1 := by
    change vecEuclideanNorm (fderiv ℝ S.toContinuousLinearMap x (basisVec j)) ≤ 1
    rw [ContinuousLinearMap.fderiv, ContinuousLinearEquiv.coe_coe,
      vecEuclideanNorm_coordinateReflection, vecEuclideanNorm_basisVec]
  have hu : TraceLane.ApproxW1p (levelSide U g 0 true) p u := by
    have H : ∀ w : W1pFunction (levelSide U g 0 true) (ENNReal.ofReal p),
        TraceLane.ApproxW1p (levelSide U g 0 true) p w := by
      dsimp only [U, g]
      rw [← orthantShell_insert_eq_levelSide]
      exact approxW1p_orthantShell (insert i I) hp
    exact H u
  obtain ⟨w, hv, hd, hv', hd'⟩ := exists_w1p_reflected_across_level ho hb hg hnull hS
    S.continuous.measurable hfix hm ENNReal.one_ne_top hmap zero_le_one hbound hp u hu
  refine ⟨w, hv, hd, hv', ?_⟩
  rwa [pullbackGradient_coordinateReflection] at hd'

end IsotropicDrift.Foundations.Clearing
