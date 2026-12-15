/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.CrescentGeometry

/-!
# The orthant shell template

The straightened shell in Section 4 of an earlier version, is a round shell
restricted by coordinate halfspaces. Its connectedness and the common
inward directions at its corners are stable starting data for energy
estimates on the physical crescents.
-/

public section

open PDE Set Filter Topology

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ}

local notation "Iₗ" => (ContinuousLinearMap.id ℝ (Vec d))

private theorem mem_reference_crescent {J : Finset (Fin d)} {x : Vec d} :
    x ∈ unitCrescent J Iₗ 0 ↔ x ∈ roundAnnulus 0 1 2 ∧ ∀ i ∈ J, 0 < x i := by
  rw [mem_unitCrescent]
  simp only [ContinuousLinearMap.id_apply, Pi.zero_apply, zero_mul, add_zero]

private theorem vecEuclideanNorm_pos_of_coord_pos {x : Vec d} {i : Fin d} (hi : 0 < x i) :
    0 < vecEuclideanNorm x :=
  (abs_pos.mpr hi.ne').trans_le (abs_apply_le_vecEuclideanNorm x i)

private theorem reference_shell_image (J : Finset (Fin d)) (hJ : J.Nonempty) :
    Set.image (fun q : ℝ × Vec d => (q.1 / vecEuclideanNorm q.2) • q.2)
      (Ioo 1 2 ×ˢ {x | ∀ i ∈ J, 0 < x i}) = unitCrescent J Iₗ 0 := by
  obtain ⟨j, hj⟩ := hJ
  ext x
  constructor
  · rintro ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
    have hn := vecEuclideanNorm_pos_of_coord_pos (hy j hj)
    have hdiv : 0 < r / vecEuclideanNorm y := div_pos (zero_lt_one.trans hr.1) hn
    refine mem_reference_crescent.mpr ⟨?_, fun i hi => mul_pos hdiv (hy i hi)⟩
    change 1 < vecEuclideanNorm ((r / vecEuclideanNorm y) • y - 0) ∧
      vecEuclideanNorm ((r / vecEuclideanNorm y) • y - 0) < 2
    rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos hdiv, div_mul_cancel₀ _ hn.ne']
    exact hr
  · intro hx
    obtain ⟨hr, hy⟩ := mem_reference_crescent.mp hx
    change 1 < vecEuclideanNorm (x - 0) ∧ vecEuclideanNorm (x - 0) < 2 at hr
    rw [sub_zero] at hr
    refine ⟨(vecEuclideanNorm x, x), ⟨hr, hy⟩, ?_⟩
    simp only [div_self (zero_lt_one.trans hr.1).ne', one_smul]

/-- The orthant shell is preconnected in dimension at least two, including
the case of no parent faces. -/
theorem isPreconnected_reference_crescent (hd : 2 ≤ d) (J : Finset (Fin d)) :
    IsPreconnected (unitCrescent J Iₗ 0) := by
  by_cases hJ : J.Nonempty
  · obtain ⟨j, hj⟩ := hJ
    let S : Set (Vec d) := {x | ∀ i ∈ J, 0 < x i}
    have hConv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab i hi
      change 0 < a * x i + b * y i
      have hs : 0 < a ∨ 0 < b := by
        by_contra! hh
        linarith only [hh.1, hh.2, hab]
      rcases hs with ha' | hb'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i hi)) (mul_nonneg hb (hy i hi).le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hx i hi).le) (mul_pos hb' (hy i hi))
    rw [← reference_shell_image J (show J.Nonempty from ⟨j, hj⟩)]
    refine (isPreconnected_Ioo.prod hConv.isPreconnected).image _ ?_
    exact (continuous_fst.continuousOn.div
      (continuous_vecEuclideanNorm.comp continuous_snd).continuousOn
      (fun _ hq => (vecEuclideanNorm_pos_of_coord_pos (hq.2 j hj)).ne')).smul
        continuous_snd.continuousOn
  · have heq : unitCrescent J Iₗ 0 = roundAnnulus 0 1 2 := by
      ext x
      rw [mem_reference_crescent]
      exact and_iff_left (fun i hi => (hJ ⟨i, hi⟩).elim)
    rw [heq]
    exact isPreconnected_roundAnnulus hd 0 zero_le_one

/-- The orthant shell has interior points. -/
theorem reference_crescent_nonempty (hd : 0 < d) (J : Finset (Fin d)) :
    (unitCrescent J Iₗ 0).Nonempty := by
  let y : Vec d := fun _ => 1
  let i : Fin d := ⟨0, hd⟩
  have hn := vecEuclideanNorm_pos_of_coord_pos (show 0 < y i by exact zero_lt_one)
  let t := (3 / 2 : ℝ) / vecEuclideanNorm y
  have ht : 0 < t := div_pos (by norm_num) hn
  refine ⟨t • y, mem_reference_crescent.mpr ⟨?_, ?_⟩⟩
  · change 1 < vecEuclideanNorm (t • y - 0) ∧ vecEuclideanNorm (t • y - 0) < 2
    rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos ht]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hn.ne']
    norm_num
  · intro j _
    change 0 < t * 1
    rwa [mul_one]

private theorem dot_reference_inward (J : Finset (Fin d)) (x : Vec d) (σ : ℝ) :
    vecDot x (fun i => if i ∈ J ∧ x i = 0 then (1 : ℝ) else σ * x i) =
      σ * vecNormSq x := by
  classical
  rw [vecDot, vecNormSq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J ∧ x i = 0
  · simp only [hi.2, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero]
  · simp only [ite_eq_right hi]
    ring

/-- At all points satisfying the closed orthant-shell inequalities, the
active walls have a direction of simultaneous strict increase. -/
theorem reference_crescent_transverse (J : Finset (Fin d)) (x : Vec d) :
    ∃ e : Vec d, ∀ k, crescentWall J (Iₗ, 0) k x = 0 →
      0 < fderiv ℝ (crescentWall J (Iₗ, 0) k) x e := by
  classical
  let σ : ℝ := if vecNormSq x = 4 then -1 else 1
  let e : Vec d := fun i => if i ∈ J ∧ x i = 0 then 1 else σ * x i
  have hd : vecDot x e = σ * vecNormSq x := dot_reference_inward J x σ
  refine ⟨e, ?_⟩
  rintro (b | i) h
  · cases b
    · change vecNormSq x - 1 = 0 at h
      have hq' : vecNormSq x = 1 := sub_eq_zero.mp h
      have hs : σ = 1 := by simp [σ, hq']
      rw [fderiv_crescentWall_inner, hd, hs, hq']
      norm_num
    · change 4 - vecNormSq x = 0 at h
      have hq' : vecNormSq x = 4 := (sub_eq_zero.mp h).symm
      have hs : σ = -1 := by simp [σ, hq']
      rw [fderiv_crescentWall_outer, hd, hs, hq']
      norm_num
  · by_cases hi : i ∈ J
    · have he : x i = 0 := by
        simpa only [crescentWall, ite_eq_left hi, ContinuousLinearMap.id_apply,
          Pi.zero_apply, zero_mul, add_zero] using h
      rw [fderiv_crescentWall_parent J _ hi]
      simpa only [ContinuousLinearMap.id_apply, Pi.zero_apply, zero_mul, add_zero,
        e, ite_eq_left (And.intro hi he)] using zero_lt_one
    · simp only [crescentWall, ite_eq_right hi, one_ne_zero] at h

end IsotropicDrift.Foundations.Neumann
