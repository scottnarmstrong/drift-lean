/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import IsotropicDrift.Foundations.GeomGram.Radial
import IsotropicDrift.Foundations.GeomGram.Solve
import IsotropicDrift.Proofs.FixedObstacle.Sphere

/-!
# The affine plane of a common sphere

The common parent spheres lie on a round sphere in the affine plane
specified by the normal equations (Section 7 of an earlier version).
-/

@[expose] public section

namespace IsotropicDrift.Construction

open PDE Set IsotropicDrift.Foundations

variable {d : ℕ} {ι : Type*}

private theorem dot_sum₂ (x y z : Vec d) :
    vecDot x (y + z) = vecDot x y + vecDot x z := by
  simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot_smul₂ (x y : Vec d) (a : ℝ) :
    vecDot x (a • y) = a * vecDot x y := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Subspace of vectors whose normal coordinates are proportional to the reciprocal radii. -/
def commonSphereSubspace (v : ι → Vec d) (a : ι → ℝ) : Submodule ℝ (Vec d) where
  carrier := {x | ∃ c : ℝ, ∀ i, vecDot (v i) x = c * a i}
  zero_mem' := ⟨0, fun i => by simp [vecDot]⟩
  add_mem' := by
    rintro x y ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r + s, fun i => by rw [dot_sum₂, hr, hs, add_mul]⟩
  smul_mem' := by
    rintro t x ⟨r, hr⟩
    exact ⟨t * r, fun i => by rw [dot_smul₂, hr, mul_assoc]⟩

private theorem dot_curvature_eq_of_rows (v : ι → Vec d)
    {w y : Vec d} (hw : w ∈ Submodule.span ℝ (range v))
    (c : ℝ) (h : ∀ i, vecDot (v i) y = c * vecDot (v i) w) :
    vecDot y w = c * vecNormSq w := by
  have hy : ∀ i, vecDot (v i) (y - c • w) = 0 := by
    intro i
    have he : y - c • w = y + (-c) • w := by rw [sub_eq_add_neg, neg_smul]
    rw [he, dot_sum₂, dot_smul₂, h]
    ring
  have hz := vecDot_eq_zero_of_mem_span hy hw
  rw [sub_eq_add_neg, ← neg_smul, dot_sum₂, dot_smul₂] at hz
  change vecDot w y + -c * vecNormSq w = 0 at hz
  rw [vecDot_comm]
  linarith only [hz]

/-- The parent equations describe a sphere in an affine subspace. -/
theorem common_spheres_iff_sphere_in_plane (parent : ι → LBall d)
    (hb : ∀ i, 0 < (parent i).radius) {p w z : Vec d}
    (hp : ∀ i, vecEuclideanNorm (p - (parent i).center) = (parent i).radius)
    (hW : ∀ i, vecDot (radialDir (parent i).center p) w = (parent i).radius⁻¹)
    (hw : w ∈ Submodule.span ℝ (range fun i => radialDir (parent i).center p))
    (hw0 : w ≠ 0) :
    let center := p - (vecNormSq w)⁻¹ • w
    (∀ i, vecEuclideanNorm (z - (parent i).center) = (parent i).radius) ↔
      vecNormSq (z - center) = (vecEuclideanNorm w)⁻¹ ^ 2 ∧
        z - center ∈ commonSphereSubspace (fun i => radialDir (parent i).center p)
          (fun i => (parent i).radius⁻¹) := by
  let N (i : ι) := radialDir (parent i).center p
  let a (i : ι) := (parent i).radius⁻¹
  let y := z - p
  let k := vecNormSq w
  let c := k⁻¹
  have hk : 0 < k := lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm fun h => hw0 (vecNormSq_eq_zero_iff.mp h))
  have hck : c * k = 1 := inv_mul_cancel₀ hk.ne'
  have hr : (vecEuclideanNorm w)⁻¹ ^ 2 = c := by
    rw [inv_pow, vecEuclideanNorm_sq]
  have hz : z - (p - c • w) = y + c • w := by unfold y; abel
  have hyz : p + y = z := by unfold y; abel
  have hcurve : vecNormSq (y + c • w) = vecNormSq y + 2 * c * vecDot w y + c := by
    rw [vecNormSq_add_expand, dot_smul₂, vecNormSq_smul, vecDot_comm y w]
    change vecNormSq y + 2 * (c * vecDot w y) + c ^ 2 * k = _
    have hh := congrArg (fun t : ℝ => c * t) hck
    linarith only [hh]
  change (∀ i, vecEuclideanNorm (z - (parent i).center) = (parent i).radius) ↔
    vecNormSq (z - (p - c • w)) = (vecEuclideanNorm w)⁻¹ ^ 2 ∧
      z - (p - c • w) ∈ commonSphereSubspace N a
  rw [hz, hr, hcurve]
  constructor
  · intro hs
    have hrow (i : ι) : vecDot (N i) y = -(vecNormSq y / 2) * a i := by
      have hy := (add_norm_eq_radius_iff (parent i) (hb i) (hp i) y).mp (hyz.symm ▸ hs i)
      change vecDot (N i) y = -(vecNormSq y / 2) * a i
      rw [hy]
      unfold a
      field_simp
    have hdot : vecDot w y = -(vecNormSq y / 2) * k := by
      rw [vecDot_comm]
      exact dot_curvature_eq_of_rows N hw _ (fun i => (hW i).symm ▸ hrow i)
    refine ⟨?_, ⟨c - vecNormSq y / 2, fun i => ?_⟩⟩
    · rw [hdot]
      have h := congrArg (fun t : ℝ => vecNormSq y * t) hck
      linarith only [h]
    · rw [dot_sum₂, dot_smul₂, hrow, hW]
      change -(vecNormSq y / 2) * a i + c * a i = _
      ring
  · rintro ⟨hs, u, hu⟩ i
    have hrow (i : ι) : vecDot (N i) y = (u - c) * a i := by
      have hh : vecDot (N i) (y + c • w) = u * a i := hu i
      rw [dot_sum₂, dot_smul₂, hW] at hh
      change vecDot (N i) y + c * a i = u * a i at hh
      linarith only [hh]
    have hdot : vecDot w y = (u - c) * k := by
      rw [vecDot_comm]
      exact dot_curvature_eq_of_rows N hw _ (fun i => (hW i).symm ▸ hrow i)
    rw [hdot] at hs
    have hprod := congrArg (fun t : ℝ => 2 * (u - c) * t) hck
    have hcoef : u - c = -(vecNormSq y / 2) := by linarith only [hs, hprod]
    rw [← hyz]
    apply (add_norm_eq_radius_iff (parent i) (hb i) (hp i) y).mpr
    rw [hrow, hcoef]
    unfold a
    field_simp

end IsotropicDrift.Construction
