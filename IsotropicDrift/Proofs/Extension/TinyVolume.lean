/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Fixed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import IsotropicDrift.Proofs.Extension.DensityPocket
import IsotropicDrift.Proofs.Extension.DensitySelection
import IsotropicDrift.Proofs.FixedObstacle.Bounds
import IsotropicDrift.Proofs.FixedObstacle.Decision
import IsotropicDrift.Proofs.Hierarchy.Volume
import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic.Linarith

/-!
# The volume of tiny retained balls of one generation

Disjoint dilates of the tiny balls at one generation fit in the
triple observation ball, as used in Section 8 of an earlier version.
-/

public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The tiny balls of a single generation cost at most the volume fraction
`(3 * ε)^d`, including their null spherical boundaries. -/
theorem volume_tiny_retained_generation_le {Bs : Set (LBall d)}
    (hloc : LocallyFinite (fun B : Bs => B.val.ball)) (hpos : ∀ B ∈ Bs, 0 < B.radius)
    {z : Vec d} {r e R : ℝ} (hr : 0 < r) (he : 0 < e) (he₁ : e ≤ 1) (hR : 1 / e ≤ R)
    (hsep : ∀ B ∈ Bs, ∀ D ∈ Bs, B ≠ D → B.label.generation = D.label.generation →
      R * (B.radius + D.radius) ≤ vecEuclideanNorm (B.center - D.center)) (j : ℕ) :
    volume (⋃ B ∈ {B ∈ Bs | B.label.generation = j ∧ B.radius < e * r ∧
      (closure B.ball ∩ eBall z r).Nonempty}, closure B.ball) ≤
      ENNReal.ofReal ((3 * e) ^ d) * volume (eBall z r) := by
  let T := {B : Bs | B.val.label.generation = j ∧ B.val.radius < e * r ∧
    (closure B.val.ball ∩ eBall z r).Nonempty}
  have hT : T.Finite := (finite_retained_contacts hloc z hr).subset (fun _ h => h.2.2)
  let : Countable T := hT.countable.to_subtype
  let p (B : T) := B.val.val.center
  let b (B : T) := B.val.val.radius
  let W (B : T) := eBall (p B) (b B / e)
  have hb (B : T) : 0 < b B := hpos _ B.val.property
  have heq : (⋃ B ∈ {B ∈ Bs | B.label.generation = j ∧ B.radius < e * r ∧
      (closure B.ball ∩ eBall z r).Nonempty}, closure B.ball) =
      ⋃ B : T, closure B.val.val.ball := by
    ext x
    constructor
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨⟨B, hB.1⟩, hB.2⟩, hxB⟩
    · intro hx
      obtain ⟨B, hxB⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨B.val.val, ⟨B.val.property, B.property⟩, hxB⟩
  have hdis : Pairwise (fun i l : T => Disjoint (W i) (W l)) := by
    intro i l hil
    apply Set.disjoint_left.mpr
    intro x hxi hxl
    have hne : i.val.val ≠ l.val.val := fun h => hil (Subtype.ext (Subtype.ext h))
    have hj : i.val.val.label.generation = l.val.val.label.generation :=
      i.property.1.trans l.property.1.symm
    have h := hsep _ i.val.property _ l.val.property hne hj
    have hR' := mul_le_mul_of_nonneg_right hR (add_nonneg (hb i).le (hb l).le)
    have hdist := norm_sub_le_path (p i) x (p l)
    rw [vecEuclideanNorm_sub_comm (p i) x] at hdist
    have hl : vecEuclideanNorm (x - p l) < b l / e := hxl
    have hi : vecEuclideanNorm (x - p i) < b i / e := hxi
    change R * (b i + b l) ≤ vecEuclideanNorm (p i - p l) at h
    rw [one_div_mul_eq_div, add_div] at hR'
    linarith only [h, hR', hdist, hi, hl]
  have hsub : (⋃ B : T, W B) ⊆ eBall z (3 * r) := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    have hi : vecEuclideanNorm (x - p i) < b i / e := hxi
    have hdist := norm_sub_le_path x (p i) z
    rw [vecEuclideanNorm_sub_comm (p i) z] at hdist
    have hd := retained_center_dist_lt_of_contact (hb i) i.property.2.2
    have hbt : b i < e * r := i.property.2.1
    have hbr : b i < r := hbt.trans_le (mul_le_of_le_one_left hr.le he₁)
    have hD : b i / e < r := (div_lt_iff₀ he).mpr (by rwa [mul_comm])
    change vecEuclideanNorm (x - z) < 3 * r
    linarith only [hi, hdist, hd, hbr, hD]
  have hScale (B : T) : volume (closure B.val.val.ball) = ENNReal.ofReal (e ^ d) * volume (W B) := by
    change volume (closure (eBall (p B) (b B))) = _
    have hf : volume (frontier (eBall (p B) (b B))) = 0 := by
      rw [GoodLambda.eBall_eq_roundBall _ (hb B)]
      exact (convex_euclideanBall _ _).addHaar_frontier volume
    rw [measure_closure_of_null_frontier hf]
    unfold W
    rw [volume_eBall_scale (p B) (p B) (div_pos (hb B) he) (hb B)]
    have h : b B / (b B / e) = e := by field_simp [(hb B).ne']
    rw [h]
  rw [heq]
  calc
    _ ≤ ∑' B : T, volume (closure B.val.val.ball) := measure_iUnion_le _
    _ = ENNReal.ofReal (e ^ d) * volume (⋃ B : T, W B) := by
      simp only [hScale]
      rw [ENNReal.tsum_mul_left, measure_iUnion hdis (fun B => (isOpen_eBall (p B) (b B / e)).measurableSet)]
    _ ≤ ENNReal.ofReal (e ^ d) * volume (eBall z (3 * r)) :=
      mul_le_mul_right (measure_mono hsub) _
    _ = _ := by
      rw [volume_eBall_scale z z hr (mul_pos (by norm_num) hr), ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg he.le d), ← mul_pow]
      congr 2
      field_simp

end IsotropicDrift.Construction

end
