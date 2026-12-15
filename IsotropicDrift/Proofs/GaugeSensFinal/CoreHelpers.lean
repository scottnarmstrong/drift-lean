/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitFill
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.Excess.OpNormFacts
import IsotropicDrift.Foundations.Gluing.LevelInterface
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Small facts for the assembly of the gauge sensitivity lemma

The paper, Section 12: the operator norm bound from a pointwise
bound on the action; the set `D₀^♭` (closed balls) agrees almost everywhere with `D₀ ∖ H'(6)`
(open balls); the norm of `G/χ`.
-/

public section

open MeasureTheory Set Filter PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem matOpNorm_le_max_of_bound {a : Mat d} {M : ℝ}
    (h : ∀ ξ : Vec d, vecEuclideanNorm (matVecMul a ξ) ≤ M * vecEuclideanNorm ξ) :
    matOpNorm a ≤ max M 0 :=
  matOpNorm_le_of_opNormLe (le_max_right _ _) fun ξ =>
    (h ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _))

theorem ae_closedEBall_imp_eBall (hd : 3 ≤ d) (z : Vec d) (r : ℝ) :
    ∀ᵐ x ∂volume, x ∈ closedEBall z r → x ∈ eBall z r := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rcases lt_trichotomy r 0 with hneg | hzero | hpos
  · exact ae_of_all _ fun x hx =>
      False.elim ((vecEuclideanNorm_nonneg (x - z)).not_gt (lt_of_le_of_lt hx hneg))
  · subst r
    have hz : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ ({z} : Set (Vec d)) := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using (measure_singleton z : volume {z} = 0)
    filter_upwards [hz] with x hx h
    have hnorm : vecEuclideanNorm (x - z) = 0 :=
      le_antisymm h (vecEuclideanNorm_nonneg _)
    exact False.elim (hx (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp hnorm)))
  · have hnull : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ euclideanSphere z r := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using Foundations.Gluing.volume_euclideanSphere z hpos
    exact hnull.mono fun x hx h => by
      change vecEuclideanNorm (x - z) < r
      refine lt_of_le_of_ne h fun he => hx ?_
      change euclideanSqDist x z = r ^ 2
      rw [euclideanSqDist, ← vecEuclideanNorm_sq, he]

/-- `D₀^♭` (closed balls) and `D₀ ∖ H'(6)` (open balls) agree almost everywhere. -/
theorem flat_ae_eq (hd : 3 ≤ d) (D : Set (Vec d)) (Iu : Finset (Label d)) :
    (D \ ⋃ β ∈ Iu, closedEBall β.center (6 * (cRad d * β.radius))) =ᵐ[volume]
      D \ fillBalls (↑Iu : Set (Label d)) 6 := by
  have hb := ae_all_iff.2 fun β : ↥Iu =>
    ae_closedEBall_imp_eBall hd β.1.center (6 * (cRad d * β.1.radius))
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hb] with x hx
  constructor
  · rintro ⟨hxD, hxc⟩
    refine ⟨hxD, fun hxo => hxc ?_⟩
    obtain ⟨β, hβ, hβx⟩ := mem_iUnion₂.mp hxo
    refine mem_iUnion₂.mpr ⟨β, hβ, ?_⟩
    exact le_of_lt (show vecEuclideanNorm (x - β.center) < _ from hβx)
  · rintro ⟨hxD, hxo⟩
    refine ⟨hxD, fun hxc => hxo ?_⟩
    obtain ⟨β, hβ, hβx⟩ := mem_iUnion₂.mp hxc
    exact mem_iUnion₂.mpr ⟨β, hβ, hx ⟨β, hβ⟩ hβx⟩

/-- The magnitude of `G/χ` for positive `χ`. -/
theorem vecEuclideanNorm_div_ae {D : Set (Vec d)} {G : Vec d → Vec d} {χ : Vec d → ℝ}
    (hχ : ∀ᵐ x ∂volume.restrict D, 0 < χ x) :
    (fun x => vecEuclideanNorm (fun i => G x i / χ x)) =ᵐ[volume.restrict D]
      fun x => vecEuclideanNorm (G x) / χ x := by
  filter_upwards [hχ] with x hx
  have : (fun i => G x i / χ x) = (χ x)⁻¹ • G x := by
    funext i
    simp [div_eq_inv_mul]
  rw [this, vecEuclideanNorm_smul, abs_of_pos (inv_pos.2 hx), inv_mul_eq_div]

end IsotropicDrift.Construction

end
