/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateStage3.Norms
import IsotropicDrift.Proofs.UpdateStage3.Algebra

/-!
# Cauchy–Schwarz for `L²` vector fields, in squared-integral form

`stage3_cs`: `|∫_S G·H| ≤ (∫_S |G|²)^{1/2} (∫_S |H|²)^{1/2}` for `G, H ∈ L²(S)`;
`stage3_normSq_integral_add_le`: the triangle inequality for the squared integrals.
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- The pairing of two `L²` fields is integrable. -/
theorem stage3_integrableOn_vecDot {S : Set (Vec d)} {G H : Vec d → Vec d}
    (hG : VecMemLp 2 S G) (hH : VecMemLp 2 S H) : IntegrableOn (fun x => vecDot (G x) (H x)) S := by
  unfold vecDot
  exact integrable_finsetSum _ fun i _ => (hG i).integrable_mul (hH i)

/-- **Cauchy–Schwarz** for `L²` vector fields. -/
theorem stage3_cs {S : Set (Vec d)} {G H : Vec d → Vec d}
    (hG : VecMemLp 2 S G) (hH : VecMemLp 2 S H) :
    |∫ x in S, vecDot (G x) (H x)| ≤
      Real.sqrt (∫ x in S, vecNormSq (G x)) * Real.sqrt (∫ x in S, vecNormSq (H x)) := by
  set A : ℝ := ∫ x in S, vecNormSq (G x) with hA
  set B : ℝ := ∫ x in S, vecNormSq (H x) with hB
  set I : ℝ := ∫ x in S, vecDot (G x) (H x) with hI
  have hiG := stage3_integrableOn_vecNormSq hG
  have hiH := stage3_integrableOn_vecNormSq hH
  have hiGH := stage3_integrableOn_vecDot hG hH
  have hA0 : 0 ≤ A := integral_nonneg fun x => vecNormSq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun x => vecNormSq_nonneg _
  have hq : ∀ t : ℝ, 0 ≤ A * t * t + (-2 * I) * t + B := by
    intro t
    have hpt : ∀ x, vecNormSq (t • G x - H x) =
        t ^ 2 * vecNormSq (G x) - 2 * t * vecDot (G x) (H x) + vecNormSq (H x) := by
      intro x
      change vecDot (t • G x - H x) (t • G x - H x) = _
      rw [stage3_vecDot_sub_left, stage3_vecDot_sub_right, stage3_vecDot_sub_right,
        stage3_vecDot_smul_left, stage3_vecDot_smul_right, stage3_vecDot_smul_right,
        stage3_vecDot_smul_left]
      change _ = t ^ 2 * vecDot (G x) (G x) - _ + vecDot (H x) (H x)
      have : vecDot (H x) (G x) = vecDot (G x) (H x) := by
        unfold vecDot; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this]; ring
    have h0 : 0 ≤ ∫ x in S, vecNormSq (t • G x - H x) :=
      integral_nonneg fun x => vecNormSq_nonneg _
    have h1 : ∫ x in S, vecNormSq (t • G x - H x) = t ^ 2 * A - 2 * t * I + B := by
      simp only [hpt]
      have i1 : IntegrableOn (fun x => t ^ 2 * vecNormSq (G x)) S := hiG.const_mul _
      have i2 : IntegrableOn (fun x => 2 * t * vecDot (G x) (H x)) S := hiGH.const_mul _
      have e1 := integral_add (μ := volume.restrict S) (i1.sub i2) hiH
      have e2 := integral_sub (μ := volume.restrict S) i1 i2
      simp only [Pi.sub_apply] at e1 e2
      rw [e1, e2, integral_const_mul, integral_const_mul]
    nlinarith only [h0, h1]
  have hd := discrim_le_zero (a := A) (b := -2 * I) (c := B) fun t => by
    have := hq t
    linarith only [this]
  unfold discrim at hd
  rw [← Real.sqrt_mul hA0]
  refine Real.abs_le_sqrt ?_
  nlinarith only [hd]

end IsotropicDrift.UpdateStage3
