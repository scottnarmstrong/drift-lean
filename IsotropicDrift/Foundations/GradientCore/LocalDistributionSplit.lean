/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GradientCore.LocalWitness
public import PDEFoundation.Sobolev.H1.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.L2Space

/-! # Separating the two contributions to a local superlevel -/

public section

open PDE MeasureTheory Set
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda

variable {d : ℕ}

private theorem density_integrable {U : Set (Vec d)} {f : Vec d → Vec d}
    (hf : MemVectorL2On U f) : IntegrableOn (fun y => vecNormSq (f y)) U := by
  simpa only [vecEuclideanNorm_sq, volumeOn, IntegrableOn] using hf.memLp_vecEuclideanNorm.integrable_sq

/-- The forcing contribution to e.grad.local, as in Section 8.
The residual measure counts the homogeneous witnesses of radii below r. -/
theorem volume_local_distribution_split (u h w : Vec d → Vec d) (l : Vec d → ℝ≥0)
    (z : Vec d) {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    (hh : MemVectorL2On (eBall z (16 * r)) h)
    (hw : MemVectorL2On (eBall z (16 * r)) w)
    (hsplit : ∀ y ∈ eBall z (16 * r), u y = h y + w y)
    (hlong : ∀ x ∈ eBall z r, ∀ t : ℝ, (l x : ℝ) < t → r ≤ t →
      ballEnergy u x t ≤ 4 * ENNReal.ofReal T) :
    volume (eBall z r ∩ {x | 4 * ENNReal.ofReal T < truncatedBallMaximal u l x}) ≤
      ENNReal.ofReal ((3 : ℝ) ^ d / T) *
        (volume (eBall z (16 * r)) * ballEnergy w z (16 * r)) +
      volume {x ∈ eBall z r | ∃ t : ℝ, (l x : ℝ) < t ∧ t < r ∧
        ENNReal.ofReal T < ballEnergy h x t} := by
  let V := eBall z (16 * r)
  let W := {x | ∃ t : ℝ, 0 < t ∧ eBall x t ⊆ V ∧ ENNReal.ofReal T < ballEnergy w x t}
  let H := {x ∈ eBall z r | ∃ t : ℝ, (l x : ℝ) < t ∧ t < r ∧
    ENNReal.ofReal T < ballEnergy h x t}
  have h4 : (4 * ENNReal.ofReal T) / 4 = ENNReal.ofReal T := by
    rw [div_eq_mul_inv, mul_comm (4 : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num), mul_one]
  have hsub : eBall z r ∩ {x | 4 * ENNReal.ofReal T < truncatedBallMaximal u l x} ⊆ W ∪ H := by
    rintro x ⟨hx, hhigh⟩
    have hx' : vecEuclideanNorm (x - z) < r := hx
    have hs (t : ℝ) (ht : t < r) : eBall x t ⊆ V :=
      eBall_subset_of_norm_add_le (by linarith only [hx', ht, hr])
    obtain ⟨t, hlt, htr, hh' | hw'⟩ := split_local_witness hhigh (hlong x hx)
      (fun t ht => ((density_integrable hh).mono_set (hs t ht)).aemeasurable)
      (fun t ht => ((density_integrable hw).mono_set (hs t ht)).aemeasurable)
      (fun t ht y hy => hsplit y (hs t ht hy))
    · exact Or.inr ⟨hx, t, hlt, htr, h4 ▸ hh'⟩
    · exact Or.inl ⟨t, (l x).coe_nonneg.trans_lt hlt, hs t htr, h4 ▸ hw'⟩
  calc
    _ ≤ volume (W ∪ H) := measure_mono hsub
    _ ≤ volume W + volume H := measure_union_le _ _
    _ ≤ _ := add_le_add (volume_local_witness_le (by positivity) hT (density_integrable hw)) le_rfl

end IsotropicDrift.Foundations.GradientCore

end
