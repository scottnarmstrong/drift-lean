/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.StripOverlap
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The strip budget for the retained grid

The phase average pays (C(d)(1+u_*)/l), and the strip is empty when
(u_*=0) (Section 11).
-/

public section

open MeasureTheory Set PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

/-- The wider strip in Section 11 has a bounded overlap constant depending only
on the dimension and the already chosen separation constant. -/
@[expose] noncomputable def stripBudgetConstant (d : ℕ) (Rsep : ℝ) : ℝ :=
  ((2 * ⌈Rsep + 25⌉₊ + 5 : ℕ) : ℝ) ^ d * (2 * d * (Rsep + 26))

/-- The selected grid pays the strip term at the scale ((1+u_*)/l).
In the empty-label case it pays zero. -/
theorem exists_strip_budget {l : ℕ} (hd : 0 < d) (hl : 0 < l)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] {U : Set (Vec d)}
    {u Rsep : ℝ} (hu : 0 ≤ u) (hul : u ≤ l) (hsep : 0 ≤ Rsep)
    (Z : (Fin d → ℤ) → Finset (Fin d → ℤ)) :
    ∃ y : Fin d → ℤ,
      (∑ z ∈ Z y, μ.real (U ∩ faceStrip
        (cube (latticePoint y + (l : ℝ) • latticePoint z) l) ((Rsep + 4) * u + 21 * u))) ≤
        stripBudgetConstant d Rsep * (if u = 0 then 0 else (1 + u) / (l : ℝ)) * μ.real univ := by
  classical
  by_cases hu₀ : u = 0
  · refine ⟨0, ?_⟩
    have strip0 (Q : Set (Vec d)) : faceStrip Q 0 = ∅ := by
      exact eq_empty_iff_forall_notMem.2 fun x hx => by
        obtain ⟨b, _, hb⟩ := mem_iUnion₂.mp hx
        exact (dist_nonneg : 0 ≤ dist x b).not_gt (Metric.mem_ball.mp hb)
    simp only [hu₀, mul_zero, add_zero, strip0, inter_empty, measureReal_empty, Finset.sum_const_zero, ite_true, zero_mul, le_refl]
  let k := ⌈Rsep + 25⌉₊
  let s := (Rsep + 4) * u + 21 * u
  let B := ((2 * k + 5 : ℕ) : ℝ) ^ d
  have hs : s = (Rsep + 25) * u := by dsimp only [s]; ring
  have hp : 0 ≤ Rsep + 25 := by linarith only [hsep]
  have hs₀ : 0 ≤ s := hs.symm ▸ mul_nonneg hp hu
  have hsK : s ≤ k * (l : ℝ) := by
    rw [hs]
    exact mul_le_mul (Nat.le_ceil _) hul hu (by positivity)
  obtain ⟨y, hy⟩ := exists_integer_phase_sum_faceStrip_le hd hl μ hs₀ k hsK Z
  refine ⟨y, ?_⟩
  let Q (z : Fin d → ℤ) := cube (latticePoint y + (l : ℝ) • latticePoint z) l
  have hmon : (∑ z ∈ Z y, μ.real (U ∩ faceStrip (Q z) s)) ≤
      ∑ z ∈ Z y, μ.real (faceStrip (Q z) s) :=
    Finset.sum_le_sum fun z _ => measureReal_mono inter_subset_right
  have hlen : 2 * s + 2 ≤ 2 * (Rsep + 26) * (1 + u) := by
    rw [hs]
    nlinarith only [hsep, hu]
  have hlen' : (d : ℝ) * (2 * s + 2) / l ≤ (2 * d * (Rsep + 26)) * ((1 + u) / l) := by
    rw [show (2 * (d : ℝ) * (Rsep + 26)) * ((1 + u) / (l : ℝ)) =
      (d * (2 * (Rsep + 26) * (1 + u))) / (l : ℝ) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by positivity)) (by positivity)
  change (∑ z ∈ Z y, μ.real (U ∩ faceStrip (Q z) s)) ≤ _
  rw [ite_eq_right (fun h => (hu₀ h).elim)]
  calc
    _ ≤ B * (((d : ℝ) * (2 * s + 2) / (l : ℝ)) * μ.real univ) := hmon.trans hy
    _ ≤ B * ((2 * d * (Rsep + 26)) * ((1 + u) / (l : ℝ)) * μ.real univ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen' measureReal_nonneg) (by positivity)
    _ = _ := by dsimp only [stripBudgetConstant, B, k]; ring

end IsotropicDrift.Foundations.ConstitutiveCore
