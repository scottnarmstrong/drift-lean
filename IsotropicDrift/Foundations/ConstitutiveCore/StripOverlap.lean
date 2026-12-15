/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ConstitutiveCore.StripPhases
import IsotropicDrift.Foundations.ConstitutiveCore.GridGeometry
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Summed strip measure on the selected integer grid

The widened strips have bounded multiplicity, so the measure bound on
the coordinate strips controls the sum over retained cubes
(Section 11).
-/

public section

open MeasureTheory Set PDE
open scoped Finset
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

private theorem gridFace_strips_card_le (y : Fin d → ℤ) {l s : ℝ} (hl : 0 < l)
    (k : ℕ) (hs : s ≤ k * l) (x : Vec d) (Z : Finset (Fin d → ℤ))
    [DecidablePred (fun z : Fin d → ℤ =>
      x ∈ faceStrip (cube (latticePoint y + l • latticePoint z) l) s)] :
    #{z ∈ Z | x ∈ faceStrip (cube (latticePoint y + l • latticePoint z) l) s} ≤
      (2 * k + 5) ^ d := by
  let a (i : Fin d) : ℤ := ⌊(x i - y i) / l⌋
  let lo (i : Fin d) : ℤ := a i - ((k : ℤ) + 2)
  let hi (i : Fin d) : ℤ := a i + ((k : ℤ) + 2)
  have hZ : Z.filter (fun z => x ∈ faceStrip (cube (latticePoint y + l • latticePoint z) l) s) ⊆
      Finset.Icc lo hi := by
    intro z hz
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (Finset.mem_filter.mp hz).2
    have hb' := frontier_subset_closure hb
    rw [closure_cube_eq_pi _ hl] at hb'
    apply Finset.mem_Icc.mpr
    have hcoord (i : Fin d) : |x i - b i| < s := by
      apply (norm_le_pi_norm (x - b) i).trans_lt
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hxb
    have hbounds (i : Fin d) : lo i ≤ z i ∧ z i ≤ hi i := by
      obtain ⟨hlo, hhi⟩ := mem_univ_pi.mp hb' i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, latticePoint] at hlo hhi
      obtain ⟨hxlo, hxhi⟩ := abs_lt.mp (hcoord i)
      have h₁ : (x i - y i) / l - (k : ℝ) - 1 / 2 ≤ (z i : ℝ) := by
        have he := (div_le_iff₀ hl).mpr (show
          x i - y i ≤ ((z i : ℝ) + k + 1 / 2) * l by
          linarith only [hhi, hxhi, hs])
        linarith only [he]
      have h₂ : (z i : ℝ) ≤ (x i - y i) / l + k + 1 / 2 := by
        have he := (le_div_iff₀ hl).mpr (show
          ((z i : ℝ) - k - 1 / 2) * l ≤ x i - y i by
          linarith only [hlo, hxlo, hs])
        linarith only [he]
      have ha := Int.floor_le ((x i - (y i : ℝ)) / l)
      have hb := Int.lt_floor_add_one ((x i - (y i : ℝ)) / l)
      have hl' : (lo i : ℝ) ≤ (z i : ℝ) := by
        push_cast [lo, a]
        linarith only [h₁, ha]
      have hh' : (z i : ℝ) ≤ (hi i : ℝ) := by
        push_cast [hi, a]
        linarith only [h₂, hb]
      exact ⟨by exact_mod_cast hl', by exact_mod_cast hh'⟩
    exact ⟨fun i => (hbounds i).1, fun i => (hbounds i).2⟩
  refine (Finset.card_le_card hZ).trans ?_
  rw [Pi.card_Icc]
  have hcard (i : Fin d) : (Finset.Icc (lo i) (hi i)).card = 2 * k + 5 := by
    rw [Int.card_Icc]
    dsimp only [lo, hi]
    omega
  simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin, le_refl]

/-- At a fixed phase, the sum of the strip measures costs at most the
bounded multiplicity times the measure of the coordinate strip (Section 11). -/
theorem sum_grid_faceStrip_measure_le (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (y : Fin d → ℤ) {l s : ℝ} (hl : 0 < l)
    (k : ℕ) (hs : s ≤ k * l) (Z : Finset (Fin d → ℤ)) :
    ∑ z ∈ Z, μ.real (faceStrip (cube (latticePoint y + l • latticePoint z) l) s) ≤
      ((2 * k + 5 : ℕ) : ℝ) ^ d * μ.real (gridFaceStrip y l s) := by
  classical
  let A (z : Fin d → ℤ) := faceStrip (cube (latticePoint y + l • latticePoint z) l) s
  let C := ((2 * k + 5 : ℕ) : ℝ) ^ d
  let B := gridFaceStrip y l s
  let f (z : Fin d → ℤ) := (A z).indicator (fun _ => (1 : ℝ))
  have hA (z : Fin d → ℤ) : MeasurableSet (A z) :=
    (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet
  have hB : MeasurableSet B := (isOpen_gridFaceStrip _ _ _).measurableSet
  have hfi (z : Fin d → ℤ) : Integrable (f z) μ :=
    (integrable_const _).indicator (hA z)
  have hEq (z : Fin d → ℤ) : ∫ x, f z x ∂μ = μ.real (A z) := by
    change ∫ x, (A z).indicator (fun _ => (1 : ℝ)) x ∂μ = _
    rw [integral_indicator (hA z), setIntegral_const, smul_eq_mul, mul_one]
  change (∑ z ∈ Z, μ.real (A z)) ≤ C * μ.real B
  simp only [← hEq, ← integral_finsetSum _ (fun z _ => hfi z)]
  change (∫ x, ∑ z ∈ Z, f z x ∂μ) ≤ C * μ.real B
  rw [mul_comm C, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hB]
  refine integral_mono (integrable_finsetSum _ fun z _ => hfi z)
    ((integrable_const _).indicator hB) ?_
  intro x
  dsimp only []
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    have hpoint : (∑ z ∈ Z, f z x) = ((Z.filter (fun z => x ∈ A z)).card : ℝ) := by
      simp only [f, indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hpoint]
    dsimp only [A, C]
    exact_mod_cast gridFace_strips_card_le y hl k hs x Z
  · rw [indicator_of_notMem hx]
    refine le_of_eq (Finset.sum_eq_zero fun z _ => ?_)
    exact indicator_of_notMem (fun hz => hx (faceStrip_subset_gridFaceStrip y z hl hz)) _

/-- An integer phase with the summed strip bound of Section 11. The finite
index set of retained cubes can depend on the phase. -/
theorem exists_integer_phase_sum_faceStrip_le {l : ℕ} (hd : 0 < d) (hl : 0 < l)
    (μ : Measure (Vec d)) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 ≤ s)
    (k : ℕ) (hk : s ≤ k * (l : ℝ)) (Z : (Fin d → ℤ) → Finset (Fin d → ℤ)) :
    ∃ y : Fin d → ℤ,
        (∑ z ∈ Z y, μ.real (faceStrip (cube (latticePoint y + (l : ℝ) • latticePoint z) l) s)) ≤
          ((2 * k + 5 : ℕ) : ℝ) ^ d * (((d : ℝ) * (2 * s + 2) / (l : ℝ)) * μ.real univ) := by
  obtain ⟨y, hy⟩ := exists_integer_phase_gridFaceStrip_le hd hl μ hs
  let y₀ (i : Fin d) : ℤ := (y i).val
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  exact ⟨y₀, (sum_grid_faceStrip_measure_le μ y₀ hl' k hk (Z y₀)).trans
    (mul_le_mul_of_nonneg_left hy (by positivity))⟩

end IsotropicDrift.Foundations.ConstitutiveCore
