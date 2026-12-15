/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import IsotropicDrift.Construction.UpdatePatch
import IsotropicDrift.Foundations.PatchCore.Cutoff
import IsotropicDrift.Foundations.PatchCore.Masks
import IsotropicDrift.Foundations.PatchCore.WeightIdentities

/-!
# Elementary bounds for the maximum bound of `w`

A set average of a function bounded by `M` is bounded by `M`, and a convex-type combination
with total weight at most `1` of values bounded by `M` is bounded by `M`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.PatchB

/-- The average of an a.e. bounded function over a set is bounded by the same constant. -/
theorem norm_setAverage_le_of_ae_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {A : Set X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ᵐ x ∂μ.restrict A, ‖f x‖ ≤ M) : ‖⨍ x in A, f x ∂μ‖ ≤ M := by
  rw [setAverage_eq, norm_smul]
  by_cases hA : μ A < ⊤
  · have h1 := norm_setIntegral_le_of_norm_le_const_ae hA h
    have h2 : 0 ≤ μ.real A := measureReal_nonneg
    rcases h2.eq_or_lt with h0 | hpos
    · rw [← h0]; simp [hM]
    · rw [norm_inv, Real.norm_of_nonneg h2]
      calc (μ.real A)⁻¹ * ‖∫ x in A, f x ∂μ‖ ≤ (μ.real A)⁻¹ * (M * μ.real A) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h2)
        _ = M := by field_simp
  · have : μ.real A = 0 := by
      rw [Measure.real, (not_lt_top_iff.mp hA)]; rfl
    simp [this, hM]

/-- A combination with nonnegative weights of total mass at most `1` of values bounded by `M`
is bounded by `M`. -/
theorem abs_weighted_sum_le {ι : Type*} (s : Finset ι) (a f M : ℝ) (b e : ι → ℝ)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : ∀ i ∈ s, 0 ≤ b i) (hsum : a + ∑ i ∈ s, b i ≤ 1)
    (hf : |f| ≤ M) (he : ∀ i ∈ s, |e i| ≤ M) :
    |a * f + ∑ i ∈ s, b i * e i| ≤ M := by
  have h1 : |a * f + ∑ i ∈ s, b i * e i| ≤ a * M + ∑ i ∈ s, b i * M := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hf ha
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_of_nonneg (hb i hi)]; exact mul_le_mul_of_nonneg_left (he i hi) (hb i hi)
  rw [← Finset.sum_mul, ← add_mul] at h1
  exact h1.trans (by nlinarith)

open Construction PDE IsotropicDrift.Foundations.PatchCore in
/-- Pointwise bound of the scalar `w = Π_D χ d_F + Σ_i χ(x_i) ω_i \bar d_i` by `M`
(Section 11), given the bounds of `d_F` and the averages `\bar d_i` and the support of the cutoffs. -/
theorem patch_w_ae_bound {d : ℕ} {p : ConstructionParams d} {H : Set (Label d)} {D : Hole d}
    {I : Set (Hole d)} (hI : I.Finite)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → holeGen p H i = holeGen p H j →
        Disjoint (tsupport (holeCutoff p H i)) (tsupport (holeCutoff p H j)))
    (hconst : ∀ i ∈ I, EqOn (holeCutoff p H D)
      (fun _ => holeCutoff p H D i.rootCenter) (tsupport (holeCutoff p H i)))
    {W : Set (Vec d)} {dF : Vec d → ℝ} {dbar : Hole d → ℝ} {w : Vec d → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hdF : ∀ᵐ x ∂volume, x ∈ W → ‖dF x‖ ≤ M)
    (hdbar : ∀ i ∈ I, ‖dbar i‖ ≤ M)
    (hχ0 : ∀ x, x ∉ W → holeCutoff p H D x = 0)
    (hζ0 : ∀ i ∈ I, ∀ x, x ∉ W → holeCutoff p H i x = 0)
    (hw : w =ᵐ[volume] fun x =>
      (∏ᶠ i ∈ I, (1 - holeCutoff p H i x)) * holeCutoff p H D x * dF x +
      ∑ᶠ i ∈ I, holeCutoff p H D i.rootCenter *
        (holeCutoff p H i x *
          ∏ᶠ (j ∈ I) (_ : holeGen p H i < holeGen p H j), (1 - holeCutoff p H j x)) * dbar i) :
    ∀ᵐ x ∂volume, ‖w x‖ ≤ M := by
  classical
  filter_upwards [hw, hdF] with x hx hdx
  by_cases hxW : x ∈ W
  · have hxB' := hdx hxW
    have hid := patch_generation_weight_identities (p := p) (H := H) hI hdis x
    have hmask := patch_masked_cutoff_eq_sub_sum (p := p) hI D hdis hconst x
    have hχ := holeCutoff_nonneg_le_one (p := p) (H := H) (D := D) x
    simp only [finsum_mem_eq_finite_toFinset_sum _ hI] at hx hmask
    rw [hx, Real.norm_eq_abs]
    refine abs_weighted_sum_le hI.toFinset _ (dF x) M _ dbar hM (mul_nonneg hid.1.1 hχ.1) ?_ ?_
      (by rwa [Real.norm_eq_abs] at hxB') ?_
    · intro i hi
      exact mul_nonneg (holeCutoff_nonneg_le_one (p := p) (H := H) (D := D) _).1
        (hid.1.2 i (hI.mem_toFinset.mp hi))
    · have h2 := hmask
      linarith [hχ.2]
    · intro i hi
      rw [← Real.norm_eq_abs]; exact hdbar i (hI.mem_toFinset.mp hi)
  · have hχ0' := hχ0 x hxW
    rw [hx, hχ0', mul_zero, zero_mul, zero_add, finsum_mem_eq_finite_toFinset_sum _ hI]
    have : ∑ i ∈ hI.toFinset, holeCutoff p H D i.rootCenter *
        (holeCutoff p H i x *
          ∏ᶠ (j ∈ I) (_ : holeGen p H i < holeGen p H j), (1 - holeCutoff p H j x)) * dbar i
        = 0 := Finset.sum_eq_zero fun i hi => by
      rw [hζ0 i (hI.mem_toFinset.mp hi) x hxW, zero_mul, mul_zero, zero_mul]
    rw [this, norm_zero]; exact hM

end IsotropicDrift.Foundations.PatchB

end
