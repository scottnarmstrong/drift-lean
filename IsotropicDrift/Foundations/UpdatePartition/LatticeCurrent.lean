/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Foundations.GeomTopo.LatticeShells
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Local summation against the update partition

Only a number of lattice centers proportional to the volume can contribute
on the scale ball in Section 11. Their number cancels the
(S^{-d}) weight bound.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- The Euclidean triangle inequality for finite-support sums. -/
theorem vecEuclideanNorm_finsum_le {ι : Type*} (v : ι → Vec d) :
    vecEuclideanNorm (∑ᶠ i, v i) ≤ ∑ᶠ i, vecEuclideanNorm (v i) := by
  classical
  by_cases h : (Function.support v).Finite
  · have hh : Function.support (fun i => vecEuclideanNorm (v i)) ⊆ ↑h.toFinset := by
      intro i hi
      apply h.mem_toFinset.mpr
      exact fun hz => hi (vecEuclideanNorm_eq_zero_iff.mpr hz)
    rw [finsum_eq_sum_of_support_subset v (s := h.toFinset)
      (fun i hi => h.mem_toFinset.mpr hi), finsum_eq_sum_of_support_subset _ hh]
    generalize h.toFinset = s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, vecEuclideanNorm_eq_zero_iff.mpr rfl, le_refl]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (vecEuclideanNorm_add_le _ _).trans (add_le_add_right ih _)
  · rw [finsum_of_infinite_support h, vecEuclideanNorm_eq_zero_iff.mpr rfl]
    exact finsum_nonneg fun _ => vecEuclideanNorm_nonneg _

/-- Centers whose update partition balls meet a scale ball lie in this lattice box. -/
theorem lattice_mem_box_of_overlap {s : ℝ} {y x : Vec d} (hs : 1 ≤ s)
    (hy : y ∈ eBall x s) {z : Fin d → ℤ}
    (hz : y ∈ eBall (latticePoint z) (1.02 * s)) :
    z ∈ latticeBall (fun i => ⌊x i⌋) ⌈4 * s⌉₊ := by
  rw [latticeBall, Fintype.mem_piFinset]
  intro i
  have h1 : |y i - x i| ≤ s := (abs_apply_le_vecEuclideanNorm (y - x) i).trans hy.le
  have h2 : |y i - (z i : ℝ)| ≤ 1.02 * s :=
    (abs_apply_le_vecEuclideanNorm (y - latticePoint z) i).trans hz.le
  have hc : 4 * s ≤ (⌈4 * s⌉₊ : ℝ) := Nat.le_ceil _
  have hlow : (⌊x i⌋ : ℝ) - (⌈4 * s⌉₊ : ℝ) ≤ z i := by
    linarith only [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1,
      (abs_le.mp h2).2, hc, hs, Int.floor_le (x i)]
  have hhigh : (z i : ℝ) ≤ (⌊x i⌋ : ℝ) + (⌈4 * s⌉₊ : ℝ) := by
    linarith only [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1,
      (abs_le.mp h2).2, hc, hs, Int.lt_floor_add_one (x i)]
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩

/-- The lattice box used to restrict an update sum has at most this many centers. -/
theorem card_lattice_box_le (x : Vec d) {s : ℝ} (hs : 1 ≤ s) :
    ((latticeBall (fun i => ⌊x i⌋) ⌈4 * s⌉₊).card : ℝ) ≤ 11 ^ d * s ^ d := by
  rw [card_latticeBall, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 * s by positivity)
  linarith only [hc, hs]

/-- Local (L^p) summation for weights supported in the partition balls of
Section 11 and bounded by the individual weight estimate of the paper. -/
theorem eLpNorm_weighted_update_sum_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {s : ℝ} (hs : 1 ≤ s) (x : Vec d) {A : ℝ} (hA : 0 ≤ A) (Q : ℝ≥0∞)
    (a : (Fin d → ℤ) → Vec d → ℝ) (q : (Fin d → ℤ) → Vec d → Vec d)
    (f : Vec d → ℝ)
    (hweight : ∀ᵐ y ∂volume, ∀ z,
      |a z y| ≤ A / s ^ d ∧ (y ∉ eBall (latticePoint z) (1.02 * s) → a z y = 0))
    (hq : ∀ z, vecLpNorm p (eBall (latticePoint z) (2 * s)) (q z) ≤ Q)
    (hf : AEStronglyMeasurable f (volume.restrict (eBall x s)))
    (hdom : ∀ᵐ y ∂volume.restrict (eBall x s),
      |f y| ≤ ∑ᶠ z, |a z y| * vecEuclideanNorm (q z y)) :
    eLpNorm f p (volume.restrict (eBall x s)) ≤ ENNReal.ofReal (11 ^ d * A) * Q := by
  let B := eBall x s
  let μ := volume.restrict B
  let T := latticeBall (fun i => ⌊x i⌋) ⌈4 * s⌉₊
  let V (z : Fin d → ℤ) := eBall (latticePoint z) (2 * s)
  let U := A / s ^ d
  let F (z : Fin d → ℤ) : Vec d → ℝ :=
    U • (V z).indicator (fun y => vecEuclideanNorm (q z y))
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hU : 0 ≤ U := div_nonneg hA (pow_nonneg hspos.le d)
  have hOpen (c : Vec d) (r : ℝ) : IsOpen (eBall c r) :=
    isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const
  have hdom' : ∀ᵐ y ∂μ, ‖f y‖ ≤ (∑ z ∈ T, F z) y := by
    filter_upwards [hdom, hweight.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (hOpen x s).measurableSet] with y hy hyW hyB
    rw [Real.norm_eq_abs, Finset.sum_apply]
    refine hy.trans ?_
    rw [finsum_eq_sum_of_support_subset
      (fun z => |a z y| * vecEuclideanNorm (q z y)) (s := T) ?_]
    · apply Finset.sum_le_sum
      intro z _
      by_cases hV : y ∈ V z
      · rw [show F z y = U * vecEuclideanNorm (q z y) by
          change U * (V z).indicator _ y = _
          rw [indicator_of_mem hV]]
        exact mul_le_mul_of_nonneg_right (hyW z).1 (vecEuclideanNorm_nonneg _)
      · have hz : y ∉ eBall (latticePoint z) (1.02 * s) := fun hmem =>
          hV ((show vecEuclideanNorm (y - latticePoint z) < 1.02 * s from hmem).trans
            (by linarith only [hspos]))
        change |a z y| * vecEuclideanNorm (q z y) ≤ U * (V z).indicator _ y
        rw [(hyW z).2 hz, abs_zero, zero_mul, indicator_of_notMem hV, mul_zero]
    · intro z hz
      by_contra hn
      have hV : y ∉ eBall (latticePoint z) (1.02 * s) :=
        fun hmem => hn (lattice_mem_box_of_overlap hs hyB hmem)
      exact hz (by simp only [(hyW z).2 hV, abs_zero, zero_mul])
  have hF (z : Fin d → ℤ) : eLpNorm (F z) p μ ≤ ENNReal.ofReal U * Q := by
    unfold F
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hU,
      eLpNorm_indicator_eq_eLpNorm_restrict (hOpen _ _).measurableSet]
    apply mul_le_mul_right
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono le_rfl Measure.restrict_le_self)).trans (hq z)
  change eLpNorm f p μ ≤ _
  calc
    _ ≤ eLpNorm (∑ z ∈ T, F z) p μ := eLpNorm_mono_ae_real hf hdom'
    _ ≤ ∑ z ∈ T, eLpNorm (F z) p μ := eLpNorm_sum_le hp
    _ ≤ ∑ _z ∈ T, ENNReal.ofReal U * Q := Finset.sum_le_sum fun z _ => hF z
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      apply mul_le_mul_left
      have hcard : (T.card : ℝ) * U ≤ 11 ^ d * A := by
        calc
          _ ≤ (11 ^ d * s ^ d) * U :=
            mul_le_mul_of_nonneg_right (card_lattice_box_le x hs) hU
          _ = _ := by
            dsimp only [U]
            field_simp
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hcard

end IsotropicDrift.Construction

end
