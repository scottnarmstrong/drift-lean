/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.GenerationTesting
public import PDEFoundation.Analysis.ENNRealPowerCancellation

/-!
# From weighted testing to the strong moment estimate

The dual test in Section 4 of an earlier version, `e.annular.7`, is obtained by truncation, so
the norm bound does not need integrability of the sum as an input.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

/-- Truncated norming tests recover the strong moment of a measurable nonnegative function
with finite values and support in a set of finite measure. -/
theorem momentNorm_le_of_test {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S : Set X} (hS : MeasurableSet S) (hSfin : μ S < ∞) {g : X → ℝ≥0∞}
    (hg : Measurable g) (hgfin : ∀ x, g x ≠ ∞) (hs : ∀ x ∉ S, g x = 0)
    {t t' : ℝ} (ht : t.HolderConjugate t') {K : ℝ≥0∞}
    (hpair : ∀ f : X → ℝ≥0∞, Measurable f → (∀ x, f x ≠ ∞) →
      MemLp f (ENNReal.ofReal t') μ → (∫⁻ x, g x * f x ∂μ) ≤ K * momentNorm μ t' f) :
    momentNorm μ t g ≤ K := by
  let G := fun (n : ℕ) x => min (g x) (n : ℝ≥0∞)
  let M := fun n => ∫⁻ x, G n x ^ t ∂μ
  have hG (n : ℕ) : Measurable (G n) := hg.min measurable_const
  have hSub : 0 < t - 1 := sub_pos.mpr ht.lt
  have he : (t - 1) * t' = t := by
    have h := ht.inv_add_inv_eq_one
    field_simp [ht.pos.ne', ht.symm.pos.ne'] at h
    nlinarith only [h]
  have hR : 1 / t' = (t - 1) / t := by
    apply (eq_div_iff ht.pos.ne').mpr
    field_simp [ht.symm.pos.ne']
    rw [mul_comm]
    exact he.symm
  have hMfin (n : ℕ) : M n ≠ ∞ := by
    have hp (x : X) : G n x ^ t ≤ S.indicator (fun _ => (n : ℝ≥0∞) ^ t) x := by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) ht.nonneg
      · rw [indicator_of_notMem hx]
        change min (g x) (n : ℝ≥0∞) ^ t ≤ 0
        rw [hs x hx, zero_min, ENNReal.zero_rpow_of_pos ht.pos]
    refine (lt_of_le_of_lt (lintegral_mono hp) ?_).ne
    rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ht.nonneg (ENNReal.natCast_ne_top n)) hSfin
  have hMn (n : ℕ) : M n ≤ K ^ t := by
    let f := fun x => G n x ^ (t - 1)
    have hf : Measurable f := (hG n).pow_const _
    have hff (x : X) : f x ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hSub.le
      ((min_le_right (g x) (n : ℝ≥0∞)).trans_lt (ENNReal.natCast_lt_top n)).ne
    have hfp (x : X) : f x ^ t' = G n x ^ t := by
      dsimp only [f]
      rw [← ENNReal.rpow_mul, he]
    have hmem : MemLp f (ENNReal.ofReal t') μ := by
      rw [memLp_iff,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr ht.symm.pos).ne'
          ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal ht.symm.nonneg]
      simp only [enorm_eq_self, hfp]
      exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr ht.symm.nonneg) (hMfin n)
    have hminor (x : X) : G n x ^ t ≤ g x * f x := by
      calc
        _ = G n x ^ (1 : ℝ) * G n x ^ (t - 1) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hSub.le, show 1 + (t - 1) = t by ring]
        _ ≤ _ := by
          rw [ENNReal.rpow_one]
          exact mul_le_mul_left (min_le_left _ _) _
    have hMain := (lintegral_mono hminor).trans (hpair f hf hff hmem)
    simp only [momentNorm, hfp, hR] at hMain
    have hroot := PDE.ENNReal.rpow_one_div_le_of_le_mul_rpow ht.lt (hMfin n) hMain
    have hpow := ENNReal.rpow_le_rpow hroot ht.nonneg
    rwa [← ENNReal.rpow_mul, show (1 / t) * t = 1 by field_simp [ht.pos.ne'], ENNReal.rpow_one] at hpow
  have hGsup (x : X) : (⨆ n, G n x ^ t) = g x ^ t := by
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hgfin x)
    apply le_antisymm
    · exact iSup_le fun n => ENNReal.rpow_le_rpow (min_le_left _ _) ht.nonneg
    · exact (show g x ^ t ≤ G n x ^ t by
        change _ ≤ min (g x) (n : ℝ≥0∞) ^ t
        rw [min_eq_left hn.le]).trans (le_iSup (fun k => G k x ^ t) n)
  have hMON : Monotone (fun n x => G n x ^ t) := fun n m h x =>
    ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.mpr h)) ht.nonneg
  have hMom : (∫⁻ x, g x ^ t ∂μ) ≤ K ^ t := by
    simp_rw [← hGsup]
    rw [lintegral_iSup (fun n => (hG n).pow_const _) hMON]
    exact iSup_le hMn
  have h := ENNReal.rpow_le_rpow hMom (one_div_nonneg.mpr ht.nonneg)
  rw [← ENNReal.rpow_mul, show t * (1 / t) = 1 by field_simp [ht.pos.ne'], ENNReal.rpow_one] at h
  exact h

/-- Strong moment form of `e.annular.7` for a finite multigeneration sum. -/
theorem momentNorm_sum_weightedCorrections_le_of_generationPacking
    {ι : Type*} [Fintype ι] {N : ℕ}
    (z : ι → Vec d) (R : ι → ℝ) (hR : ∀ i, 0 < R i) (date : ι → Fin N)
    (hdisj : ∀ i j, i ≠ j → date i = date j →
      Disjoint (euclideanBall (z i) (R i)) (euclideanBall (z j) (R j)))
    {v₀ : Fin N → ℝ≥0∞} (hv₀ : ∑ k, v₀ k ≤ 1 / 2)
    (hinter : ∀ i k, k < date i →
      volume (euclideanBall (z i) (R i) ∩
        ⋃ j : {j : ι // date j = k}, euclideanBall (z j.1) (R j.1)) ≤
          v₀ k * volume (euclideanBall (z i) (R i)))
    {a p q r t t' : ℝ} (hap : a.HolderConjugate p)
    (hqr : (q / a).HolderConjugate (r / a)) (ht : t.HolderConjugate t')
    (hpt : p < t')
    (u v : ι → Vec d → ℝ≥0∞) (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i))
    (huf : ∀ i x, u i x ≠ ∞) (hvf : ∀ i x, v i x ≠ ∞)
    (hs : ∀ i x, x ∉ euclideanBall (z i) (R i) → u i x = 0) {M : ℝ≥0∞}
    (hM : ∀ i, momentNorm (normalizedVolumeOn (euclideanBall (z i) (R i))) r (v i) ≤ M) :
    let B := fun i => euclideanBall (z i) (R i)
    let b := t' / p
    let C := 2 * ENNReal.ofReal ((2 : ℝ) ^ b * (3 : ℝ) ^ d * b / (b - 1))
    momentNorm volume t (fun x => ∑ i, u i x * v i x) ≤
      M * (∑ i, volume (B i) * momentNorm (normalizedVolumeOn (B i)) q (u i) ^ t) ^ (1 / t) *
        C ^ (1 / t') := by
  dsimp only
  let B := fun i => euclideanBall (z i) (R i)
  let S := ⋃ i, B i
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun i =>
    (isOpen_euclideanBall _ _).measurableSet
  have hSf : volume S < ∞ := by
    refine (measure_iUnion_le B).trans_lt ?_
    rw [tsum_fintype]
    exact (ENNReal.sum_ne_top.mpr fun i _ => volume_euclideanBall_ne_top _ (hR i).le).lt_top
  apply momentNorm_le_of_test volume hSm hSf
    (Finset.measurable_sum Finset.univ fun i _ => (hu i).mul (hv i))
    (fun x => ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top (huf i x) (hvf i x))
    (fun x hx => Finset.sum_eq_zero fun i _ =>
      by rw [Pi.mul_apply, hs i x (fun h => hx (mem_iUnion.mpr ⟨i, h⟩)), zero_mul]) ht
  intro f hf hfFinite hfMem
  simpa only [Pi.mul_apply, mul_assoc] using
    lintegral_sum_weightedCorrections_mul_le_of_generationPacking z R hR date hdisj hv₀
      hinter hap hqr ht hpt u v f hu hv hf hfFinite hfMem hs hM

end IsotropicDrift.Foundations.Poincare
