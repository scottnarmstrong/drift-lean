/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Foundations.GoodLambda.SparseSampling
import IsotropicDrift.Foundations.GoodLambda.MaximalLevel
import PDEFoundation.Measure.NonnegativeDualPower
import PDEFoundation.Analysis.ENNRealPowerCancellation
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Norm estimate for sparse sums of products supported on balls -/

public section

namespace IsotropicDrift.GoodLambda

open MeasureTheory Set PDE
open scoped ENNReal

variable {d : ℕ}

private theorem holderTriple_ofReal {p q r : ℝ} (h : p.HolderTriple q r) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos h.pos, ← ENNReal.ofReal_inv_of_pos h.symm.pos,
    ← ENNReal.ofReal_inv_of_pos h.pos', ← ENNReal.ofReal_add h.inv_nonneg h.symm.inv_nonneg,
    h.inv_add_inv_eq_inv]

private theorem local_product_test (B : Set (Vec d)) (hB : MeasurableSet B) (hV₀ : volume B ≠ 0) (hVt : volume B ≠ ⊤)
    (m h g : Vec d → ℝ) (hprod : ∀ x ∈ B, 0 ≤ m x * h x * g x)
    {b q p a : ℝ} (hbq : b.HolderTriple q p) (hpa : p.HolderConjugate a)
    (hm : AEStronglyMeasurable m (volume.restrict B))
    (hh : AEStronglyMeasurable h (volume.restrict B))
    (hg : AEStronglyMeasurable g (volume.restrict B)) (K : ℝ≥0∞)
    (hK : avgLpNorm (ENNReal.ofReal b) B m ≤ K) :
    (∫⁻ x in B, ENNReal.ofReal (m x * h x * g x)) ≤
      K * (volume B * avgLpNorm (ENNReal.ofReal q) B h * avgLpNorm (ENNReal.ofReal a) B g) := by
  let μ := (volume B)⁻¹ • volume.restrict B
  have hpa' : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal a) := by
    simpa only [ENNReal.ofReal_one] using holderTriple_ofReal hpa
  have hbq' := holderTriple_ofReal hbq
  have hmh : m * h = (fun x => m x * h x) := funext fun _ => Pi.mul_apply _ _ _
  have hmhh : (fun x => m x * h x) * g = (fun x => m x * h x * g x) :=
    funext fun _ => Pi.mul_apply _ _ _
  have hn₁ : eLpNorm (fun x => m x * h x) (ENNReal.ofReal p) μ ≤
      eLpNorm m (ENNReal.ofReal b) μ * eLpNorm h (ENNReal.ofReal q) μ :=
    by simpa only [smul_eq_mul, hmh] using
      (eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := μ) (φ := m) (f := h)
        (p := ENNReal.ofReal b) (q := ENNReal.ofReal q) (ENNReal.ofReal_pos.mpr hpa.pos))
  have hn₂ : eLpNorm (fun x => m x * h x * g x) 1 μ ≤
      eLpNorm (fun x => m x * h x) (ENNReal.ofReal p) μ *
        eLpNorm g (ENNReal.ofReal a) μ :=
    by simpa only [smul_eq_mul, hmhh] using
      (eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := μ) (φ := fun x => m x * h x) (f := g)
        (p := ENNReal.ofReal p) (q := ENNReal.ofReal a) (by norm_num : (0 : ℝ≥0∞) < 1))
  have hmass : (∫⁻ x in B, ENNReal.ofReal (m x * h x * g x)) =
      volume B * eLpNorm (fun x => m x * h x * g x) 1 μ := by
    have hmeas : AEStronglyMeasurable (fun x => m x * h x * g x) μ := by
      rw [← hmhh, ← hmh]
      exact (hm.mul hh |>.mul hg).smul_measure _
    rw [eLpNorm_one_eq_lintegral_enorm hmeas]
    dsimp only [μ]
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hV₀ hVt, one_mul]
    apply setLIntegral_congr_fun_ae hB
    exact ae_of_all _ fun x hx => by rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hprod x hx)]
  rw [hmass]
  refine (mul_le_mul_right (hn₂.trans (mul_le_mul_left hn₁ _)) _).trans ?_
  have hh' : eLpNorm m (ENNReal.ofReal b) μ ≤ K := hK
  refine (mul_le_mul_right (mul_le_mul_left (mul_le_mul_left hh' _) _) _).trans_eq ?_
  change volume B * ((K * avgLpNorm (ENNReal.ofReal q) B h) * avgLpNorm (ENNReal.ofReal a) B g) = _
  ac_rfl

private theorem norm_le_from_nonnegative_tests {U : Vec d → ℝ} {t : ℝ}
    (ht : 1 < t) (hU₀ : ∀ x, 0 ≤ U x) (hU : MemLp U (ENNReal.ofReal t) volume) (C : ℝ≥0∞)
    (hpair : ∀ g : Vec d → ℝ, (∀ x, 0 ≤ g x) →
      MemLp g (ENNReal.ofReal (Real.conjExponent t)) volume →
      (∫⁻ x, ENNReal.ofReal (U x * g x)) ≤
        C * eLpNorm g (ENNReal.ofReal (Real.conjExponent t)) volume) :
    eLpNorm U (ENNReal.ofReal t) volume ≤ C := by
  let g := fun x => U x ^ (t - 1)
  let M := ∫⁻ x, ENNReal.ofReal (U x) ^ t
  let N := eLpNorm U (ENNReal.ofReal t) volume
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have hg₀ (x : Vec d) : 0 ≤ g x := Real.rpow_nonneg (hU₀ x) _
  have hg' : eLpNorm g (ENNReal.ofReal (Real.conjExponent t)) volume = N ^ (t - 1) :=
    eLpNorm_nonnegativeDualPower hU₀ ht
  have hg : MemLp g (ENNReal.ofReal (Real.conjExponent t)) volume := by
    rw [memLp_iff, hg']
    exact ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr ht.le) hU.eLpNorm_ne_top
  have hMN : M = N ^ t := by
    dsimp only [M, N]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr ht₀).ne'
      ENNReal.ofReal_ne_top hU.aestronglyMeasurable, ENNReal.toReal_ofReal ht₀.le,
      ← ENNReal.rpow_mul, div_mul_cancel₀ _ ht₀.ne', ENNReal.rpow_one]
    simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hU₀ _)]
  have hMtop : M ≠ ⊤ := by
    rw [hMN]
    exact ENNReal.rpow_ne_top_of_nonneg ht₀.le hU.eLpNorm_ne_top
  have hprod : (∫⁻ x, ENNReal.ofReal (U x * g x)) = M := by
    apply lintegral_congr
    intro x
    dsimp only [g]
    rw [ENNReal.ofReal_mul (hU₀ x), ← ENNReal.ofReal_rpow_of_nonneg (hU₀ x) (sub_nonneg.mpr ht.le)]
    nth_rw 1 [← ENNReal.rpow_one (ENNReal.ofReal (U x))]
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (sub_nonneg.mpr ht.le), show 1 + (t - 1) = t by ring]
  have h := hpair g hg₀ hg
  rw [hprod, hg'] at h
  have hNpow : N ^ (t - 1) = M ^ ((t - 1) / t) := by
    rw [hMN, ← ENNReal.rpow_mul, show t * ((t - 1) / t) = t - 1 by field_simp]
  rw [hNpow] at h
  have hc := ENNReal.rpow_one_div_le_of_le_mul_rpow ht hMtop h
  rwa [hMN, ← ENNReal.rpow_mul, show t * (1 / t) = 1 by field_simp, ENNReal.rpow_one] at hc

/-- The second inequality of `e.pc.max`, Section 8.
Both choices of `(s,t,q)` in the paper enter through the reciprocal-exponent
identity and the strict inequality `a < t'`. All ball norms are normalized. -/
theorem sparseBall_product_norm (hd : 3 ≤ d) (q t a : ℝ)
    (hq : 1 < q) (ht : 1 < t) (ha : 1 < a)
    (hexp : 1 / a = 1 - 1 / q - 1 / (16 * (d : ℝ))) (hat : a < Real.conjExponent t) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ {ι : Type} [Fintype ι] (c : ι → Vec d) (r : ι → ℝ)
      (E : ι → Set (Vec d)) (m : ι → Vec d → ℝ) (h : ι → Vec d → Vec d),
      (∀ i, 0 < r i) →
      (∀ i, MeasurableSet (E i)) →
      (∀ i, E i ⊆ eBall (c i) (r i)) →
      Pairwise (fun i j => Disjoint (E i) (E j)) →
      (∀ i, volume (eBall (c i) (r i)) ≤ 2 * volume (E i)) →
      (∀ i x, 0 ≤ m i x) →
      (∀ i x, x ∉ eBall (c i) (r i) → h i x = 0) →
      (∀ i, MemLp (m i) (ENNReal.ofReal (16 * (d : ℝ))) (volume.restrict (eBall (c i) (r i)))) →
      (∀ i, MemLp (fun x => vecEuclideanNorm (h i x)) (ENNReal.ofReal q)
        (volume.restrict (eBall (c i) (r i)))) →
      eLpNorm (fun x => ∑ i, m i x * vecEuclideanNorm (h i x)) (ENNReal.ofReal t) volume ≤
        C * (⨆ i, avgLpNorm (ENNReal.ofReal (16 * (d : ℝ))) (eBall (c i) (r i)) (m i)) *
          (∑ i, volume (eBall (c i) (r i)) *
            avgLpNorm (ENNReal.ofReal q) (eBall (c i) (r i)) (fun x => vecEuclideanNorm (h i x)) ^ t) ^
              (1 / t) := by
  classical
  let b : ℝ := 16 * (d : ℝ)
  let p := Real.conjExponent a
  let t' := Real.conjExponent t
  let s := t' / a
  let C := (2 * ENNReal.ofReal ((2 : ℝ) ^ s * (3 : ℝ) ^ d * s / (s - 1))) ^ (1 / t')
  have ht' : t.HolderConjugate t' := .conjExponent ht
  have hpa : p.HolderConjugate a := (Real.HolderConjugate.conjExponent ha).symm
  have hb : 0 < b := by dsimp [b]; positivity
  have hbq : b.HolderTriple q p := by
    refine ⟨?_, hb, zero_lt_one.trans hq⟩
    have he := hpa.one_div_add_one_div
    simp only [one_div, inv_one] at he hexp
    change b⁻¹ + q⁻¹ = p⁻¹
    change a⁻¹ = 1 - q⁻¹ - b⁻¹ at hexp
    linarith only [he, hexp]
  have htp : t ≤ p := by
    apply le_of_not_gt
    intro hp
    have h := one_div_lt_one_div_of_lt hpa.pos hp
    have hh := one_div_lt_one_div_of_lt hpa.symm.pos hat
    linarith only [h, hh, hpa.one_div_add_one_div, ht'.one_div_add_one_div]
  refine ⟨C, ENNReal.rpow_ne_top_of_nonneg ht'.symm.one_div_nonneg
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top), ?_⟩
  intro ι _ c r E m h hr hEm hE hdis hhalf hm₀ hzero hm hh
  let B := fun i => eBall (c i) (r i)
  let v := fun i x => vecEuclideanNorm (h i x)
  let u := fun i => avgLpNorm (ENNReal.ofReal q) (B i) (v i)
  let K := ⨆ i, avgLpNorm (ENNReal.ofReal b) (B i) (m i)
  let X := (∑ i, volume (B i) * u i ^ t) ^ (1 / t)
  let U := fun x => ∑ i, m i x * v i x
  have hU₀ (x : Vec d) : 0 ≤ U x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hm₀ i x) (vecEuclideanNorm_nonneg (h i x))
  have hvzero (i : ι) (x : Vec d) (hx : x ∉ B i) : v i x = 0 := by
    dsimp [v]
    rw [hzero i x hx]
    simp [vecEuclideanNorm, vecNormSq, vecDot]
  have hpiece (i : ι) : MemLp (fun x => m i x * v i x) (ENNReal.ofReal t) volume := by
    have hbq' := holderTriple_ofReal hbq
    have hp : MemLp (fun x => m i x * v i x) (ENNReal.ofReal p) (volume.restrict (B i)) :=
      (hm i).fun_mul (hh i)
    have hBm : MeasurableSet (B i) := (isOpen_eBall (c i) (r i)).measurableSet
    have : IsFiniteMeasure (volume.restrict (B i)) :=
      isFiniteMeasure_restrict.mpr (volume_eBall_ne_top _ (hr i))
    have hpt := hp.mono_exponent (ENNReal.ofReal_le_ofReal htp)
    have hh' : MemLp ((B i).indicator (fun x => m i x * v i x)) (ENNReal.ofReal t) volume :=
      (memLp_indicator_iff_restrict hBm).2 hpt
    refine MemLp.ae_eq (ae_of_all _ fun x => ?_) hh'
    by_cases hx : x ∈ B i
    · exact indicator_of_mem hx _
    · simp only [indicator_of_notMem hx, hvzero i x hx, mul_zero]
  have hU : MemLp U (ENNReal.ofReal t) volume :=
    memLp_finsetSum Finset.univ (fun i _ => hpiece i)
  change eLpNorm U (ENNReal.ofReal t) volume ≤ C * K * X
  apply norm_le_from_nonnegative_tests ht hU₀ hU
  intro g hg₀ hg
  let P := fun i x => ENNReal.ofReal (m i x * v i x * g x)
  have hPMeas (i : ι) : AEMeasurable (P i) volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hpiece i).aestronglyMeasurable.mul hg.aestronglyMeasurable).aemeasurable
  have hPB (i : ι) : (∫⁻ x, P i x) = ∫⁻ x in B i, P i x := by
    rw [← lintegral_indicator (isOpen_eBall (c i) (r i)).measurableSet]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ B i
    · exact (indicator_of_mem hx _).symm
    · rw [indicator_of_notMem hx]
      simp [P, hvzero i x hx]
  have hsum : (∫⁻ x, ENNReal.ofReal (U x * g x)) = ∑ i, ∫⁻ x in B i, P i x := by
    calc
      _ = ∫⁻ x, ∑ i, P i x := by
        apply lintegral_congr
        intro x
        dsimp only [U, P]
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
        exact fun i _ => mul_nonneg (mul_nonneg (hm₀ i x) (vecEuclideanNorm_nonneg (h i x))) (hg₀ x)
      _ = _ := by rw [lintegral_finsetSum' _ (fun i _ => hPMeas i)]; simp only [hPB]
  rw [hsum]
  have hbound (i : ι) : (∫⁻ x in B i, P i x) ≤
      K * (volume (B i) * u i * avgLpNorm (ENNReal.ofReal a) (B i) g) :=
    local_product_test (B i) (isOpen_eBall (c i) (r i)).measurableSet (volume_eBall_pos _ (hr i)).ne'
      (volume_eBall_ne_top _ (hr i)) (m i) (v i) g
      (fun x _ => mul_nonneg (mul_nonneg (hm₀ i x) (vecEuclideanNorm_nonneg (h i x))) (hg₀ x))
      hbq hpa (hm i).aestronglyMeasurable (hh i).aestronglyMeasurable hg.aestronglyMeasurable.restrict
      K (le_iSup (fun j => avgLpNorm (ENNReal.ofReal b) (B j) (m j)) i)
  refine (Finset.sum_le_sum fun i _ => hbound i).trans ?_
  rw [← Finset.mul_sum]
  have hsamp := sparse_weighted_test_le c r E hr hEm hE hdis hhalf ht'
    (zero_lt_one.trans ha) hat u g hg
  have hmul := mul_le_mul_right hsamp K
  change _ ≤ K * (C * X * eLpNorm g (ENNReal.ofReal t') volume) at hmul
  exact hmul.trans_eq (by rw [← mul_assoc, ← mul_assoc, mul_comm K C])

end IsotropicDrift.GoodLambda
