/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.GenerationPacking
public import PDEFoundation.Measure.NormalizedLp
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Weighted Hölder testing for the multigeneration correction

The proof of `e.annular.7` first tests a finite sum of supported
corrections against a scalar. Hölder on each ball and then on the
weighted finite index set preserve the ball-volume factors.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

open PDE

variable {d : ℕ}

/-- The ordinary moment seminorm in extended reals. -/
@[expose] noncomputable def momentNorm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, f x ^ p ∂μ) ^ (1 / p)

/-- Hölder's inequality with three factors and the full three moment norms. -/
theorem lintegral_mul_mul_le_momentNorm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {a p q r : ℝ} (hap : a.HolderConjugate p)
    (hqr : (q / a).HolderConjugate (r / a))
    {u v f : X → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) (hf : Measurable f) :
    (∫⁻ x, (u x * v x) * f x ∂μ) ≤
      momentNorm μ q u * momentNorm μ r v * momentNorm μ p f := by
  have hq : 0 < q := (div_pos_iff.mp hqr.pos).resolve_right (by
    rintro ⟨_, han⟩
    exact (not_lt_of_ge hap.pos.le) han) |>.1
  have hr : 0 < r := (div_pos_iff.mp hqr.symm.pos).resolve_right (by
    rintro ⟨_, han⟩
    exact (not_lt_of_ge hap.pos.le) han) |>.1
  have h₁ := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hap (hu.mul hv).aemeasurable hf.aemeasurable
  have h₂ := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hqr (hu.pow_const a).aemeasurable
    (hv.pow_const a).aemeasurable
  have hqa : a * (q / a) = q := by field_simp [hap.pos.ne', hq.ne', hr.ne']
  have hra : a * (r / a) = r := by field_simp [hap.pos.ne', hq.ne', hr.ne']
  have hQa : (1 / (q / a)) * (1 / a) = 1 / q := by field_simp [hap.pos.ne', hq.ne', hr.ne']
  have hRa : (1 / (r / a)) * (1 / a) = 1 / r := by field_simp [hap.pos.ne', hq.ne', hr.ne']
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul, hqa, hra] at h₂
  have h := ENNReal.rpow_le_rpow h₂ (one_div_nonneg.mpr hap.pos.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hap.pos.le),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hQa, hRa] at h
  simp only [Pi.mul_apply] at h₁ h
  exact h₁.trans (mul_le_mul_left (by
    simpa only [momentNorm, ENNReal.mul_rpow_of_nonneg _ _ hap.nonneg] using h)
    (momentNorm μ p f))

/-- Hölder for weighted finite sums, with real weights kept inside the powers. -/
theorem sum_weighted_mul_le {ι : Type*} [Fintype ι]
    (w u v : ι → ℝ≥0∞) {t t' : ℝ} (ht : t.HolderConjugate t') :
    (∑ i, w i * (u i * v i)) ≤
      (∑ i, w i * u i ^ t) ^ (1 / t) * (∑ i, w i * v i ^ t') ^ (1 / t') := by
  let u' := fun i => w i ^ (1 / t) * u i
  let v' := fun i => w i ^ (1 / t') * v i
  have ht₁ : 1 / t + 1 / t' = 1 := by simpa only [one_div] using ht.inv_add_inv_eq_one
  have h (i : ι) : u' i * v' i = w i * (u i * v i) := by
    calc
      _ = (w i ^ (1 / t) * w i ^ (1 / t')) * (u i * v i) := by dsimp only [u', v']; ac_rfl
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr ht.nonneg)
          (one_div_nonneg.mpr ht.symm.nonneg), ht₁, ENNReal.rpow_one]
  have hu (i : ι) : u' i ^ t = w i * u i ^ t := by
    dsimp only [u']
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht.nonneg, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ ht.pos.ne', ENNReal.rpow_one]
  have hv (i : ι) : v' i ^ t' = w i * v i ^ t' := by
    dsimp only [v']
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht.symm.nonneg, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ ht.symm.pos.ne', ENNReal.rpow_one]
  simpa only [h, hu, hv] using (ENNReal.inner_le_Lp_mul_Lq (s := Finset.univ) u' v' ht)

/-- The local-to-global weighted testing bound before inserting the
generation packing estimate for the test norm. The functions to be summed
are each supported in their assigned ball. -/
theorem lintegral_sum_weightedCorrections_mul_le {ι : Type*} [Fintype ι]
    (B : ι → Set (Vec d)) (hB : ∀ i, MeasurableSet (B i))
    (hBpos : ∀ i, 0 < volume (B i)) (hBfin : ∀ i, volume (B i) < ∞)
    {a p q r t t' : ℝ} (hap : a.HolderConjugate p)
    (hqr : (q / a).HolderConjugate (r / a)) (ht : t.HolderConjugate t')
    (u v : ι → Vec d → ℝ≥0∞) (f : Vec d → ℝ≥0∞)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i)) (hf : Measurable f)
    (hs : ∀ i x, x ∉ B i → u i x = 0) {M : ℝ≥0∞}
    (hM : ∀ i, momentNorm (normalizedVolumeOn (B i)) r (v i) ≤ M) :
    (∫⁻ x, (∑ i, u i x * v i x) * f x) ≤ M *
      ((∑ i, volume (B i) * momentNorm (normalizedVolumeOn (B i)) q (u i) ^ t) ^ (1 / t) *
       (∑ i, volume (B i) * momentNorm (normalizedVolumeOn (B i)) p f ^ t') ^ (1 / t')) := by
  classical
  let U := fun i => momentNorm (normalizedVolumeOn (B i)) q (u i)
  let F := fun i => momentNorm (normalizedVolumeOn (B i)) p f
  have hloc (i : ι) : (∫⁻ x, (u i x * v i x) * f x) ≤ M * (volume (B i) * (U i * F i)) := by
    have hEq : (fun x => (u i x * v i x) * f x) =
        (B i).indicator (fun x => (u i x * v i x) * f x) := by
      funext x
      by_cases hx : x ∈ B i
      · rw [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx, hs i x hx, zero_mul]
    rw [hEq, lintegral_indicator (hB i)]
    change (∫⁻ x, (u i x * v i x) * f x ∂volumeOn (B i)) ≤ _
    rw [← volume_smul_normalizedVolumeOn_eq_volumeOn (hBpos i) (hBfin i),
      lintegral_smul_measure, smul_eq_mul]
    calc
      _ ≤ volume (B i) * (U i * momentNorm (normalizedVolumeOn (B i)) r (v i) * F i) :=
        mul_le_mul_right (lintegral_mul_mul_le_momentNorm _ hap hqr (hu i) (hv i) hf) _
      _ ≤ volume (B i) * (U i * M * F i) := by
        exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_right (hM i) _) _) _
      _ = _ := by ac_rfl
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum Finset.univ (fun i _ => (show Measurable (fun x => (u i x * v i x) * f x) from
    ((hu i).mul (hv i)).mul hf))]
  calc
    _ ≤ ∑ i, M * (volume (B i) * (U i * F i)) := Finset.sum_le_sum fun i _ => hloc i
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_right (sum_weighted_mul_le (fun i => volume (B i)) U F ht) _


/-- The tested form of `e.annular.7`, with the actual separated-generation
volume hypotheses and with the test cost in a global ordinary norm. -/
theorem lintegral_sum_weightedCorrections_mul_le_of_generationPacking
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
    (u v : ι → Vec d → ℝ≥0∞) (f : Vec d → ℝ≥0∞)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i)) (hf : Measurable f)
    (hfFinite : ∀ x, f x ≠ ∞)
    (hfMem : MemLp f (ENNReal.ofReal t') volume)
    (hs : ∀ i x, x ∉ euclideanBall (z i) (R i) → u i x = 0) {M : ℝ≥0∞}
    (hM : ∀ i, momentNorm (normalizedVolumeOn (euclideanBall (z i) (R i))) r (v i) ≤ M) :
    let B := fun i => euclideanBall (z i) (R i)
    let b := t' / p
    let C := 2 * ENNReal.ofReal ((2 : ℝ) ^ b * (3 : ℝ) ^ d * b / (b - 1))
    (∫⁻ x, (∑ i, u i x * v i x) * f x) ≤
      M * ((∑ i, volume (B i) * momentNorm (normalizedVolumeOn (B i)) q (u i) ^ t) ^ (1 / t) *
        C ^ (1 / t') * momentNorm volume t' f) := by
  dsimp only
  let B := fun i => euclideanBall (z i) (R i)
  let b := t' / p
  let C := 2 * ENNReal.ofReal ((2 : ℝ) ^ b * (3 : ℝ) ^ d * b / (b - 1))
  let g : Vec d → ℝ := fun x => (f x).toReal ^ p
  have hp := hap.symm.pos
  have hb : 1 < b := (lt_div_iff₀ hp).mpr (by simpa only [one_mul] using hpt)
  have hMset (i : ι) : MeasurableSet (B i) := (isOpen_euclideanBall _ _).measurableSet
  have hBpos (i : ι) : 0 < volume (B i) := volume_euclideanBall_pos _ (hR i)
  have hBfin (i : ι) : volume (B i) < ∞ := (volume_euclideanBall_ne_top _ (hR i).le).lt_top
  have hga (x : Vec d) : ENNReal.ofReal |g x| = f x ^ p := by
    dsimp only [g]
    rw [abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal (hfFinite x)]
  have hPow : p * b = t' := by dsimp only [b]; field_simp [hp.ne']
  have hgMem : MemLp g (ENNReal.ofReal b) volume := by
    have hMeas : Measurable g := hf.ennreal_toReal.pow_const _
    rw [memLp_iff]
    have he := hfMem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr ht.symm.pos).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal ht.symm.nonneg] at he
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hb)).ne'
      ENNReal.ofReal_ne_top hMeas.aestronglyMeasurable, ENNReal.toReal_ofReal (zero_lt_one.trans hb).le]
    simp_rw [Real.enorm_eq_ofReal_abs, hga, ← ENNReal.rpow_mul, hPow]
    simp only [enorm_eq_self] at he
    have hi : (∫⁻ x, f x ^ t') ≠ ∞ := by
      intro h
      rw [h, ENNReal.top_rpow_of_pos (one_div_pos.mpr ht.symm.pos)] at he
      exact (lt_irrefl _ he)
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr (zero_lt_one.trans hb).le) hi
  have hbase := sum_ball_average_rpow_le_of_retainedPart z R hR date hdisj hv₀ hinter g hb hgMem
  have hgpow (x : Vec d) : ENNReal.ofReal (|g x| ^ b) = f x ^ t' := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_lt_one.trans hb).le,
      hga, ← ENNReal.rpow_mul, hPow]
  have hloc (i : ι) :
      momentNorm (normalizedVolumeOn (B i)) p f ^ t' =
        ((volume (B i))⁻¹ * ∫⁻ x in B i, ENNReal.ofReal |g x|) ^ b := by
    unfold momentNorm normalizedVolumeOn
    rw [lintegral_smul_measure, smul_eq_mul, ← ENNReal.rpow_mul]
    simp_rw [hga]
    have he : 1 / p * t' = b := by dsimp only [b]; ring
    rw [he]
  have hPack : (∑ i, volume (B i) * momentNorm (normalizedVolumeOn (B i)) p f ^ t') ≤
      C * (∫⁻ x, f x ^ t') := by
    simp_rw [hloc]
    simpa only [hgpow] using hbase
  have hb' := lintegral_sum_weightedCorrections_mul_le B hMset hBpos hBfin hap hqr ht
    u v f hu hv hf hs hM
  refine hb'.trans ?_
  apply mul_le_mul_right
  rw [mul_assoc]
  apply mul_le_mul_right
  have h := ENNReal.rpow_le_rpow hPack (one_div_nonneg.mpr ht.symm.nonneg)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr ht.symm.nonneg)] at h
  exact h

end IsotropicDrift.Foundations.Poincare
