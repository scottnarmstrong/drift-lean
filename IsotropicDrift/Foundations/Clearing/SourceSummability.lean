/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.EuclideanBall
import IsotropicDrift.Foundations.Clearing.BallNormalization
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Measure.BallVolume

/-! # The source contribution to the clearing sequence norm -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE

private theorem sum_weighted_le_of_separated_levels {ι : Type*} (j : ι → ℕ)
    (w a : ι → ℝ≥0∞) (A : ℝ≥0∞) (s : Finset ι)
    (hgap : ∀ i l, j i < j l → w i ≤ (1 / 2) * w l)
    (hgen : ∀ n, ∑ i ∈ s.filter (fun i => j i = n), a i ≤ A) :
    ∑ i ∈ s, w i * a i ≤ 2 * s.sup w * A := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · let n := (s.image j).max' (he.image j)
      obtain ⟨l, hl, hjl⟩ := Finset.mem_image.mp (Finset.max'_mem _ (he.image j))
      change j l = n at hjl
      let top := s.filter (fun i => j i = n)
      let low := s.filter (fun i => ¬j i = n)
      have hsub : low ⊂ s := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun h => by
          have hl' : l ∈ low := h.symm ▸ hl
          have he' : ¬j l = n := (Finset.mem_filter.mp hl').2
          exact he' hjl⟩
      have hlow (k : ℕ) : ∑ i ∈ low.filter (fun i => j i = k), a i ≤ A :=
        (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hsub.le)).trans (hgen k)
      have hmax : low.sup w ≤ (1 / 2) * s.sup w := by
        apply Finset.sup_le
        intro i hi
        obtain ⟨his, hin⟩ := Finset.mem_filter.mp hi
        have hle : j i ≤ n := Finset.le_max' _ _ (Finset.mem_image_of_mem _ his)
        exact (hgap i l (hjl.symm ▸ lt_of_le_of_ne hle hin)).trans
          (mul_le_mul_right (Finset.le_sup hl) _)
      have htop : ∑ i ∈ top, w i * a i ≤ s.sup w * A := by
        calc
          _ ≤ ∑ i ∈ top, s.sup w * a i :=
            Finset.sum_le_sum fun i hi => mul_le_mul_left (Finset.le_sup (Finset.mem_filter.mp hi).1) _
          _ = s.sup w * ∑ i ∈ top, a i := (Finset.mul_sum _ _ _).symm
          _ ≤ _ := mul_le_mul_right (hgen n) _
      have hlown : ∑ i ∈ low, w i * a i ≤ s.sup w * A := by
        have hh : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
          rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        calc
          _ ≤ 2 * low.sup w * A := ih low hsub hlow
          _ ≤ 2 * ((1 / 2) * s.sup w) * A := mul_le_mul_left (mul_le_mul_right hmax _) _
          _ = _ := by rw [← mul_assoc 2, hh, one_mul]
      calc
        _ = (∑ i ∈ top, w i * a i) + ∑ i ∈ low, w i * a i :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ s.sup w * A + s.sup w * A := add_le_add htop hlown
        _ = _ := by rw [← two_mul, mul_assoc]
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
      exact bot_le

private theorem double_source_factor {d : ℕ} (z : Vec d) {r s t : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hst : s < t) (he : (d : ℝ) * (1 / s - 1 / t) = 1 / 4)
    (f : Vec d → ℝ) :
    let B := euclideanBall z (2 * r)
    volume B ^ (1 / t) * (ENNReal.ofReal r * avgLpNorm (ENNReal.ofReal s) B f) =
      (volume (euclideanBall (0 : Vec d) 2) ^ (1 / s - 1 / t))⁻¹ *
        (ENNReal.ofReal r ^ (3 / 4 : ℝ) * eLpNorm f (ENNReal.ofReal s) (volume.restrict B)) := by
  let B := euclideanBall z (2 * r)
  let V := volume (euclideanBall (0 : Vec d) 2)
  let δ := 1 / s - 1 / t
  have hδ : 0 ≤ δ := sub_nonneg.mpr (one_div_le_one_div_of_le hs hst.le)
  have hVt : volume B ≠ ∞ := volume_euclideanBall_ne_top _ (mul_nonneg (by norm_num) hr.le)
  have hV₀ : volume B ≠ 0 := (volume_euclideanBall_pos _ (mul_pos (by norm_num) hr)).ne'
  change volume B ^ (1 / t) * _ = _
  rw [PoincareForms.avgLpNorm_eq_mul_eLpNorm _ hVt, one_div (a := ENNReal.ofReal s), ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hs.le, ← one_div]
  have hpow : volume B ^ (1 / t) * (volume B)⁻¹ ^ (1 / s) = (volume B ^ δ)⁻¹ := by
    rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_neg,
      ← ENNReal.rpow_add _ _ hV₀ hVt]
    congr 1
    dsimp [δ]
    ring
  have hscale : (volume B ^ δ)⁻¹ * ENNReal.ofReal r = (V ^ δ)⁻¹ * ENNReal.ofReal r ^ (3 / 4 : ℝ) := by
    change (volume (euclideanBall z (2 * r)) ^ δ)⁻¹ * _ = (V ^ δ)⁻¹ * _
    rw [volume_double_rpow z hr δ hδ, show (d : ℝ) * δ = 1 / 4 from he,
      ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg hδ (volume_euclideanBall_ne_top _ (by norm_num)))),
      ← ENNReal.ofReal_rpow_of_nonneg hr.le (by norm_num), mul_assoc]
    have h := ENNReal.rpow_add (x := ENNReal.ofReal r) (- (1 / 4 : ℝ)) 1
      (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.rpow_one, ENNReal.rpow_neg, show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num] at h
    rw [← h]
  calc
    _ = (volume B ^ (1 / t) * (volume B)⁻¹ ^ (1 / s)) *
        ENNReal.ofReal r * eLpNorm f (ENNReal.ofReal s) (volume.restrict B) := by
      simp only [one_div]
      ac_rfl
    _ = _ := by rw [hpow, ← mul_assoc, hscale]

/-- Section 8. The localized scalar data have the stated
weighted sequence norm. The separation assumption uses the joint bound
`g ≤ 1/2` and the consequent radius ratio at distinct occupied generations. -/
theorem removal_source_summability {d : ℕ} {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : 4 / 3 ≤ t) (he : (d : ℝ) * (1 / s - 1 / t) = 1 / 4) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ {ι : Type} [Fintype ι] (p : ι → Vec d) (ρ : ι → ℝ) (j : ι → ℕ)
      (_hρ : ∀ i, 0 < ρ i),
      let B i := euclideanBall (p i) (2 * ρ i)
      let M := Finset.univ.sup (fun i => ENNReal.ofReal (ρ i))
      (∀ i l, i ≠ l → j i = j l → Disjoint (B i) (B l)) →
      (∀ i l, j i < j l → ρ i ≤ (1 / 2) * ρ l) →
      ∀ (f : Vec d → ℝ), MemLp f (ENNReal.ofReal s) volume →
      (∑ i, volume (B i) * (ENNReal.ofReal (ρ i) * avgLpNorm (ENNReal.ofReal s) (B i) f) ^ t) ^ (1 / t) ≤
        C * M ^ (3 / 4 : ℝ) * eLpNorm f (ENNReal.ofReal s) volume := by
  classical
  let V := volume (euclideanBall (0 : Vec d) 2)
  let δ := 1 / s - 1 / t
  let K := (V ^ δ)⁻¹
  have ht₀ : 0 < t := hs.trans hst
  have hα : 1 ≤ (3 / 4 : ℝ) * t := by linarith only [ht]
  have hδ : 0 ≤ δ := sub_nonneg.mpr (one_div_le_one_div_of_le hs hst.le)
  have hKt : K ≠ ∞ := ENNReal.inv_ne_top.mpr
    (ENNReal.rpow_pos_of_nonneg (volume_euclideanBall_pos _ (by norm_num)) hδ).ne'
  refine ⟨(2 : ℝ≥0∞) ^ (1 / t) * K,
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by norm_num)) hKt.lt_top, ?_⟩
  intro ι _ p ρ j hρ B M hsame hgap f hf
  let N := eLpNorm f (ENNReal.ofReal s) volume
  let F i := eLpNorm f (ENNReal.ofReal s) (volume.restrict (B i))
  have hpow (μ : Measure (Vec d)) (hm : AEStronglyMeasurable f μ) :
      eLpNorm f (ENNReal.ofReal s) μ ^ s = ∫⁻ x, ‖f x‖ₑ ^ s ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hs).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hs.le, ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one]
  have hgen (n : ℕ) : ∑ i ∈ Finset.univ.filter (fun i => j i = n), F i ^ t ≤ N ^ t := by
    let I := Finset.univ.filter (fun i => j i = n)
    have hdis : Set.PairwiseDisjoint (↑I) B := by
      intro i hi l hl hn
      exact hsame i l hn ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hl).2.symm)
    have hSum : ∑ i ∈ I, F i ^ s ≤ N ^ s := by
      simp_rw [F, hpow _ hf.aestronglyMeasurable.restrict, show N ^ s = _ from hpow _ hf.aestronglyMeasurable]
      rw [← lintegral_biUnion_finset hdis (fun i _ => (isOpen_euclideanBall (p i) (2 * ρ i)).measurableSet)]
      exact setLIntegral_le_lintegral _ _
    have hFi (i : ι) : F i ≤ N := eLpNorm_mono_measure f Measure.restrict_le_self
    have hsplit (a : ℝ≥0∞) : a ^ t = a ^ s * a ^ (t - s) := by
      calc
        _ = a ^ (s + (t - s)) := congrArg (fun z : ℝ => a ^ z) (by ring)
        _ = _ := ENNReal.rpow_add_of_nonneg s (t - s) hs.le (sub_nonneg.mpr hst.le)
    calc
      _ ≤ ∑ i ∈ I, F i ^ s * N ^ (t - s) := by
        apply Finset.sum_le_sum
        intro i _
        rw [hsplit (F i)]
        exact mul_le_mul_right (ENNReal.rpow_le_rpow (hFi i) (sub_nonneg.mpr hst.le)) _
      _ = (∑ i ∈ I, F i ^ s) * N ^ (t - s) := (Finset.sum_mul _ _ _).symm
      _ ≤ N ^ s * N ^ (t - s) := mul_le_mul_left hSum _
      _ = N ^ t := (hsplit N).symm
  let w i := ENNReal.ofReal (ρ i) ^ ((3 / 4 : ℝ) * t)
  have hweight (i l : ι) (hil : j i < j l) : w i ≤ (1 / 2) * w l := by
    have hhalf : (1 / 2 : ℝ≥0∞) ^ ((3 / 4 : ℝ) * t) ≤ 1 / 2 := by
      nth_rw 2 [← ENNReal.rpow_one (1 / 2 : ℝ≥0∞)]
      exact ENNReal.rpow_le_rpow_of_exponent_ge (by norm_num) hα
    have hρle : ENNReal.ofReal (ρ i) ≤ (1 / 2) * ENNReal.ofReal (ρ l) := by
      have h := ENNReal.ofReal_le_ofReal (hgap i l hil)
      rwa [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal (1 / 2) = 1 / 2 by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num] at h
    calc
      _ ≤ ((1 / 2) * ENNReal.ofReal (ρ l)) ^ ((3 / 4 : ℝ) * t) :=
        ENNReal.rpow_le_rpow hρle (zero_le_one.trans hα)
      _ ≤ _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hα)]
        exact mul_le_mul_left hhalf _
  have hsum := sum_weighted_le_of_separated_levels j w (fun i => F i ^ t) (N ^ t)
    Finset.univ hweight hgen
  have hsup : Finset.univ.sup w ≤ M ^ ((3 / 4 : ℝ) * t) := by
    exact Finset.sup_le fun i hi => ENNReal.rpow_le_rpow (Finset.le_sup (f := fun l => ENNReal.ofReal (ρ l)) hi) (zero_le_one.trans hα)
  have hterm (i : ι) : volume (B i) *
      (ENNReal.ofReal (ρ i) * avgLpNorm (ENNReal.ofReal s) (B i) f) ^ t = K ^ t * (w i * F i ^ t) := by
    have hh := congrArg (fun a : ℝ≥0∞ => a ^ t) (double_source_factor (p i) (hρ i) hs hst he f)
    change (volume (B i) ^ (1 / t) *
      (ENNReal.ofReal (ρ i) * avgLpNorm (ENNReal.ofReal s) (B i) f)) ^ t =
      (K * (ENNReal.ofReal (ρ i) ^ (3 / 4 : ℝ) * F i)) ^ t at hh
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht₀.le, ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ ht₀.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg K _ ht₀.le,
      ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal (ρ i) ^ (3 / 4 : ℝ)) _ ht₀.le,
      ← ENNReal.rpow_mul] at hh
    exact hh
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hroot : 0 ≤ 1 / t := one_div_nonneg.mpr ht₀.le
  calc
    _ ≤ (K ^ t * (2 * M ^ ((3 / 4 : ℝ) * t) * N ^ t)) ^ (1 / t) :=
      ENNReal.rpow_le_rpow (mul_le_mul_right
        (hsum.trans (mul_le_mul_left (mul_le_mul_right hsup _) _)) _) hroot
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hroot, ENNReal.mul_rpow_of_nonneg _ _ hroot,
        ENNReal.mul_rpow_of_nonneg _ _ hroot]
      simp only [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ ht₀.ne', ENNReal.rpow_one]
      rw [mul_inv_cancel_right₀ ht₀.ne']
      change K * ((2 : ℝ≥0∞) ^ t⁻¹ * M ^ (3 / 4 : ℝ) * N) =
        (2 : ℝ≥0∞) ^ t⁻¹ * K * M ^ (3 / 4 : ℝ) * N
      ac_rfl

end IsotropicDrift.Foundations.Clearing
