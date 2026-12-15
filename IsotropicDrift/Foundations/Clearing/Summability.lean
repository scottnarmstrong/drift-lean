/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Geometry.EuclideanBall
import IsotropicDrift.Foundations.GradMax.SparseBalls
import PDEFoundation.Measure.BallVolume
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Weighted summation over the sparse balls in clearing -/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE

private theorem weightedHolder {ι : Type*} [Fintype ι] {t t' : ℝ}
    (ht : t.HolderConjugate t') (w x y : ι → ℝ≥0∞) :
    (∑ i, w i * (x i * y i)) ≤
      (∑ i, w i * x i ^ t) ^ (1 / t) * (∑ i, w i * y i ^ t') ^ (1 / t') := by
  let _ : MeasurableSpace ι := ⊤
  let μ : Measure ι := ∑ i, w i • Measure.dirac i
  have hμ (f : ι → ℝ≥0∞) : ∫⁻ i, f i ∂μ = ∑ i, w i * f i := by
    rw [show μ = ∑ i ∈ Finset.univ, w i • Measure.dirac i from rfl, lintegral_finsetSum_measure]
    apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_smul_measure, lintegral_dirac' i (show Measurable f from fun _ _ => trivial), smul_eq_mul]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ ht
    (show Measurable x from fun _ _ => trivial).aemeasurable
    (show Measurable y from fun _ _ => trivial).aemeasurable
  simpa only [Pi.mul_apply, hμ] using h

private theorem avgProductHolder {d : ℕ} {b q a : ℝ}
    (hqa : q.HolderTriple a (Real.conjExponent b)) (hb : 1 < b)
    (B : Set (Vec d)) (m h f : Vec d → ℝ)
    (hm : AEStronglyMeasurable m (volume.restrict B))
    (hh : AEStronglyMeasurable h (volume.restrict B))
    (hf : AEStronglyMeasurable f (volume.restrict B)) :
    (∫⁻ x, ‖m x * h x * f x‖ₑ ∂((volume B)⁻¹ • volume.restrict B)) ≤
      avgLpNorm (ENNReal.ofReal b) B m * avgLpNorm (ENNReal.ofReal q) B h *
        avgLpNorm (ENNReal.ofReal a) B f := by
  let μ := (volume B)⁻¹ • volume.restrict B
  have hb' := Real.HolderConjugate.conjExponent hb
  let _ := hqa.ennrealOfReal
  let _ := hb'.ennrealOfReal
  have h₁ := eLpNorm_smul_le_mul_eLpNorm
    (p := ENNReal.ofReal b) (q := ENNReal.ofReal (Real.conjExponent b)) (r := 1)
    (hm.smul_measure (volume B)⁻¹) ((hh.mul hf).smul_measure (volume B)⁻¹)
  have h₂ := eLpNorm_smul_le_mul_eLpNorm
    (p := ENNReal.ofReal q) (q := ENNReal.ofReal a) (r := ENNReal.ofReal (Real.conjExponent b))
    (hh.smul_measure (volume B)⁻¹) (hf.smul_measure (volume B)⁻¹)
  change eLpNorm (fun x => m x * (h x * f x)) 1 μ ≤
    avgLpNorm (ENNReal.ofReal b) B m *
      eLpNorm (fun x => h x * f x) (ENNReal.ofReal (Real.conjExponent b)) μ at h₁
  change eLpNorm (fun x => h x * f x) (ENNReal.ofReal (Real.conjExponent b)) μ ≤
    avgLpNorm (ENNReal.ofReal q) B h * avgLpNorm (ENNReal.ofReal a) B f at h₂
  have hmeas : AEStronglyMeasurable (fun x => m x * h x * f x) μ :=
    ((hm.mul hh).mul hf).smul_measure _
  rw [← eLpNorm_one_eq_lintegral_enorm hmeas]
  simp only [mul_assoc]
  exact h₁.trans (mul_le_mul_right h₂ _)

private theorem norm_le_of_nonneg_pairing {d : ℕ} {t t' : ℝ}
    (ht : t.HolderConjugate t') {F : Vec d → ℝ} (hF : MemLp F (ENNReal.ofReal t) volume)
    {A : ℝ≥0∞}
    (hpair : ∀ f : Vec d → ℝ, (∀ x, 0 ≤ f x) → MemLp f (ENNReal.ofReal t') volume →
      (∫⁻ x, ‖F x * f x‖ₑ) ≤ A * eLpNorm f (ENNReal.ofReal t') volume) :
    eLpNorm F (ENNReal.ofReal t) volume ≤ A := by
  let f : Vec d → ℝ := fun x => ‖F x‖ ^ (t - 1)
  have hpow := ht.sub_one_pos
  have hdiv : ENNReal.ofReal t / ENNReal.ofReal (t - 1) = ENNReal.ofReal t' := by
    rw [← ENNReal.ofReal_div_of_pos hpow, ht.conjugate_eq]
  have hf : MemLp f (ENNReal.ofReal t') volume := by
    simpa only [ENNReal.toReal_ofReal hpow.le, hdiv] using hF.norm_rpow_div (ENNReal.ofReal (t - 1))
  let N := eLpNorm F (ENNReal.ofReal t) volume
  have hfn : eLpNorm f (ENNReal.ofReal t') volume = N ^ (t - 1) := by
    rw [← hdiv]
    have he := eLpNorm_norm_rpow (p := ENNReal.ofReal t / ENNReal.ofReal (t - 1))
      F hF.aestronglyMeasurable hpow
    rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hpow).ne' ENNReal.ofReal_ne_top] at he
    exact he
  have hpower : (∫⁻ x, ‖F x * f x‖ₑ) = N ^ t := by
    have he (x : Vec d) : ‖F x * f x‖ₑ = ‖F x‖ₑ ^ t := by
      have hsum : (1 : ℝ) + (t - 1) = t := by ring
      rw [enorm_mul, Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
      change ‖F x‖ₑ * ENNReal.ofReal (‖F x‖ ^ (t - 1)) = _
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpow.le, ofReal_norm]
      calc
        _ = ‖F x‖ₑ ^ (1 + (t - 1)) := by
          rw [ENNReal.rpow_add_of_nonneg 1 (t - 1) zero_le_one hpow.le, ENNReal.rpow_one]
        _ = _ := by rw [hsum]
    simp_rw [he]
    rw [show N = (∫⁻ x, ‖F x‖ₑ ^ t) ^ (1 / t) by
      dsimp only [N]
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr ht.pos).ne'
        ENNReal.ofReal_ne_top hF.aestronglyMeasurable, ENNReal.toReal_ofReal ht.nonneg],
      ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ ht.ne_zero, ENNReal.rpow_one]
  have hb := hpair f (fun x => Real.rpow_nonneg (norm_nonneg (F x)) _) hf
  rw [hpower, hfn] at hb
  by_cases hN : N = 0
  · exact hN.le.trans bot_le
  have hNtop : N ≠ ∞ := hF.eLpNorm_ne_top
  have hsplit : N ^ t = N * N ^ (t - 1) := by
    have he : (1 : ℝ) + (t - 1) = t := by ring
    calc
      _ = N ^ (1 + (t - 1)) := congrArg (fun p : ℝ => N ^ p) he.symm
      _ = _ := by rw [ENNReal.rpow_add_of_nonneg 1 (t - 1) zero_le_one hpow.le, ENNReal.rpow_one]
  rw [hsplit] at hb
  exact (ENNReal.mul_le_mul_iff_left ((ENNReal.rpow_pos (bot_lt_iff_ne_bot.mpr hN) hNtop).ne')
    (ENNReal.rpow_ne_top_of_nonneg hpow.le hNtop)).mp hb

/-- The second inequality of `e.pc.max` (Section 8).
In clearing, `b = 16*d` and `(t,q)` is either `(4*d,8*d)` or
`(12*d/(4*d-3),6*d/(2*d-3))`.
The exponents satisfy `1/a + 1/q + 1/b = 1` and `a < t'`.
The fields are represented here by their real magnitudes, so in the vector
application `h i` can be the Euclidean norm of the corresponding field. -/
theorem sparseBall_weighted_sum {d : ℕ} {t q b a : ℝ}
    (ht : 1 < t) (hb : 1 < b) (ha : 1 ≤ a)
    (hqa : q.HolderTriple a (Real.conjExponent b)) (hat : a < Real.conjExponent t) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ {ι : Type} [Fintype ι] (c : ι → Vec d) (r : ι → ℝ) (E : ι → Set (Vec d))
      (m h : ι → Vec d → ℝ), (∀ i, 0 < r i) →
      (∀ i, MeasurableSet (E i)) → (∀ i, E i ⊆ euclideanBall (c i) (r i)) →
      Pairwise (fun i j => Disjoint (E i) (E j)) →
      (∀ i, volume (euclideanBall (c i) (r i)) ≤ 2 * volume (E i)) →
      (∀ i x, 0 ≤ m i x) →
      (∀ i, MemLp (m i) (ENNReal.ofReal b) (volume.restrict (euclideanBall (c i) (r i)))) →
      (∀ i, MemLp (h i) (ENNReal.ofReal q) (volume.restrict (euclideanBall (c i) (r i)))) →
      (∀ i, Function.support (h i) ⊆ euclideanBall (c i) (r i)) →
      eLpNorm (fun x => ∑ i, m i x * |h i x|) (ENNReal.ofReal t) volume ≤
        C * (⨆ i, avgLpNorm (ENNReal.ofReal b) (euclideanBall (c i) (r i)) (m i)) *
          (∑ i, volume (euclideanBall (c i) (r i)) *
            avgLpNorm (ENNReal.ofReal q) (euclideanBall (c i) (r i)) (h i) ^ t) ^ (1 / t) := by
  classical
  let t' := Real.conjExponent t
  have htc : t.HolderConjugate t' := Real.HolderConjugate.conjExponent ht
  have hbc := Real.HolderConjugate.conjExponent hb
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨C, hC, hSparse⟩ := GradMax.sparseBall_avgLpNorm (d := d) (t' / a)
    ((one_lt_div ha₀).2 hat)
  refine ⟨C, hC, ?_⟩
  intro ι _ c r E m h hr hEm hEB hdis hhalf hm₀ hm hh hSupp
  let B i := euclideanBall (c i) (r i)
  let F (x : Vec d) := ∑ i, m i x * |h i x|
  let M := ⨆ i, avgLpNorm (ENNReal.ofReal b) (B i) (m i)
  let H i := avgLpNorm (ENNReal.ofReal q) (B i) (h i)
  let X := (∑ i, volume (B i) * H i ^ t) ^ (1 / t)
  have hBm (i : ι) : MeasurableSet (B i) := (isOpen_euclideanBall _ _).measurableSet
  have hF₀ (x : Vec d) : 0 ≤ F x := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hm₀ i x) (abs_nonneg _)
  have hu : q.HolderTriple b (q⁻¹ + b⁻¹)⁻¹ := .of_pos hqa.pos hbc.pos
  have htu : t ≤ (q⁻¹ + b⁻¹)⁻¹ := by
    have he : q⁻¹ + b⁻¹ + a⁻¹ = 1 := by
      linarith only [hqa.inv_add_inv_eq_inv, hbc.inv_add_inv_eq_one]
    have hsmall : t'⁻¹ < a⁻¹ := inv_strictAnti₀ ha₀ hat
    have hle : q⁻¹ + b⁻¹ ≤ t⁻¹ := by
      linarith only [he, hsmall, htc.inv_add_inv_eq_one]
    exact (le_inv_comm₀ htc.pos (add_pos hu.inv_pos hu.symm.inv_pos)).mpr hle
  have habs (i : ι) : MemLp (fun x => |h i x|) (ENNReal.ofReal q) (volume.restrict (B i)) :=
    (hh i).abs
  have hFi (i : ι) : MemLp (fun x => m i x * |h i x|) (ENNReal.ofReal t) volume := by
    let _ := hu.symm.ennrealOfReal
    let _ : IsFiniteMeasure (volume.restrict (B i)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_euclideanBall_ne_top _ (hr i).le).lt_top⟩
    have hlocal : MemLp (fun x => m i x * |h i x|) (ENNReal.ofReal t)
        (volume.restrict (B i)) := ((hm i).mul (habs i)).mono_exponent (ENNReal.ofReal_le_ofReal htu)
    have hind : MemLp ((B i).indicator (fun x => m i x * |h i x|)) (ENNReal.ofReal t) volume :=
      (memLp_indicator_iff_restrict (hBm i)).mpr hlocal
    refine (memLp_congr_ae (ae_of_all _ fun x => ?_)).mp hind
    by_cases hx : x ∈ B i
    · rw [Set.indicator_of_mem hx]
    · have he : h i x = 0 := Function.notMem_support.mp (fun hn => hx (hSupp i hn))
      rw [Set.indicator_of_notMem hx, he, abs_zero, mul_zero]
  have hF : MemLp F (ENNReal.ofReal t) volume :=
    memLp_finsetSum _ fun i _ => hFi i
  change eLpNorm F (ENNReal.ofReal t) volume ≤ C * M * X
  apply norm_le_of_nonneg_pairing htc hF
  intro f hf₀ hf
  let Y i := avgLpNorm (ENNReal.ofReal a) (B i) f
  have hlocal (i : ι) : (∫⁻ x, ‖m i x * |h i x| * f x‖ₑ) ≤
      M * (volume (B i) * (H i * Y i)) := by
    let J : Vec d → ℝ≥0∞ := fun x => ‖m i x * |h i x| * f x‖ₑ
    have hJ : Function.support J ⊆ B i := by
      intro x hx
      by_contra hn
      have he : h i x = 0 := Function.notMem_support.mp (fun hs => hn (hSupp i hs))
      apply hx
      simp only [J, he, abs_zero, mul_zero, zero_mul, enorm_zero]
    have hb₀ := (volume_euclideanBall_pos (c i) (hr i)).ne'
    have hbtop := volume_euclideanBall_ne_top (c i) (hr i).le
    have he : (∫⁻ x, J x) = volume (B i) *
        ∫⁻ x, J x ∂((volume (B i))⁻¹ • volume.restrict (B i)) := by
      rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hb₀ hbtop,
        one_mul]
      exact (setLIntegral_eq_of_support_subset hJ).symm
    have hHol := avgProductHolder hqa hb (B i) (m i) (fun x => |h i x|) f
      (hm i).aestronglyMeasurable (habs i).aestronglyMeasurable hf.aestronglyMeasurable.restrict
    have hnorm : avgLpNorm (ENNReal.ofReal q) (B i) (fun x => |h i x|) = H i := by
      exact eLpNorm_norm _ ((hh i).aestronglyMeasurable.smul_measure _)
    rw [hnorm] at hHol
    change (∫⁻ x, J x) ≤ _
    rw [he]
    calc
      _ ≤ volume (B i) * (avgLpNorm (ENNReal.ofReal b) (B i) (m i) * H i * Y i) :=
        mul_le_mul_right hHol _
      _ ≤ volume (B i) * (M * H i * Y i) := by
        have hi : avgLpNorm (ENNReal.ofReal b) (B i) (m i) ≤ M :=
          le_iSup (fun j => avgLpNorm (ENNReal.ofReal b) (B j) (m j)) i
        exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_left hi _) _) _
      _ = _ := by ac_rfl
  have hsplit : (∫⁻ x, ‖F x * f x‖ₑ) = ∑ i, ∫⁻ x, ‖m i x * |h i x| * f x‖ₑ := by
    have he (x : Vec d) : ‖F x * f x‖ₑ = ∑ i, ‖m i x * |h i x| * f x‖ₑ := by
      rw [Real.enorm_eq_ofReal (mul_nonneg (hF₀ x) (hf₀ x))]
      simp only [F, Finset.sum_mul]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (mul_nonneg (hm₀ i x) (abs_nonneg _)) (hf₀ x))]
      exact Finset.sum_congr rfl fun i _ =>
        (Real.enorm_eq_ofReal (mul_nonneg (mul_nonneg (hm₀ i x) (abs_nonneg _)) (hf₀ x))).symm
    simp_rw [he]
    exact lintegral_finsetSum' _ fun i _ => ((hFi i).aestronglyMeasurable.mul
      hf.aestronglyMeasurable).enorm
  have hY : (∑ i, volume (B i) * Y i ^ t') ^ (1 / t') ≤
      C * eLpNorm f (ENNReal.ofReal t') volume :=
    hSparse a t' ha rfl c r E f hr hEm hEB hdis hhalf hf
  rw [hsplit]
  calc
    _ ≤ ∑ i, M * (volume (B i) * (H i * Y i)) := Finset.sum_le_sum fun i _ => hlocal i
    _ = M * ∑ i, volume (B i) * (H i * Y i) := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (X * (∑ i, volume (B i) * Y i ^ t') ^ (1 / t')) :=
      mul_le_mul_right (weightedHolder htc (fun i => volume (B i)) H Y) _
    _ ≤ M * (X * (C * eLpNorm f (ENNReal.ofReal t') volume)) :=
      mul_le_mul_right (mul_le_mul_right hY _) _
    _ = _ := by ac_rfl

end IsotropicDrift.Foundations.Clearing
