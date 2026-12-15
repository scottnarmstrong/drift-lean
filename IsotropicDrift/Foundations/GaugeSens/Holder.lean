/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Sobolev.H1.ZeroBoundary
public import Mathlib.MeasureTheory.Integral.Average
import PDEFoundation.Sobolev.Inequalities.ZeroBoundarySobolev
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Hölder and Sobolev estimates for gauge sensitivity

The paper, Section 12.
-/

public section

open PDE MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace IsotropicDrift.Foundations.GaugeSens

private theorem abs_integral_le_eLpNorm_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, |f x| ≤ g x) :
    ENNReal.ofReal |∫ x, f x ∂μ| ≤ eLpNorm g 1 μ := by
  have hg₀ : 0 ≤ᵐ[μ] g := h.mono fun x hx => (abs_nonneg (f x)).trans hx
  have hle : |∫ x, f x ∂μ| ≤ ∫ x, g x ∂μ := by
    have hf : |∫ x, f x ∂μ| ≤ ∫ x, ‖f x‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    exact hf.trans (integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg (f x)) hg
      (h.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx))
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hg hg₀,
    eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]
  exact lintegral_congr_ae (hg₀.mono fun x hx => by
    dsimp only
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hx])

private theorem eLpNorm_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {p q r : ℝ≥0∞} (hr : 0 < r) [ENNReal.HolderTriple p q r] :
    eLpNorm (fun x => f x * g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  change eLpNorm (f • g) r μ ≤ _
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos hr

private theorem holderTriple_sobolev_dim (d : ℕ) (hd : 3 ≤ d) :
    ENNReal.HolderTriple (ENNReal.ofReal (sobolevConjugate d 2)) (d : ℕ) 2 := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hd₀ : (0 : ℝ) < d := by linarith only [hd']
  have hq := sobolevConjugate_pos (by norm_num : (0 : ℝ) < 2) hd'
  constructor
  rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_inv_of_pos hd₀,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_add (inv_nonneg.mpr hq.le) (inv_nonneg.mpr hd₀.le),
    inv_sobolevConjugate (by norm_num : (0 : ℝ) < 2) hd', sub_add_cancel]

/-- Section 12, with exponents (2d/(d-2), d, 2).
The residual E can be either G or the field G/χ. The factor |Q|⁻¹
is explicit, and the Sobolev constant depends only on d. -/
theorem residual_integral_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ≥0, ∀ {Q D : Set (Vec d)}, D ⊆ Q →
      ∀ (u : H1Function Q) (w : H10Function Q) (E : Vec d → Vec d),
      MemLp (fun x => vecEuclideanNorm (E x)) (d : ℕ) (volumeOn D) →
      ENNReal.ofReal |(∫ x in D, w.toFun x * vecDot (E x) (u.grad x)) / volume.real Q| ≤
        (volume Q)⁻¹ * (C : ℝ≥0∞) *
          eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Q) *
          eLpNorm (fun x => vecEuclideanNorm (E x)) (d : ℕ) (volumeOn D) *
          eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn D) := by
  refine ⟨zeroBoundarySobolevConstantTwo d, ?_⟩
  intro Q D hDQ u w E hE
  let q := ENNReal.ofReal (sobolevConjugate d 2)
  let : ENNReal.HolderTriple q (d : ℕ) 2 := holderTriple_sobolev_dim d hd
  have hm : volumeOn D ≤ volumeOn Q := Measure.restrict_mono_set _ hDQ
  have hw : MemLp w.toFun q (volumeOn D) :=
    (SobolevAdapt.memLp_sobolevConjugate_two_of_h10 hd w).mono_measure hm
  have hu := u.gradMemL2.memLp_vecEuclideanNorm.mono_measure hm
  let f := fun x => |w.toFun x|
  let g := fun x => vecEuclideanNorm (E x)
  let h := fun x => vecEuclideanNorm (u.grad x)
  have hfg : MemLp (fun x => f x * g x) 2 (volumeOn D) := hw.norm.mul hE
  have hprod : Integrable (fun x => f x * g x * h x) (volumeOn D) := hfg.integrable_mul hu
  have hbound : ENNReal.ofReal |∫ x in D, w.toFun x * vecDot (E x) (u.grad x)| ≤
      eLpNorm (fun x => f x * g x * h x) 1 (volumeOn D) :=
    abs_integral_le_eLpNorm_one hprod (Eventually.of_forall fun x => by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_vecDot_le_vecEuclideanNorm_mul _ _) (abs_nonneg _))
  have hfgN : eLpNorm (fun x => f x * g x) 2 (volumeOn D) ≤
      eLpNorm w.toFun q (volumeOn D) * eLpNorm g (d : ℕ) (volumeOn D) := by
    have hh := eLpNorm_mul_le (f := f) (g := g) (μ := volumeOn D) (p := q) (q := (d : ℕ)) (r := 2)
      (by norm_num : (0 : ℝ≥0∞) < 2)
    simpa only [f, ← Real.norm_eq_abs, eLpNorm_norm _ hw.aestronglyMeasurable] using hh
  have hwN : eLpNorm w.toFun q (volumeOn D) ≤
      (zeroBoundarySobolevConstantTwo d : ℝ≥0∞) *
        eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volumeOn Q) :=
    (eLpNorm_mono_measure _ hm).trans (eLpNormOn_sobolevConjugate_two_le_euclideanFieldELpNormOn hd w)
  have hraw := hbound.trans <| (eLpNorm_mul_le (p := 2) (q := 2) zero_lt_one).trans <|
    mul_le_mul' (hfgN.trans (mul_le_mul' hwN le_rfl)) le_rfl
  by_cases hQ : volume.real Q = 0
  · simp [hQ]
  have hQpos := lt_of_le_of_ne (measureReal_nonneg (μ := volume) (s := Q)) (Ne.symm hQ)
  rw [abs_div, abs_of_nonneg hQpos.le, ENNReal.ofReal_div_of_pos hQpos]
  have hV : ENNReal.ofReal (volume.real Q) = volume Q :=
    ENNReal.ofReal_toReal (fun h => hQ (by simp [measureReal_def, h]))
  rw [hV]
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul' (a := (volume Q)⁻¹) le_rfl hraw

private theorem holderTriple_ofReal {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : p⁻¹ + q⁻¹ = r⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) := by
  constructor
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_inv_of_pos hr,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hq.le), h]

private theorem holderTriple_fourDim (d : ℕ) (hd : 3 ≤ d) :
    ENNReal.HolderTriple ((4 * d : ℕ) : ℝ≥0∞) ((4 * d : ℕ) : ℝ≥0∞)
      ((2 * d : ℕ) : ℝ≥0∞) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h := holderTriple_ofReal (p := 4 * (d : ℝ)) (q := 4 * (d : ℝ))
    (r := 2 * (d : ℝ)) (by positivity) (by positivity) (by positivity) (by
      field_simp [hd'.ne']
      norm_num)
  have h₄ : (↑(4 * d : ℕ) : ℝ) = 4 * d := by norm_cast
  have h₂ : (↑(2 * d : ℕ) : ℝ) = 2 * d := by norm_cast
  simpa only [← h₄, ← h₂, ENNReal.ofReal_natCast] using h

private theorem dim_exponent_eq (d : ℕ) (hd : 3 ≤ d) :
    ((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (2 * (d : ℝ) / (2 * (d : ℝ) - 1)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (↑(2 * d : ℕ) : ℝ) = 2 * d := by norm_cast
  have h₂ : (↑(2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_cast
  rw [ENNReal.ofReal_div_of_pos (by linarith only [hd'] : 0 < 2 * (d : ℝ) - 1),
    ← h₂, ← h₁, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem holderTriple_twoDim (d : ℕ) (hd : 3 ≤ d) :
    ENNReal.HolderConjugate ((2 * d : ℕ) : ℝ≥0∞)
      (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith only [hd']
  have h₀ : 0 < 2 * (d : ℝ) - 1 := by linarith only [hd']
  have h₁ : (↑(2 * d : ℕ) : ℝ) = 2 * d := by norm_cast
  change ENNReal.HolderTriple _ _ 1
  rw [dim_exponent_eq d hd, ← h₁, ← ENNReal.ofReal_natCast, h₁, ← ENNReal.ofReal_one]
  apply holderTriple_ofReal (by positivity) (div_pos (by positivity) h₀) zero_lt_one
  rw [inv_div, inv_one]
  field_simp [hd₀.ne']
  ring

/-- Section 12, normalized Hölder with exponents
(4d, 4d, 2d/(2d-1)). The last factor is the exterior indicator
for the changed-set term and the coefficient difference for the value term. -/
theorem avg_abs_integral_le_mul_avgLpNorm (d : ℕ) (hd : 3 ≤ d)
    {Q : Set (Vec d)} {f g k a : Vec d → ℝ}
    (hf : MemLp f ((4 * d : ℕ) : ℝ≥0∞) ((volume Q)⁻¹ • volumeOn Q))
    (hg : MemLp g ((4 * d : ℕ) : ℝ≥0∞) ((volume Q)⁻¹ • volumeOn Q))
    (hk : MemLp k (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞))
      ((volume Q)⁻¹ • volumeOn Q))
    (ha : ∀ᵐ x ∂((volume Q)⁻¹ • volumeOn Q), |a x| ≤ f x * g x * k x) :
    ENNReal.ofReal |⨍ x in Q, a x| ≤
      avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q f * avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) Q g *
        avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) Q k := by
  let μ := (volume Q)⁻¹ • volumeOn Q
  let p : ℝ≥0∞ := (4 * d : ℕ)
  let t : ℝ≥0∞ := (2 * d : ℕ)
  let r : ℝ≥0∞ := t / ((2 * d - 1 : ℕ) : ℝ≥0∞)
  let : ENNReal.HolderTriple p p t := holderTriple_fourDim d hd
  let : ENNReal.HolderConjugate t r := holderTriple_twoDim d hd
  have ht : 0 < t := by
    change 0 < ((2 * d : ℕ) : ℝ≥0∞)
    exact Nat.cast_pos.mpr (show 0 < 2 * d by omega)
  have hfg : MemLp (fun x => f x * g x) t μ := hf.mul hg
  have hprod : Integrable (fun x => f x * g x * k x) μ := hfg.integrable_mul hk
  rw [setAverage_eq']
  change ENNReal.ofReal |∫ x, a x ∂μ| ≤ eLpNorm f p μ * eLpNorm g p μ * eLpNorm k r μ
  calc
    _ ≤ eLpNorm (fun x => f x * g x * k x) 1 μ := abs_integral_le_eLpNorm_one hprod ha
    _ ≤ eLpNorm (fun x => f x * g x) t μ * eLpNorm k r μ :=
      eLpNorm_mul_le (p := t) (q := r) zero_lt_one
    _ ≤ _ := mul_le_mul' (eLpNorm_mul_le (p := p) (q := p) ht) le_rfl

/-- Section 12, the volume fraction supplied by the changed-set indicator
in normalized Hölder. The set may include the boundary of the cube. -/
theorem avgLpNorm_indicator_le_volume_fraction (d : ℕ) (hd : 3 ≤ d)
    {Q F : Set (Vec d)} (hF : MeasurableSet F)
    (hQ₀ : volume Q ≠ 0) (hQtop : volume Q ≠ ⊤) (hFtop : volume F ≠ ⊤) :
    avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) Q
      (F.indicator fun _ => (1 : ℝ)) ≤
      ENNReal.ofReal ((volume.real F / volume.real Q) ^ (1 - 1 / (2 * (d : ℝ)))) := by
  let μ := (volume Q)⁻¹ • volumeOn Q
  let t : ℝ≥0∞ := (2 * d : ℕ)
  let r : ℝ≥0∞ := t / ((2 * d - 1 : ℕ) : ℝ≥0∞)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith only [hd']
  have hrR : 0 < 2 * (d : ℝ) / (2 * (d : ℝ) - 1) :=
    div_pos (by positivity) (by linarith only [hd'])
  have hr : r = ENNReal.ofReal (2 * (d : ℝ) / (2 * (d : ℝ) - 1)) := dim_exponent_eq d hd
  have hexp : 1 / r.toReal = 1 - 1 / (2 * (d : ℝ)) := by
    rw [hr, ENNReal.toReal_ofReal hrR.le]
    field_simp [hd₀.ne']
  have hE : 0 ≤ 1 - 1 / (2 * (d : ℝ)) := by rw [← hexp]; positivity
  have hμ : μ F ≤ volume F / volume Q := by
    change ((volume Q)⁻¹ • volumeOn Q) F ≤ _
    rw [Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm (volume Q)⁻¹]
    exact mul_le_mul' (Measure.restrict_le_self F) le_rfl
  have hvol : ENNReal.ofReal (volume.real F / volume.real Q) = volume F / volume Q := by
    simp only [measureReal_def]
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hQ₀ hQtop),
      ENNReal.ofReal_toReal hFtop, ENNReal.ofReal_toReal hQtop]
  change eLpNorm _ r μ ≤ _
  rw [eLpNorm_indicator_const hF.nullMeasurableSet (by rw [hr]; exact (ENNReal.ofReal_pos.2 hrR).ne')
    (by rw [hr]; exact ENNReal.ofReal_ne_top), hexp, ← ofReal_norm, norm_one, ENNReal.ofReal_one,
    one_mul, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hE, hvol]
  exact ENNReal.rpow_le_rpow hμ hE

end IsotropicDrift.Foundations.GaugeSens
