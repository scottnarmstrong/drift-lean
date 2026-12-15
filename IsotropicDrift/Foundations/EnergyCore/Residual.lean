/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
import IsotropicDrift.Foundations.Params.Exponents
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# The residual term of the next-stage excess estimate

The paper, Section 12. The scalar (L^d) norms in this
estimate are taken with restricted Lebesgue measure.
-/

public section

open PDE Set MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.EnergyCore

variable {d : ℕ}

private theorem vecNorm_sub_le (u v : Vec d) :
    vecEuclideanNorm (u - v) ≤ vecEuclideanNorm u + vecEuclideanNorm v := by
  rw [sub_eq_add_neg, ← vecEuclideanNorm_neg v]
  exact vecEuclideanNorm_add_le _ _

private theorem residual_pointwise {χ ρ A : ℝ} {e₀ e₁ b G : Vec d}
    (hχlo : 1 / 4 ≤ χ) (hχhi : χ ≤ 4) (hρ : 0 ≤ ρ) (hρhi : ρ ≤ A)
    (hG : G = e₁ - χ • e₀ - (χ * ρ) • b) :
    vecEuclideanNorm G ≤ 4 * (vecEuclideanNorm e₀ + vecEuclideanNorm e₁ + A * vecEuclideanNorm b) ∧
    vecEuclideanNorm G / χ ≤
      4 * (vecEuclideanNorm e₀ + vecEuclideanNorm e₁ + A * vecEuclideanNorm b) := by
  have hχ : 0 < χ := by linarith only [hχlo]
  have he₀ := vecEuclideanNorm_nonneg e₀
  have he₁ := vecEuclideanNorm_nonneg e₁
  have hb := vecEuclideanNorm_nonneg b
  have hρb := mul_le_mul_of_nonneg_right hρhi hb
  have hAnd : vecEuclideanNorm G ≤
      vecEuclideanNorm e₁ + χ * vecEuclideanNorm e₀ + (χ * ρ) * vecEuclideanNorm b := by
    rw [hG]
    refine (vecNorm_sub_le (e₁ - χ • e₀) ((χ * ρ) • b)).trans
      ((add_le_add (vecNorm_sub_le e₁ (χ • e₀)) le_rfl).trans_eq ?_)
    rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_pos hχ,
      abs_of_nonneg (mul_nonneg hχ.le hρ)]
  have h₁ := mul_le_mul_of_nonneg_right hχhi he₀
  have h₂ := mul_le_mul_of_nonneg_left hρb hχ.le
  have h₃ := mul_le_mul_of_nonneg_right hχhi (mul_nonneg (hρ.trans hρhi) hb)
  constructor
  · rw [mul_assoc] at hAnd
    linarith only [hAnd, h₁, h₂, h₃, he₁]
  · apply (div_le_iff₀ hχ).2
    have h4 : 1 ≤ 4 * χ := by linarith only [hχlo]
    have h5 := mul_le_mul_of_nonneg_right h4 he₁
    have h6 := mul_le_mul_of_nonneg_left hρb hχ.le
    have h7 := mul_nonneg hχ.le he₀
    have h8 := mul_nonneg hχ.le (mul_nonneg (hρ.trans hρhi) hb)
    rw [mul_assoc] at hAnd
    rw [mul_comm _ χ, ← mul_assoc, mul_add, mul_add]
    linarith only [hAnd, h5, h6, h7, h8]

private theorem residual_norm_le {μ : Measure (Vec d)} {A : ℝ} (hA : 0 ≤ A) (hd : 1 ≤ d)
    {f : Vec d → ℝ} {e₀ e₁ b : Vec d → Vec d} (hf : AEStronglyMeasurable f μ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤
      4 * (vecEuclideanNorm (e₀ x) + vecEuclideanNorm (e₁ x) + A * vecEuclideanNorm (b x))) :
    eLpNorm f (d : ℕ) μ ≤ 4 * (eLpNorm (fun x => vecEuclideanNorm (e₀ x)) (d : ℕ) μ +
      eLpNorm (fun x => vecEuclideanNorm (e₁ x)) (d : ℕ) μ +
      ENNReal.ofReal A * eLpNorm (fun x => vecEuclideanNorm (b x)) (d : ℕ) μ) := by
  let f₀ := fun x => vecEuclideanNorm (e₀ x)
  let f₁ := fun x => vecEuclideanNorm (e₁ x)
  let fb := fun x => vecEuclideanNorm (b x)
  have hp : 1 ≤ (d : ℝ≥0∞) := by exact_mod_cast hd
  calc
    _ ≤ eLpNorm ((4 : ℝ) • (f₀ + f₁ + A • fb)) (d : ℕ) μ :=
      eLpNorm_mono_ae_real hf hbound
    _ = 4 * eLpNorm (f₀ + f₁ + A • fb) (d : ℕ) μ := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    _ ≤ 4 * (eLpNorm (f₀ + f₁) (d : ℕ) μ + eLpNorm (A • fb) (d : ℕ) μ) :=
      mul_le_mul_right (eLpNorm_add_le hp) _
    _ ≤ _ := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hA]
      exact mul_le_mul_right (add_le_add (eLpNorm_add_le (f := f₀) (g := f₁) (μ := μ) hp) le_rfl) _

private theorem gaugeResidual_of_weighted_drift {D₀ Q : Set (Vec d)} (hD : MeasurableSet D₀) (hDQ : D₀ ⊆ Q)
    (hd : 3 ≤ d) {χ ρ : Vec d → ℝ} {e₀ e₁ b G : Vec d → Vec d} {A E : ℝ} (hA : 0 < A)
    (hdata : ∀ᵐ x ∂volume.restrict D₀, 1 / 4 ≤ χ x ∧ χ x ≤ 4 ∧ 0 ≤ ρ x ∧ ρ x ≤ A ∧
      G x = e₁ x - χ x • e₀ x - (χ x * ρ x) • b x)
    (hG : AEStronglyMeasurable (fun x => vecEuclideanNorm (G x)) (volume.restrict D₀))
    (hGχ : AEStronglyMeasurable (fun x => vecEuclideanNorm (G x) / χ x) (volume.restrict D₀))
    (hnew : eLpNorm (fun x => vecEuclideanNorm (e₁ x)) (d : ℕ) (volume.restrict D₀) ≤
      ENNReal.ofReal E)
    (hdrift : ENNReal.ofReal A * eLpNorm (fun x => vecEuclideanNorm (b x)) (d : ℕ)
      (volume.restrict D₀) ≤ ENNReal.ofReal E) :
    ENNReal.ofReal ((1 / 4 * A⁻¹)⁻¹) *
      (eLpNorm (fun x => vecEuclideanNorm (G x)) (d : ℕ) (volume.restrict D₀) +
        eLpNorm (fun x => vecEuclideanNorm (G x) / χ x) (d : ℕ) (volume.restrict D₀)) ≤
      ENNReal.ofReal (80 * A) *
        (eLpNorm (D₀.indicator fun x => vecEuclideanNorm (e₀ x)) (d : ℕ) (volume.restrict Q) +
          ENNReal.ofReal E) := by
  let μ := volume.restrict D₀
  let N₀ := eLpNorm (fun x => vecEuclideanNorm (e₀ x)) (d : ℕ) μ
  let N₁ := eLpNorm (fun x => vecEuclideanNorm (e₁ x)) (d : ℕ) μ
  let Nb := eLpNorm (fun x => vecEuclideanNorm (b x)) (d : ℕ) μ
  let E' := ENNReal.ofReal E
  have hb (x : Vec d) (hx : 1 / 4 ≤ χ x ∧ χ x ≤ 4 ∧ 0 ≤ ρ x ∧ ρ x ≤ A ∧
        G x = e₁ x - χ x • e₀ x - (χ x * ρ x) • b x) :=
    residual_pointwise hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
  have h1 := residual_norm_le hA.le (show 1 ≤ d by omega) hG
    (hdata.mono fun x hx => by
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact (hb x hx).1)
  have h2 := residual_norm_le hA.le (show 1 ≤ d by omega) hGχ
    (hdata.mono fun x hx => by
      rw [Real.norm_of_nonneg (div_nonneg (vecEuclideanNorm_nonneg _) (by linarith only [hx.1]))]
      exact (hb x hx).2)
  have hN₀ : eLpNorm (D₀.indicator fun x => vecEuclideanNorm (e₀ x)) (d : ℕ) (volume.restrict Q) = N₀ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hD, Measure.restrict_restrict hD,
      inter_eq_left.mpr hDQ]
  have hscale : ENNReal.ofReal ((1 / 4 * A⁻¹)⁻¹) = 4 * ENNReal.ofReal A := by
    rw [show (1 / 4 * A⁻¹)⁻¹ = 4 * A by field_simp, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [hN₀, hscale]
  calc
    _ ≤ (4 * ENNReal.ofReal A) * (4 * (N₀ + N₁ + ENNReal.ofReal A * Nb) +
        4 * (N₀ + N₁ + ENNReal.ofReal A * Nb)) := mul_le_mul_right (add_le_add h1 h2) _
    _ ≤ (4 * ENNReal.ofReal A) * (4 * (N₀ + E' + E') + 4 * (N₀ + E' + E')) := by
      have hs : N₀ + N₁ + ENNReal.ofReal A * Nb ≤ N₀ + E' + E' :=
        add_le_add (add_le_add le_rfl hnew) hdrift
      have h := mul_le_mul_right hs (4 : ℝ≥0∞)
      exact mul_le_mul_right (add_le_add h h) _
    _ ≤ (80 * ENNReal.ofReal A) * (N₀ + E') := by
      have h : N₀ + E' + E' ≤ 2 * (N₀ + E') := by
        rw [two_mul]
        exact add_le_add le_rfl (show E' ≤ N₀ + E' from le_add_self)
      calc
        _ ≤ (4 * ENNReal.ofReal A) * (4 * (2 * (N₀ + E')) + 4 * (2 * (N₀ + E'))) :=
          mul_le_mul_right (add_le_add (mul_le_mul_right h _) (mul_le_mul_right h _)) _
        _ = (64 * ENNReal.ofReal A) * (N₀ + E') := by ring
        _ ≤ _ := mul_le_mul_left (mul_le_mul_left (by norm_num) _) _
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

private theorem drift_payment {r L τ δ : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ τ) (hδ : δ ≤ τ)
    (hbase : 60 ≤ r ^ (τ / 2)) (hL : 0 < L) (hLmax : L ≤ 3 * r ^ (τ / 2)) :
    r ^ δ * r ^ (-(15 * τ)) ≤ (r ^ (-τ) / 10 ^ 4) * L ^ (-(5 / 4 : ℝ)) := by
  have hr0 := zero_lt_one.trans_le hr
  have hpow : (10 ^ 6 : ℝ) ≤ r ^ (12 * τ) := by
    have h : (10 ^ 6 : ℝ) ≤ (60 : ℝ) ^ (24 : ℕ) := by norm_num
    refine h.trans ((pow_le_pow_left₀ (by norm_num) hbase 24).trans_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    ring
  have h₁ : r ^ δ * r ^ (-(15 * τ)) ≤ r ^ (-2 * τ) / 10 ^ 6 := by
    rw [← Real.rpow_add hr0]
    calc
      _ ≤ r ^ (-2 * τ - 12 * τ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hδ])
      _ = r ^ (-2 * τ) / r ^ (12 * τ) := Real.rpow_sub hr0 _ _
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hpow
  have h₃ : (3 : ℝ) ^ (-(5 / 4 : ℝ)) ≥ 1 / 100 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    rw [← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (5 / 4 : ℝ) ≤ 2 by norm_num)).trans ?_
    rw [Real.rpow_two]
    norm_num
  have h₂ : r ^ (-2 * τ) / 10 ^ 6 ≤ (r ^ (-τ) / 10 ^ 4) * L ^ (-(5 / 4 : ℝ)) := by
    calc
      _ ≤ r ^ (-τ - τ / 2 * (5 / 4)) / 10 ^ 6 :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr (by linarith only [ht])) (by norm_num)
      _ = (r ^ (-τ) / 10 ^ 4) * (1 / 100 * ((r ^ (τ / 2)) ^ (-(5 / 4 : ℝ)))) := by
        rw [show -τ - τ / 2 * (5 / 4) = -τ + (τ / 2) * (-(5 / 4)) by ring,
          Real.rpow_add hr0, Real.rpow_mul hr0.le]
        ring
      _ ≤ (r ^ (-τ) / 10 ^ 4) * ((3 * r ^ (τ / 2)) ^ (-(5 / 4 : ℝ))) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ (by positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hL hLmax (by norm_num)) (by positivity)
  exact h₁.trans h₂

open IsotropicDrift.Construction in
/-- The residual payment `e.en.G` (Section 12). The norm of the drift increment
is bounded by `r^(-15τ)` as in the paper. All the norms in the conclusion are ordinary
`L^d` norms. The constants 4 in the floor and 80 in the payment are those of the source. -/
theorem gaugeResidual_norm_le {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (n : ℕ) (hd : 3 ≤ d)
    (hbase : 60 ≤ S.r n ^ (K.tau α / 2))
    (hL : S.bigL n ≤ 3 * S.r n ^ (K.tau α / 2))
    {Q D₀ : Set (Vec d)} (hD : MeasurableSet D₀) (hDQ : D₀ ⊆ Q)
    {χ ρ : Vec d → ℝ} {e₀ e₁ b G : Vec d → Vec d}
    (hdata : ∀ᵐ x ∂volume.restrict D₀, 1 / 4 ≤ χ x ∧ χ x ≤ 4 ∧ 0 ≤ ρ x ∧
      ρ x ≤ S.r n ^ K.delta1 α ∧ G x = e₁ x - χ x • e₀ x - (χ x * ρ x) • b x)
    (hG : AEStronglyMeasurable (fun x => vecEuclideanNorm (G x)) (volume.restrict D₀))
    (hGχ : AEStronglyMeasurable (fun x => vecEuclideanNorm (G x) / χ x) (volume.restrict D₀))
    (hnew : eLpNorm (fun x => vecEuclideanNorm (e₁ x)) (d : ℕ) (volume.restrict D₀) ≤
      ENNReal.ofReal (S.eps n * S.bigL n ^ (-(5 / 4 : ℝ))))
    (hdrift : eLpNorm (fun x => vecEuclideanNorm (b x)) (d : ℕ) (volume.restrict Q) ≤
      ENNReal.ofReal (S.r n ^ (-(15 * K.tau α)))) :
    ENNReal.ofReal ((1 / 4 * S.r n ^ (-K.delta1 α))⁻¹) *
      (eLpNorm (fun x => vecEuclideanNorm (G x)) (d : ℕ) (volume.restrict D₀) +
        eLpNorm (fun x => vecEuclideanNorm (G x) / χ x) (d : ℕ) (volume.restrict D₀)) ≤
      ENNReal.ofReal (80 * S.r n ^ K.delta1 α) *
        (eLpNorm (D₀.indicator fun x => vecEuclideanNorm (e₀ x)) (d : ℕ) (volume.restrict Q) +
          ENNReal.ofReal (S.eps n * S.bigL n ^ (-(5 / 4 : ℝ)))) := by
  have hr : 1 ≤ S.r n := one_le_pow₀ (by norm_num)
  have hr0 := zero_lt_one.trans_le hr
  have ht := K.tau_pos S.one_lt_alpha
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ : K.delta1 α ≤ K.tau α := by
    rw [K.delta1_eq]
    exact div_le_self ht.le (by linarith only [hd'])
  rw [Real.rpow_neg hr0.le]
  refine gaugeResidual_of_weighted_drift hD hDQ hd (Real.rpow_pos_of_pos hr0 _) hdata hG hGχ hnew ?_
  have h := (eLpNorm_mono_measure (fun x => vecEuclideanNorm (b x))
    (Measure.restrict_mono hDQ le_rfl)).trans hdrift
  refine (mul_le_mul_right h _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (drift_payment hr ht.le hδ hbase (div_pos (by unfold ScaleParameters.r; positivity) hr0) hL)

end IsotropicDrift.Foundations.EnergyCore

end
