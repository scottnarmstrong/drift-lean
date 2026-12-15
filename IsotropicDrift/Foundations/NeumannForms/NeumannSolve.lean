/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.FluxProjection
public import IsotropicDrift.Foundations.NeumannForms.CenteredSobolevScale
import IsotropicDrift.Foundations.Poincare.ScalarFlux
import PDEFoundation.Sobolev.W1p.EuclideanGradient
import PDEFoundation.PDE.DirichletGradientConvergence

/-!
# The mean-zero Neumann solve

Section 8 (`p.clearing`, tools): for mean-zero `F ∈ L^s(S)` on a ball or round shell `S` of size `b`,
`s > 1`, `2 ≤ q < ∞`, `1/s - 1/q ≤ 1/d`, the weak Neumann problem `∫ ∇w · ∇v = ∫ F v`
(`v ∈ H¹(S)`) has a mean-zero solution `w`, and every solution has `‖∇w‖_{𝕃^q} ≤ C b ‖F‖_{𝕃^s}`.
Hahn–Banach (`Poincare.exists_flux_of_centered_sobolev`) turns the centered Sobolev–Poincaré estimate
for `W^{1,q'}` into a field `Y ∈ L^q` with `∫ F v = ∫ Y · ∇v` and the weak Neumann projection of `Y`
(`FluxBound`) is then bounded on `L^q`.
-/

@[expose] public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.NeumannForms

open IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {U : Set (Vec d)}

/-- The mean-zero Neumann solve on `U` from `𝕃^s` to `𝕃^q` gradients with constant `K`. -/
def NeumannSolve (U : Set (Vec d)) (s q K : ℝ) : Prop :=
  ∀ (F : Vec d → ℝ), MemLp F (ENNReal.ofReal s) (volumeOn U) → MeanZeroOn U F →
    (∃ w : H1Function U, MeanZeroOn U w ∧
      ∀ v : H1Function U, (∫ x in U, vecDot (w.grad x) (v.grad x)) = ∫ x in U, F x * v x) ∧
    ∀ w : H1Function U,
      (∀ v : H1Function U, (∫ x in U, vecDot (w.grad x) (v.grad x)) = ∫ x in U, F x * v x) →
      ∃ _ : GradMemLpOn U (ENNReal.ofReal q) w.grad,
        euclideanFieldELpMeanNormOn U (ENNReal.ofReal q) w.grad ≤
          ENNReal.ofReal K * eLpMeanNormOn U (ENNReal.ofReal s) F

private theorem one_div_toReal_ofReal {x : ℝ} (hx : 0 < x) :
    (1 / ENNReal.ofReal x).toReal = 1 / x := by
  rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hx.le, one_div]

/-- The powers of the volume cancel. -/
private theorem volume_power_cancel {V : ℝ≥0∞} (h0 : V ≠ 0) (hT : V ≠ ∞) (K : ℝ≥0∞) {a b c e : ℝ}
    (h : -a + b - c + e = 0) : V⁻¹ ^ a * (V ^ b * K * V⁻¹ ^ c) * V ^ e = K := by
  have h1 : V⁻¹ ^ a = V ^ (-a) := by rw [ENNReal.rpow_neg, ENNReal.inv_rpow]
  have h2 : V⁻¹ ^ c = V ^ (-c) := by rw [ENNReal.rpow_neg, ENNReal.inv_rpow]
  rw [h1, h2]
  calc V ^ (-a) * (V ^ b * K * V ^ (-c)) * V ^ e
      = V ^ (-a) * V ^ b * V ^ (-c) * V ^ e * K := by ring
    _ = V ^ (-a + b + -c + e) * K := by
      rw [ENNReal.rpow_add _ _ h0 hT, ENNReal.rpow_add _ _ h0 hT, ENNReal.rpow_add _ _ h0 hT]
    _ = K := by
      have : -a + b + -c + e = 0 := by linarith
      rw [this, ENNReal.rpow_zero, one_mul]

theorem NeumannSolve.of_centered (hpos : 0 < volume U) (hfin : volume U < ∞) {s q : ℝ}
    (hs : 1 < s) (hq : 2 ≤ q) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hCS : CenteredSobolev U (ENNReal.ofReal (q / (q - 1))) (ENNReal.ofReal (s / (s - 1))) K)
    {CP : ℝ} (hCP : 0 ≤ CP) (hP : FluxBound U q CP)
    (hex : ∀ G : Vec d → Vec d, GradMemLpOn U 2 G →
      ∃ v : H1Function U, MeanZeroOn U v ∧ IsWeakSolution v 0 G) :
    NeumannSolve U s q (CP * K.toReal) := by
  intro F hF hF0
  have : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin.ne
  have hq1 : 1 < q := by linarith
  have ht0 : 0 < s / (s - 1) := div_pos (by linarith) (by linarith)
  have hr0 : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
  have hha : s.HolderConjugate (s / (s - 1)) := Real.HolderConjugate.conjExponent hs
  have hV0 : volume U ≠ 0 := hpos.ne'
  have hVT : volume U ≠ ∞ := hfin.ne
  let Craw : ℝ≥0∞ := volume U ^ (1 / (s / (s - 1))) * K * (volume U)⁻¹ ^ (1 / (q / (q - 1)))
  have hCraw : Craw ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ hK) ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hVT
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.inv_ne_top.mpr hV0)
  have hP' : ∀ u : W1pFunction U (ENNReal.ofReal (q / (q - 1))), ∃ c : ℝ,
      eLpNormOn U (ENNReal.ofReal (s / (s - 1))) (fun x => u x - c) ≤
        Craw * euclideanFieldELpNormOn U (ENNReal.ofReal (q / (q - 1))) u.grad := by
    intro u
    obtain ⟨c, hc⟩ := hCS u
    refine ⟨c, ?_⟩
    rw [eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hpos hfin,
      euclideanFieldELpNormOn_eq_volume_rpow_mul hpos hfin, one_div_toReal_ofReal ht0,
      one_div_toReal_ofReal hr0]
    have hc : (volume U)⁻¹ ^ (1 / (q / (q - 1))) * (volume U) ^ (1 / (q / (q - 1))) = 1 := by
      rw [ENNReal.inv_rpow]
      exact ENNReal.inv_mul_cancel (ENNReal.rpow_pos hpos hVT).ne'
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hVT)
    calc _ ≤ (volume U) ^ (1 / (s / (s - 1))) *
          (K * euclideanFieldELpMeanNormOn U (ENNReal.ofReal (q / (q - 1))) u.grad) := by gcongr
      _ = Craw * ((volume U) ^ (1 / (q / (q - 1))) *
          euclideanFieldELpMeanNormOn U (ENNReal.ofReal (q / (q - 1))) u.grad) := by
        simp only [Craw]
        calc _ = (volume U) ^ (1 / (s / (s - 1))) * K *
              ((volume U)⁻¹ ^ (1 / (q / (q - 1))) * (volume U) ^ (1 / (q / (q - 1)))) *
              euclideanFieldELpMeanNormOn U (ENNReal.ofReal (q / (q - 1))) u.grad := by
              rw [hc, mul_one]; ring
          _ = _ := by ring
  obtain ⟨Y, hY, hYn, hYe⟩ := Poincare.exists_flux_of_centered_sobolev hfin hq1 hha hCraw hP'
    hF hF0
  have hr2 : ENNReal.ofReal (q / (q - 1)) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hq
  have hY2 : GradMemLpOn U 2 Y := fun i => (hY i).mono_exponent hq2
  have hYsol : ∀ v : H1Function U,
      (∫ x in U, vecDot (Y x) (v.grad x)) = ∫ x in U, F x * v x := fun v => by
    let u : W1pFunction U (ENNReal.ofReal (q / (q - 1))) :=
      ⟨v.toFun, v.grad, v.memL2.mono_exponent hr2, fun i => (v.gradMemL2 i).mono_exponent hr2,
        v.toW1pFunction.hasWeakGradient⟩
    exact hYe u
  have hweak : ∀ w : H1Function U,
      (∀ v : H1Function U, (∫ x in U, vecDot (w.grad x) (v.grad x)) = ∫ x in U, F x * v x) →
      IsWeakSolution w 0 Y := fun w hw =>
    ⟨MemLp.zero, hY2, fun v => by
      simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add]
      rw [hw v, hYsol v]⟩
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨v₀, hv₀m, hv₀⟩ := hex Y hY2
    refine ⟨v₀, hv₀m, fun v => ?_⟩
    have := hv₀.2.2 v
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add] at this
    rw [this, hYsol v]
  · obtain ⟨hG, hb⟩ := hP w (hweak w hw) hY
    refine ⟨hG, ?_⟩
    rw [GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm, GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm]
      at hb
    have hGw : euclideanFieldELpNormOn U (ENNReal.ofReal q) w.grad ≠ ∞ :=
      hG.memLp_vecEuclideanNorm.eLpNorm_ne_top
    have hGY : euclideanFieldELpNormOn U (ENNReal.ofReal q) Y ≠ ∞ :=
      hY.memLp_vecEuclideanNorm.eLpNorm_ne_top
    have hraw : euclideanFieldELpNormOn U (ENNReal.ofReal q) w.grad ≤
        ENNReal.ofReal CP * euclideanFieldELpNormOn U (ENNReal.ofReal q) Y := by
      rw [← ENNReal.ofReal_toReal hGw, ← ENNReal.ofReal_toReal hGY,
        ← ENNReal.ofReal_mul hCP]
      exact ENNReal.ofReal_le_ofReal hb
    have hcancel : (volume U)⁻¹ ^ (1 / q) * (volume U ^ (1 / (s / (s - 1))) * K *
        (volume U)⁻¹ ^ (1 / (q / (q - 1)))) * (volume U) ^ (1 / s) = K :=
      volume_power_cancel hV0 hVT K (by field_simp; ring)
    rw [euclideanFieldELpMeanNormOn_eq_volume_inv_rpow_mul hfin, one_div_toReal_ofReal (by linarith),
      ENNReal.ofReal_mul hCP, ENNReal.ofReal_toReal hK]
    have hF' : eLpNormOn U (ENNReal.ofReal s) F =
        (volume U) ^ (1 / s) * eLpMeanNormOn U (ENNReal.ofReal s) F := by
      rw [eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hpos hfin, one_div_toReal_ofReal (by linarith)]
    calc _ ≤ (volume U)⁻¹ ^ (1 / q) * (ENNReal.ofReal CP *
          (Craw * ((volume U) ^ (1 / s) * eLpMeanNormOn U (ENNReal.ofReal s) F))) := by
          rw [← hF']
          gcongr
          exact hraw.trans (by gcongr)
      _ = ENNReal.ofReal CP * ((volume U)⁻¹ ^ (1 / q) * (volume U ^ (1 / (s / (s - 1))) * K *
        (volume U)⁻¹ ^ (1 / (q / (q - 1)))) * (volume U) ^ (1 / s)) *
          eLpMeanNormOn U (ENNReal.ofReal s) F := by simp only [Craw]; ring
      _ = _ := by rw [hcancel]

end IsotropicDrift.Foundations.NeumannForms
