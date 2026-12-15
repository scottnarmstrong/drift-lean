/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PoincareForms.Domains
public import IsotropicDrift.Foundations.Poincare.RoundAnnulus
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Foundations.Poincare.AnnulusCover
import IsotropicDrift.Foundations.Poincare.ConnectedW1p
import IsotropicDrift.Foundations.Scaling.Affine
import PDEFoundation.Geometry.EuclideanBall
import PDEFoundation.Sobolev.W1p.LinearChangeAffine

/-! # Poincaré and Sobolev–Poincaré on round shells

For the shell `{r < |x - z| < q r}` with a fixed ratio `q > 1`, with constants
independent of centre and scale, in underlined norms
(Section 8: ratios `1.60/1.10`, `2`, `9/7`,
`3.58/3.30`, exponents `2`, `4d`, `(4d)'`).

Wraps `Foundations.Poincare.exists_sobolev_poincare_w1p_of_segment_cover` on the
segment cover `Foundations.exists_segment_cover_roundAnnulus`, rescaled
with `Foundations.Scaling.affineW1p`.
-/

public section

namespace IsotropicDrift.Foundations.PoincareForms

open PDE MeasureTheory Set
open scoped ENNReal
open IsotropicDrift.Foundations (roundAnnulus)

variable {d : ℕ}

/-- Replacing a constant by the mean costs at most a factor two. -/
theorem eLpNorm_sub_integral_le_two_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) {f : X → ℝ} (hf : Integrable f μ)
    (c : ℝ) :
    eLpNorm (fun x => f x - ∫ y, f y ∂μ) p μ ≤ 2 * eLpNorm (fun x => f x - c) p μ := by
  have hfc : AEStronglyMeasurable (fun x => f x - c) μ :=
    hf.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hmean : ‖(∫ y, f y ∂μ) - c‖ₑ ≤ eLpNorm (fun x => f x - c) p μ := by
    have h1 : (∫ y, f y ∂μ) - c = ∫ y, (f y - c) ∂μ := by
      rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [h1]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hfc]
    exact eLpNorm_le_eLpNorm_of_exponent_le hp
  have hsplit : (fun x => f x - ∫ y, f y ∂μ) =
      (fun x => f x - c) - fun _ : X => (∫ y, f y ∂μ) - c := by
    funext x
    simp only [Pi.sub_apply]
    ring
  have hconst : eLpNorm (fun _ : X => (∫ y, f y ∂μ) - c) p μ = ‖(∫ y, f y ∂μ) - c‖ₑ := by
    rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero μ), measure_univ,
      ENNReal.one_rpow, mul_one]
  rw [hsplit, two_mul]
  refine (eLpNorm_sub_le hp).trans (add_le_add le_rfl ?_)
  exact hconst.le.trans hmean

/-- On a set of positive finite volume, an estimate for the distance to some
constant gives the estimate for the distance to the mean, in underlined norms. -/
theorem avgLpNorm_sub_integralAverage_le_two_mul {U : Set (Vec d)} (hpos : 0 < volume U)
    (htop : volume U < ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : Vec d → ℝ}
    (hf : IntegrableOn f U) (c : ℝ) :
    avgLpNorm p U (fun x => f x - integralAverage U f) ≤
      2 * avgLpNorm p U (fun x => f x - c) := by
  have : IsProbabilityMeasure ((volume U)⁻¹ • volume.restrict U) :=
    isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hpos htop
  have hf' : Integrable f ((volume U)⁻¹ • volume.restrict U) :=
    hf.integrable.smul_measure (ENNReal.inv_ne_top.mpr hpos.ne')
  have hmean : integralAverage U f = ∫ y, f y ∂((volume U)⁻¹ • volume.restrict U) := by
    rw [integral_smul_measure, integralAverage, ENNReal.toReal_inv, smul_eq_mul]
  rw [hmean]
  exact eLpNorm_sub_integral_le_two_mul hp hf' c

theorem isOpen_shell (z : Vec d) (r R : ℝ) : IsOpen (roundAnnulus z r R) :=
  Foundations.isOpen_roundAnnulus z r R

/-- The estimate on the shell of inner radius one centred at the origin. -/
private theorem exists_sobolevPoincare_unitShell (hd : 2 ≤ d) {q s t : ℝ} (hq : 1 < q)
    (hs : 1 < s) (hsd : s < d) (ht : 1 ≤ t) (hts : t ≤ sobolevConjugate d s) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ u : W1pFunction (roundAnnulus (0 : Vec d) 1 q) (ENNReal.ofReal s),
        avgLpNorm (ENNReal.ofReal t) (roundAnnulus (0 : Vec d) 1 q)
            (fun x => u x - integralAverage (roundAnnulus (0 : Vec d) 1 q) u) ≤
          C * avgLpNorm (ENNReal.ofReal s) (roundAnnulus (0 : Vec d) 1 q)
            (fun x => vecEuclideanNorm (u.grad x)) := by
  set W := roundAnnulus (0 : Vec d) 1 q with hWdef
  have hW : IsOpen W := isOpen_shell _ _ _
  have hq0 : 0 ≤ q := zero_le_one.trans hq.le
  have hWpos : 0 < volume W := Foundations.volume_roundAnnulus_pos (by omega) 0 zero_le_one hq
  have hWfin : volume W < ∞ := Foundations.volume_roundAnnulus_lt_top 0 1 hq0
  obtain ⟨ι, _, A, B, hcover, hA, hB, hseg⟩ :=
    Foundations.exists_segment_cover_roundAnnulus (d := d) one_pos hq
  have hBdata (i : ι) : MeasurableSet (B i) ∧ 0 < volume (B i) ∧ B i ⊆ W := by
    obtain ⟨c, e, he, hBe, hBW⟩ := hB i
    refine ⟨?_, ?_, hBW⟩
    · rw [hBe]
      exact (isOpen_euclideanBall c e).measurableSet
    · rw [hBe]
      exact volume_euclideanBall_pos' c he
  have hdiam : ∀ x ∈ W, ∀ b ∈ W, vecEuclideanNorm (b - x) ≤ 2 * q := by
    intro x hx b hb
    have hsub : W ⊆ euclideanBall (0 : Vec d) q := fun y hy => hy.1
    exact hasEuclideanDiameterLE_euclideanBall (0 : Vec d) (zero_lt_one.trans hq)
      (hsub hb) (hsub hx)
  obtain ⟨C, hC, h⟩ := Poincare.exists_sobolev_poincare_w1p_of_segment_cover hd hs hsd hW
    (Foundations.isPreconnected_roundAnnulus_zero hd one_pos hq) hWpos hWfin A B hcover
    (fun i => (hA i).1) (fun i => (hA i).2) (fun i => (hBdata i).1) (fun i => (hBdata i).2.1)
    (fun i => (hBdata i).2.2) hseg (D := 2 * q) (by positivity) hdiam
  set s' := ENNReal.ofReal (sobolevConjugate d s) with hs'
  set σ := ENNReal.ofReal s with hσ
  let a := (volume W)⁻¹ ^ (1 / s').toReal
  let b := (volume W)⁻¹ ^ (1 / σ).toReal
  have hinv0 : (volume W)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hWfin.ne
  have hinvt : (volume W)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hWpos.ne'
  have ha : a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hinvt
  have hb0 : b ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hinv0) hinvt).ne'
  have hbt : b ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hinvt
  refine ⟨2 * (a * C * b⁻¹), ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ha hC) (ENNReal.inv_ne_top.mpr hb0)),
    fun u => ?_⟩
  obtain ⟨c, hc⟩ := h u
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWfin.ne
  have hσ1 : 1 ≤ σ := ENNReal.one_le_ofReal.mpr hs.le
  have hui : IntegrableOn u.toFun W := u.memLp.integrable hσ1
  have h1 : avgLpNorm s' W (fun x => u x - c) ≤
      (a * C * b⁻¹) * avgLpNorm σ W (fun x => vecEuclideanNorm (u.grad x)) := by
    rw [avgLpNorm_eq_mul_eLpNorm s' hWfin.ne, avgLpNorm_eq_mul_eLpNorm σ hWfin.ne]
    change a * _ ≤ (a * C * b⁻¹) * (b * _)
    rw [show (a * C * b⁻¹) * (b * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) σ
        (volume.restrict W)) = a * (C * eLpNorm (fun x => vecEuclideanNorm (u.grad x)) σ
        (volume.restrict W)) * (b⁻¹ * b) by ring,
      ENNReal.inv_mul_cancel hb0 hbt, mul_one]
    exact mul_le_mul_right hc a
  have ht1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := ENNReal.one_le_ofReal.mpr ht
  have hmono := avgLpNorm_mono_exponent (ENNReal.ofReal_le_ofReal hts) hWpos hWfin
    (fun x => u x - c)
  refine (avgLpNorm_sub_integralAverage_le_two_mul hWpos hWfin ht1 hui c).trans ?_
  rw [mul_assoc 2]
  exact mul_le_mul_right (hmono.trans h1) 2

/-- Sobolev–Poincaré on round shells of a fixed ratio: for `1 < s < d` and every
`1 ≤ t ≤ s*`, `‖u - (u)_S‖_{L̲^t(S)} ≤ C r ‖∇u‖_{L̲^s(S)}` with `C = C(d,q,s,t)`. -/
theorem exists_sobolevPoincare_shell (hd : 2 ≤ d) {q s t : ℝ} (hq : 1 < q)
    (hs : 1 < s) (hsd : s < d) (ht : 1 ≤ t) (hts : t ≤ sobolevConjugate d s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ u : W1pFunction (roundAnnulus z r (q * r)) (ENNReal.ofReal s),
        avgLpNorm (ENNReal.ofReal t) (roundAnnulus z r (q * r))
            (fun x => u x - integralAverage (roundAnnulus z r (q * r)) u) ≤
          ENNReal.ofReal (C * r) *
            avgLpNorm (ENNReal.ofReal s) (roundAnnulus z r (q * r))
              (fun x => vecEuclideanNorm (u.grad x)) := by
  obtain ⟨C, hC, h⟩ := exists_sobolevPoincare_unitShell hd hq hs hsd ht hts
  refine ⟨C.toReal + 1, by positivity, fun z r hr u => ?_⟩
  set U := roundAnnulus (0 : Vec d) 1 q with hUdef
  have hshell : Scaling.affineDomain z r U = roundAnnulus z r (q * r) := by
    have := Foundations.roundAnnulus_eq_translate_dilate z hr (q * r)
    rw [mul_div_assoc, div_self hr.ne', mul_one] at this
    exact this.symm
  have hri : 0 < r⁻¹ := inv_pos.mpr hr
  have hback : Scaling.affineDomain (-(r⁻¹ • z)) r⁻¹ (roundAnnulus z r (q * r)) = U := by
    rw [← hshell]
    exact Scaling.affineDomain_inverse U z hr
  let w := W1pFunction.congrSet hback (Scaling.affineW1p u (-(r⁻¹ • z)) hri)
  have hpt (y : Vec d) : (r⁻¹)⁻¹ • (y - -(r⁻¹ • z)) = r • y + z := by
    rw [inv_inv, sub_neg_eq_add, smul_add, smul_inv_smul₀ hr.ne']
  have hwf (x : Vec d) : w.toFun (r⁻¹ • (x - z)) = r⁻¹ * u.toFun x := by
    simp only [w, W1pFunction.congrSet_toFun, Scaling.affineW1p_toFun, hpt,
      smul_inv_smul₀ hr.ne', sub_add_cancel]
  have hwg (x : Vec d) : w.grad (r⁻¹ • (x - z)) = u.grad x := by
    simp only [w, W1pFunction.congrSet_grad, Scaling.affineW1p_grad, hpt,
      smul_inv_smul₀ hr.ne', sub_add_cancel]
  have hmean : integralAverage U w.toFun =
      r⁻¹ * integralAverage (roundAnnulus z r (q * r)) u.toFun := by
    have h1 := Scaling.integralAverage_comp_affineInv z hr U w.toFun
    rw [hshell] at h1
    simp only [hwf] at h1
    rw [← h1, integralAverage, integralAverage, integral_const_mul]
    ring
  have hfm : AEStronglyMeasurable (fun y => w.toFun y - integralAverage U w.toFun)
      (volumeOn U) := w.memLp.aestronglyMeasurable.sub aestronglyMeasurable_const
  have h1 := Scaling.eLpMeanNormOn_comp_affineInv z hr (ENNReal.ofReal t) hfm
  have h2 := Scaling.eLpMeanNormOn_comp_affineInv z hr (ENNReal.ofReal s)
    (aestronglyMeasurable_vecEuclideanNorm_grad w)
  rw [hshell] at h1 h2
  simp only [hwf, hmean, ← mul_sub] at h1
  simp only [hwg] at h2
  have hmain := h w
  simp only [avgLpNorm_eq_eLpMeanNormOn] at hmain ⊢
  rw [← hmean] at h1
  rw [← h1, ← h2] at hmain
  have hscale : eLpMeanNormOn (roundAnnulus z r (q * r)) (ENNReal.ofReal t)
        (fun x => u x - integralAverage (roundAnnulus z r (q * r)) u) =
      ENNReal.ofReal r * eLpMeanNormOn (roundAnnulus z r (q * r)) (ENNReal.ofReal t)
        (fun x => r⁻¹ * (u x - integralAverage (roundAnnulus z r (q * r)) u)) := by
    have hfun : (fun x => u x - integralAverage (roundAnnulus z r (q * r)) u) =
        r • fun x => r⁻¹ * (u x - integralAverage (roundAnnulus z r (q * r)) u) := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
    unfold eLpMeanNormOn
    conv_lhs => rw [hfun]
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hr.le]
  rw [hscale]
  refine (mul_le_mul_right hmain _).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [mul_comm (C.toReal + 1), ENNReal.ofReal_mul hr.le]
  refine mul_le_mul_right ?_ _
  exact (ENNReal.ofReal_toReal hC).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- Poincaré on round shells of a fixed ratio in every exponent `1 < t < ∞`. -/
theorem exists_poincare_shell (hd : 2 ≤ d) {q t : ℝ} (hq : 1 < q) (ht : 1 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ u : W1pFunction (roundAnnulus z r (q * r)) (ENNReal.ofReal t),
        avgLpNorm (ENNReal.ofReal t) (roundAnnulus z r (q * r))
            (fun x => u x - integralAverage (roundAnnulus z r (q * r)) u) ≤
          ENNReal.ofReal (C * r) *
            avgLpNorm (ENNReal.ofReal t) (roundAnnulus z r (q * r))
              (fun x => vecEuclideanNorm (u.grad x)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsum : 0 < (d : ℝ) + t := by linarith
  let s₀ : ℝ := d * t / (d + t)
  let s₁ : ℝ := (1 + min t (3 / 2)) / 2
  let s := max s₀ s₁
  have hm1 : 1 < min t (3 / 2) := lt_min ht (by norm_num)
  have hs : 1 < s := lt_max_of_lt_right (by dsimp only [s₁]; linarith only [hm1])
  have hs0t : s₀ ≤ t := by
    dsimp only [s₀]
    rw [div_le_iff₀ hsum]
    nlinarith only [mul_nonneg (zero_le_one.trans ht.le) (zero_le_one.trans ht.le)]
  have hst : s ≤ t := by
    refine max_le hs0t ?_
    dsimp only [s₁]
    linarith only [min_le_left t (3 / 2 : ℝ), ht]
  have hsd : s < d := by
    refine max_lt ?_ ?_
    · dsimp only [s₀]
      rw [div_lt_iff₀ hsum]
      exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
    · dsimp only [s₁]
      linarith only [min_le_right t (3 / 2 : ℝ), hd']
  have hts : t ≤ sobolevConjugate d s := by
    have h : (d : ℝ) * t ≤ s * (d + t) := (div_le_iff₀ hsum).mp (le_max_left s₀ s₁)
    rw [sobolevConjugate, le_div_iff₀ (sub_pos.mpr hsd)]
    linarith only [h]
  obtain ⟨C, hC, h⟩ := exists_sobolevPoincare_shell hd hq hs hsd ht.le hts
  refine ⟨C, hC, fun z r hr u => ?_⟩
  have hq0 : 0 ≤ q * r := mul_nonneg (zero_le_one.trans hq.le) hr.le
  have hWfin : volume (roundAnnulus z r (q * r)) < ∞ :=
    Foundations.volume_roundAnnulus_lt_top z r hq0
  have hWpos : 0 < volume (roundAnnulus z r (q * r)) :=
    Foundations.volume_roundAnnulus_pos (by omega) z hr.le (lt_mul_of_one_lt_left hr hq)
  have : IsFiniteMeasure (volumeOn (roundAnnulus z r (q * r))) :=
    isFiniteMeasure_restrict.mpr hWfin.ne
  have hle : ENNReal.ofReal s ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal hst
  let v : W1pFunction (roundAnnulus z r (q * r)) (ENNReal.ofReal s) :=
    { toFun := u.toFun
      grad := u.grad
      memLp := u.memLp.mono_exponent hle
      gradMemLp := fun i => (u.gradMemLp i).mono_exponent hle
      hasWeakGradient := u.hasWeakGradient }
  exact (h z r hr v).trans
    (mul_le_mul_right (avgLpNorm_mono_exponent hle hWpos hWfin _) _)

/-- One constant for finitely many shell ratios, such as the paper's
`1.60/1.10`, `2`, `9/7` and `3.58/3.30`. -/
theorem exists_poincare_shell_ratios (hd : 2 ≤ d) {t : ℝ} (ht : 1 < t)
    (Q : Finset ℝ) (hQ : ∀ q ∈ Q, 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Q, ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ u : W1pFunction (roundAnnulus z r (q * r)) (ENNReal.ofReal t),
        avgLpNorm (ENNReal.ofReal t) (roundAnnulus z r (q * r))
            (fun x => u x - integralAverage (roundAnnulus z r (q * r)) u) ≤
          ENNReal.ofReal (C * r) *
            avgLpNorm (ENNReal.ofReal t) (roundAnnulus z r (q * r))
              (fun x => vecEuclideanNorm (u.grad x)) := by
  classical
  choose C hC h using fun q : Q => exists_poincare_shell (d := d) hd (hQ q.1 q.2) ht
  refine ⟨1 + ∑ q, C q, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun q _ => (hC q).le), fun q hq z r hr u => ?_⟩
  refine (h ⟨q, hq⟩ z r hr u).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  refine mul_le_mul_of_nonneg_right ?_ hr.le
  have := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ (⟨q, hq⟩ : Q))
  linarith only [this]

end IsotropicDrift.Foundations.PoincareForms

end
