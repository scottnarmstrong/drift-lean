/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Poincare.SegmentAveraging
public import PDEFoundation.Sobolev.H1.Pairing
public import PDEFoundation.Sobolev.Mean

/-!
# SegmentPoincare

The local Poincaré estimate between sets joined by segments.

Section 7 of an earlier version. Ported from
`SuperdiffusionCLT/Section7/Analytic/Geometry/DomainPoincareD.lean` in https://github.com/scottnarmstrong/SuperdiffusionCLT (`a10_clean_data` and `a10_poincare_lintegral`).
-/

@[expose] public section

open MeasureTheory PDE Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.Poincare

variable {d : ℕ}

private theorem integral_indicator_mul {W : Set (Vec d)} (hWm : MeasurableSet W) (f c : Vec d → ℝ) :
    ∫ x, W.indicator f x * c x = ∫ x in W, f x * c x := by
  have : ∀ x, W.indicator f x * c x = W.indicator (fun x => f x * c x) x := by
    intro x
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
  simp only [this]
  exact integral_indicator hWm

/-- Measurable global representatives of a Sobolev function and its weak gradient. -/
theorem exists_measurable_weak_data_w1p {W : Set (Vec d)} (hW : IsOpen W)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (u : W1pFunction W p) :
    ∃ (U : Vec d → ℝ) (G : Fin d → Vec d → ℝ), Measurable U ∧ (∀ i, Measurable (G i)) ∧
      LocallyIntegrable U volume ∧ (∀ i, LocallyIntegrable (G i) volume) ∧
      (∀ (i : Fin d) (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ W → ∫ x, U x * fderiv ℝ φ x (basisVec i) = -∫ x, G i x * φ x) ∧
      U =ᵐ[volume.restrict W] u.toFun ∧
      ∀ i, G i =ᵐ[volume.restrict W] fun x => u.grad x i := by
  have hWm : MeasurableSet W := hW.measurableSet
  have hu := u.memLp
  set u' : Vec d → ℝ := hu.aestronglyMeasurable.mk u.toFun with hu'
  have hu'm : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : u.toFun =ᵐ[volume.restrict W] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hgm : ∀ i : Fin d, AEStronglyMeasurable (fun x => u.grad x i) (volume.restrict W) :=
    fun i => (u.gradMemLp i).aestronglyMeasurable
  set g' : Fin d → Vec d → ℝ := fun i => (hgm i).mk (fun x => u.grad x i) with hg'
  have hg'm : ∀ i, Measurable (g' i) := fun i => (hgm i).stronglyMeasurable_mk.measurable
  have hgae : ∀ i, (fun x => u.grad x i) =ᵐ[volume.restrict W] g' i := fun i => (hgm i).ae_eq_mk
  refine ⟨W.indicator u', fun i => W.indicator (g' i), hu'm.indicator hWm,
    fun i => (hg'm i).indicator hWm, ?_, fun i => ?_, fun i φ hφ hφc hφW => ?_, ?_, fun i => ?_⟩
  · have : MemLp (W.indicator u') p volume :=
      (memLp_indicator_iff_restrict hWm).2 (hu.ae_eq hae)
    exact this.locallyIntegrable hp
  · have : MemLp (W.indicator (g' i)) p volume :=
      (memLp_indicator_iff_restrict hWm).2 ((u.gradMemLp i).ae_eq (hgae i))
    exact this.locallyIntegrable hp
  · have h1 : ∫ x, W.indicator u' x * fderiv ℝ φ x (basisVec i) =
        ∫ x in W, u.toFun x * fderiv ℝ φ x (basisVec i) := by
      rw [integral_indicator_mul hWm]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    have h2 : ∫ x, W.indicator (g' i) x * φ x = ∫ x in W, u.grad x i * φ x := by
      rw [integral_indicator_mul hWm]
      refine integral_congr_ae ?_
      filter_upwards [hgae i] with x hx
      rw [hx]
    rw [h1, h2]
    exact u.hasWeakGradient i φ hφ hφc hφW
  · exact (indicator_ae_eq_restrict hWm).trans hae.symm
  · exact (indicator_ae_eq_restrict hWm).trans (hgae i).symm

/-- Measurable global representatives of an `H¹(W)` function and its weak gradient. -/
theorem exists_measurable_weak_data {W : Set (Vec d)} (hW : IsOpen W) (u : H1Function W) :
    ∃ (U : Vec d → ℝ) (G : Fin d → Vec d → ℝ), Measurable U ∧ (∀ i, Measurable (G i)) ∧
      LocallyIntegrable U volume ∧ (∀ i, LocallyIntegrable (G i) volume) ∧
      (∀ (i : Fin d) (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ W → ∫ x, U x * fderiv ℝ φ x (basisVec i) = -∫ x, G i x * φ x) ∧
      U =ᵐ[volume.restrict W] u.toFun ∧
      ∀ i, G i =ᵐ[volume.restrict W] fun x => u.grad x i :=
  exists_measurable_weak_data_w1p hW (by norm_num) u.toW1pFunction

/-- Jensen's inequality for the square, for a finite measure. -/
private theorem ofReal_integral_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf : Measurable f) :
    ENNReal.ofReal ((∫ a, f a ∂μ) ^ 2) ≤ μ univ * ∫⁻ a, ENNReal.ofReal (f a ^ 2) ∂μ := by
  have h1 : ‖∫ a, f a ∂μ‖ₑ ≤ ∫⁻ a, ‖f a‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
  have h2 : (∫⁻ a, ‖f a‖ₑ ∂μ) ≤
      (∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (μ univ) ^ (1 / (2 : ℝ)) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
      (Real.HolderConjugate.two_two) (f := fun a => ‖f a‖ₑ) (g := fun _ => (1 : ENNReal))
      hf.enorm.aemeasurable aemeasurable_const
    simpa using this
  have h3 : ENNReal.ofReal ((∫ a, f a ∂μ) ^ 2) = ‖∫ a, f a ∂μ‖ₑ ^ 2 := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h4 : ∀ a, ‖f a‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (f a ^ 2) := fun a => by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [h3]
  calc ‖∫ a, f a ∂μ‖ₑ ^ 2 ≤ (∫⁻ a, ‖f a‖ₑ ∂μ) ^ 2 := by gcongr
    _ ≤ ((∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (μ univ) ^ (1 / (2 : ℝ))) ^ 2 := by
        gcongr
    _ = (∫⁻ a, ENNReal.ofReal (f a ^ 2) ∂μ) * μ univ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ _ : ENNReal), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        simp [h4]
    _ = μ univ * ∫⁻ a, ENNReal.ofReal (f a ^ 2) ∂μ := mul_comm _ _

/-- The deviation of a value from the mean over `B`, via Jensen. -/
private theorem volume_mul_ofReal_sq_sub_average_le {B : Set (Vec d)} (hB0 : volume B ≠ 0)
    (hBt : volume B ≠ ⊤) {u : Vec d → ℝ} (hum : Measurable u) (hui : IntegrableOn u B volume)
    (c : ℝ) :
    volume B * ENNReal.ofReal ((c - (∫ b in B, u b) / (volume B).toReal) ^ 2) ≤
      ∫⁻ b in B, ENNReal.ofReal ((c - u b) ^ 2) := by
  have hvB : 0 < (volume B).toReal := ENNReal.toReal_pos hB0 hBt
  set m : ℝ := (∫ b in B, u b) / (volume B).toReal with hm
  have hint : ∫ b in B, (c - u b) = (volume B).toReal * (c - m) := by
    have hfin : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hBt⟩
    have hc : Integrable (fun _ : Vec d => c) (volume.restrict B) := integrable_const c
    rw [integral_sub hc hui, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, hm]
    field_simp
  have hJ := ofReal_integral_sq_le (volume.restrict B) (f := fun b => c - u b)
    (measurable_const.sub hum)
  rw [hint, Measure.restrict_apply_univ] at hJ
  have hL : ENNReal.ofReal (((volume B).toReal * (c - m)) ^ 2) =
      volume B * (volume B * ENNReal.ofReal ((c - m) ^ 2)) := by
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hvB.le,
      ENNReal.ofReal_toReal hBt, sq, mul_assoc]
  rw [hL] at hJ
  exact (ENNReal.mul_le_mul_iff_right hB0 hBt).1 hJ

/-- The mean-value Poincare inequality for star-ball domains, in lower-integral form, with the
mean over the cube `B`. -/
private theorem volume_mul_lintegral_sq_sub_average_le {W A B : Set (Vec d)}
    (hW : IsOpen W) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAW : A ⊆ W) (hBW : B ⊆ W) (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤)
    (hseg : ∀ x ∈ A, ∀ b ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • b ∈ W)
    {D : ℝ} (hD : ∀ x ∈ A, ∀ b ∈ B, vecEuclideanNorm (b - x) ≤ D)
    (u : H1Function W) :
    volume B *
        ∫⁻ x in A, ENNReal.ofReal ((u x - (∫ b in B, u b) / (volume B).toReal) ^ 2) ≤
      ENNReal.ofReal (D ^ 2) * (2 ^ d * (volume A + volume B)) *
        ∫⁻ z in W, ENNReal.ofReal (vecNormSq (u.grad z)) := by
  obtain ⟨U, G, hUm, hGm, hUl, hGl, hweak, hUae, hGae⟩ := exists_measurable_weak_data hW u
  have hdd := lintegral_lintegral_sq_sub_le hW hA hB hseg hD hUm hGm hUl hGl hweak
  have hBae : U =ᵐ[volume.restrict B] u.toFun := ae_restrict_of_ae_restrict_of_subset hBW hUae
  have hAae := ae_restrict_of_ae_restrict_of_subset hAW hUae
  have hmean : ∫ b in B, U b = ∫ b in B, u.toFun b :=
    integral_congr_ae hBae
  have hui : IntegrableOn U B volume := by
    let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBt
    have hmem : MemLp U 2 (volume.restrict B) :=
      (memLpOn_mono hBW u.memL2).ae_eq hBae.symm
    exact hmem.integrable (by norm_num)
  have hstep : ∀ x : Vec d, volume B *
      ENNReal.ofReal ((U x - (∫ b in B, U b) /
        (volume B).toReal) ^ 2) ≤
      ∫⁻ b in B, ENNReal.ofReal ((U b - U x) ^ 2) := by
    intro x
    refine (volume_mul_ofReal_sq_sub_average_le hB0 hBt hUm hui (U x)).trans (le_of_eq ?_)
    refine lintegral_congr fun b => ?_
    congr 1
    ring
  calc volume B *
        ∫⁻ x in A, ENNReal.ofReal ((u.toFun x - (∫ b in B, u.toFun b) /
          (volume B).toReal) ^ 2)
      = volume B *
        ∫⁻ x in A, ENNReal.ofReal ((U x - (∫ b in B, U b) /
          (volume B).toReal) ^ 2) := by
        rw [hmean]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hAae] with x hx
        rw [hx]
    _ = ∫⁻ x in A, volume B *
        ENNReal.ofReal ((U x - (∫ b in B, U b) /
          (volume B).toReal) ^ 2) :=
        (lintegral_const_mul' _ _ hBt).symm
    _ ≤ ∫⁻ x in A, ∫⁻ b in B, ENNReal.ofReal ((U b - U x) ^ 2) :=
        lintegral_mono hstep
    _ ≤ ENNReal.ofReal (D ^ 2) * (2 ^ d * (volume A + volume B)) *
        ∫⁻ z in W, ENNReal.ofReal (∑ i, G i z ^ 2) := hdd
    _ = ENNReal.ofReal (D ^ 2) * (2 ^ d * (volume A + volume B)) *
        ∫⁻ z in W, ENNReal.ofReal (vecNormSq (u.grad z)) := by
        congr 1
        refine lintegral_congr_ae ?_
        have hall : ∀ᵐ z ∂(volume.restrict W), ∀ i, G i z = u.grad z i := by
          rw [ae_all_iff]; exact hGae
        filter_upwards [hall] with z hz
        simp only [hz, vecNormSq_eq_sum_sq]

/-- Squared deviation from any constant is integrable on a finite-volume subset. -/
theorem integrableOn_sq_sub_const {W A : Set (Vec d)} (u : H1Function W)
    (hAW : A ⊆ W) (hA : volume A < ∞) (c : ℝ) :
    IntegrableOn (fun x => (u x - c) ^ 2) A := by
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA.ne
  have hv : MemLp (fun x => u x - c) 2 (volume.restrict A) :=
    (memLpOn_mono hAW u.memL2).sub (memLp_const c)
  simpa only [pow_two] using integrableOn_mul_of_memL2On hv hv

/-- Poincaré with two sets connected by straight segments inside the gradient domain. -/
theorem setIntegral_sq_sub_average_le_of_segments {W A B : Set (Vec d)}
    (hW : IsOpen W) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAW : A ⊆ W) (hBW : B ⊆ W) (hWfin : volume W < ∞) (hBpos : 0 < volume B)
    (hseg : ∀ x ∈ A, ∀ b ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • b ∈ W)
    {D : ℝ} (hD : ∀ x ∈ A, ∀ b ∈ B, vecEuclideanNorm (b - x) ≤ D)
    (u : H1Function W) :
    (∫ x in A, (u x - integralAverage B u) ^ 2) ≤
      D ^ 2 * (2 : ℝ) ^ d * ((volume A).toReal + (volume B).toReal) /
        (volume B).toReal * ∫ x in W, vecNormSq (u.grad x) := by
  have hAfin := (measure_mono (μ := volume) hAW).trans_lt hWfin
  have hBfin := (measure_mono (μ := volume) hBW).trans_lt hWfin
  have hBreal := ENNReal.toReal_pos hBpos.ne' hBfin.ne
  have hbound := volume_mul_lintegral_sq_sub_average_le
    hW hA hB hAW hBW hBpos.ne' hBfin.ne hseg hD u
  have havg : (∫ x in B, u x) / (volume B).toReal = integralAverage B u := by
    simp only [integralAverage, div_eq_mul_inv, mul_comm]
  rw [havg, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_sq_sub_const u hAW hAfin _)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_vecNormSq_of_memVectorL2On u.gradMemL2)
      (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _)] at hbound
  have hreal := ENNReal.toReal_mono (by finiteness) hbound
  have henergy : 0 ≤ ∫ x in W, vecNormSq (u.grad x) :=
    integral_nonneg fun _ => vecNormSq_nonneg _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg D), ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_add hAfin.ne hBfin.ne, ENNReal.toReal_ofReal henergy] at hreal
  calc
    _ ≤ (D ^ 2 * (2 : ℝ) ^ d * ((volume A).toReal + (volume B).toReal) *
        (∫ x in W, vecNormSq (u.grad x))) / (volume B).toReal := by
          apply (le_div_iff₀ hBreal).2
          simpa only [mul_comm, mul_left_comm, mul_assoc] using hreal
    _ = _ := by ring

end IsotropicDrift.Foundations.Poincare
