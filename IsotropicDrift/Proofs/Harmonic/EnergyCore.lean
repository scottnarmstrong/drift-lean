/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Harmonic.L2Calculus
public import IsotropicDrift.Proofs.Harmonic.FieldFacts
public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Matrix
import IsotropicDrift.Proofs.Harmonic.EnergyAlgebra
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The integrated energy estimate

The subtraction of the two test equations and the estimate of its four error terms,
Section 8, for abstract fields. The fields `p, J, P, q, r, t` are `∇h`, the flux `a∇h`,
`∇H`, `∇g`, `∇v`, `∇χ`; `K` is the obstacle and `V` the union of the dilates.
-/

public section

open PDE MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem integrable_and_abs_le {μ : Measure (Vec d)} {F f g : Vec d → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hF : AEStronglyMeasurable F μ)
    (h : ∀ᵐ y ∂μ, |F y| ≤ f y * g y) :
    Integrable F μ ∧ |∫ y, F y ∂μ| ≤ l2n μ f * l2n μ g := by
  have hint : Integrable (fun y => f y * g y) μ := hf.integrable_mul hg
  have hI : Integrable F μ :=
    hint.mono' hF (h.mono fun y hy => by rwa [Real.norm_eq_abs])
  refine ⟨hI, ?_⟩
  calc |∫ y, F y ∂μ| ≤ ∫ y, |F y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, f y * g y ∂μ := integral_mono_ae hI.abs hint h
    _ ≤ |∫ y, f y * g y ∂μ| := le_abs_self _
    _ ≤ _ := abs_integral_mul_le_l2n hf hg

theorem vec_norm_sub_le_add (x y : Vec d) :
    vecEuclideanNorm (x - y) ≤ vecEuclideanNorm x + vecEuclideanNorm y := by
  rw [sub_eq_add_neg]
  exact (vecEuclideanNorm_add_le x (-y)).trans_eq (by rw [vecEuclideanNorm_neg])

private theorem norm_test_le {p r t : Vec d} {χ w Lt : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (ht : vecEuclideanNorm t ≤ Lt) :
    vecEuclideanNorm (χ ^ 2 • (p - r) + (2 * χ * w) • t) ≤
      χ * (vecEuclideanNorm p + vecEuclideanNorm r + 2 * Lt * |w|) := by
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_of_nonneg (sq_nonneg χ), abs_mul,
    abs_mul, abs_two, abs_of_nonneg hχ0]
  have h3 := vec_norm_sub_le_add p r
  have h4 : χ ^ 2 ≤ χ := by nlinarith only [hχ0, hχ1]
  have h5 : 2 * χ * |w| * vecEuclideanNorm t ≤ 2 * χ * |w| * Lt :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  have h6 : χ ^ 2 * vecEuclideanNorm (p - r) ≤ χ * (vecEuclideanNorm p + vecEuclideanNorm r) :=
    calc _ ≤ χ * vecEuclideanNorm (p - r) :=
          mul_le_mul_of_nonneg_right h4 (vecEuclideanNorm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hχ0
  nlinarith only [h5, h6]

/-- The integrated energy estimate of Section 8. -/
theorem harmonic_energy_core {μ : Measure (Vec d)} [IsFiniteMeasure μ] {K V : Set (Vec d)}
    (hK : MeasurableSet K) (hV : MeasurableSet V) (hVfin : μ V ≠ ⊤)
    {p J P q r t : Vec d → Vec d} {χ u Hs gg v e : Vec d → ℝ}
    (hpm : AEMeasurable p μ) (hJm : AEMeasurable J μ) (hPm : AEMeasurable P μ)
    (hqm : AEMeasurable q μ) (hrm : AEMeasurable r μ) (htm : AEMeasurable t μ)
    (hχm : AEMeasurable χ μ) (hum : AEMeasurable u μ) (hHm : AEMeasurable Hs μ)
    (hgm : AEMeasurable gg μ) (hvm : AEMeasurable v μ)
    (hp : MemLp (fun y => vecEuclideanNorm (p y)) 2 μ)
    (hJ : MemLp (fun y => vecEuclideanNorm (J y)) 2 μ)
    (hr : MemLp (fun y => vecEuclideanNorm (r y)) 2 μ)
    (huv : MemLp (fun y => u y - v y) 2 μ) (hHv : MemLp (fun y => Hs y - v y) 2 μ)
    (hP : MemLp (fun y => vecEuclideanNorm (P y)) 2 μ)
    (he : MemLp e 2 μ) (he0 : ∀ y, 0 ≤ e y)
    {T Lt M Cf ε Q Pn : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 1 / 2) (hLt : 0 ≤ Lt) (hM : 0 ≤ M)
    (hCf : 0 ≤ Cf) (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (hFh0 : ∫ y, vecDot (J y) (χ y ^ 2 • (p y - r y) + (2 * χ y * (u y - v y)) • t y) ∂μ = 0)
    (hFg0 : ∫ y, vecDot (q y) (χ y ^ 2 • (P y - r y) + (2 * χ y * (Hs y - v y)) • t y) ∂μ = 0)
    (hEu : ∀ᵐ y ∂μ, y ∉ K → u y = Hs y ∧ P y = p y)
    (hKr : ∀ᵐ y ∂μ, y ∈ K → χ y ≠ 0 → r y = 0 ∧ t y = 0)
    (hJp : ∀ᵐ y ∂μ, y ∉ K → vecEuclideanNorm (J y - p y) ≤ T * vecEuclideanNorm (p y))
    (ht : ∀ᵐ y ∂μ, vecEuclideanNorm (t y) ≤ Lt)
    (hq : ∀ᵐ y ∂μ, χ y ≠ 0 → vecEuclideanNorm (q y) ≤ M)
    (hf : ∀ᵐ y ∂μ, vecEuclideanNorm (χ y ^ 2 • (q y - r y) + (2 * χ y * (gg y - v y)) • t y) ≤
      χ y * V.indicator (fun _ => Cf * M) y)
    (heu : ∀ᵐ y ∂μ, χ y ≠ 0 → y ∉ K → |u y - gg y| ≤ e y)
    (hKV : ∀ᵐ y ∂μ, y ∈ K → χ y ≠ 0 → y ∈ V)
    (hpos : ∀ᵐ y ∂μ, y ∈ K → 0 ≤ vecDot (J y) (p y))
    (hfq : MemLp (Kᶜ.indicator fun y => χ y * vecEuclideanNorm (q y)) 2 μ)
    (hQ : l2n μ (Kᶜ.indicator fun y => χ y * vecEuclideanNorm (q y)) ≤ Q)
    (hε : l2n μ e ≤ ε) (hPn : l2n μ (fun y => vecEuclideanNorm (P y)) ≤ Pn) :
    Integrable (fun y => Kᶜ.indicator (fun y => χ y ^ 2 * vecNormSq (p y - q y)) y +
        K.indicator (fun y => χ y ^ 2 * vecDot (J y) (p y)) y) μ ∧
    Real.sqrt (∫ y, (Kᶜ.indicator (fun y => χ y ^ 2 * vecNormSq (p y - q y)) y +
        K.indicator (fun y => χ y ^ 2 * vecDot (J y) (p y)) y) ∂μ) ≤
      3 * (T * Q + 2 * (Cf * M * (μ V).toReal ^ (1 / 2 : ℝ) + 2 * Lt * ε)) +
        2 * Real.sqrt (M * (μ V).toReal ^ (1 / 2 : ℝ) * Pn) := by
  classical
  set E : Set (Vec d) := Kᶜ with hE
  have hEm : MeasurableSet E := hK.compl
  have hmp : AEMeasurable (fun y => vecEuclideanNorm (p y)) μ := aem_norm hpm
  have hmq : AEMeasurable (fun y => vecEuclideanNorm (q y)) μ := aem_norm hqm
  have hmpq : AEMeasurable (fun y => vecEuclideanNorm (p y - q y)) μ := aem_norm (hpm.sub hqm)
  have hmJq : AEMeasurable (fun y => vecEuclideanNorm (J y - q y)) μ := aem_norm (hJm.sub hqm)
  -- the four scalar functions
  obtain ⟨f0, hf0⟩ : ∃ f0 : Vec d → ℝ,
      f0 = E.indicator fun y => χ y * vecEuclideanNorm (p y - q y) := ⟨_, rfl⟩
  obtain ⟨fp, hfp⟩ : ∃ f0 : Vec d → ℝ,
      f0 = E.indicator fun y => χ y * vecEuclideanNorm (p y) := ⟨_, rfl⟩
  obtain ⟨fq, hfq'⟩ : ∃ f0 : Vec d → ℝ,
      f0 = E.indicator fun y => χ y * vecEuclideanNorm (q y) := ⟨_, rfl⟩
  obtain ⟨fJ, hfJ⟩ : ∃ f0 : Vec d → ℝ,
      f0 = E.indicator fun y => χ y * vecEuclideanNorm (J y - q y) := ⟨_, rfl⟩
  have hf0m : AEMeasurable f0 μ := hf0 ▸ (hχm.mul hmpq).indicator hEm
  have hfpm : AEMeasurable fp μ := hfp ▸ (hχm.mul hmp).indicator hEm
  have hfJm : AEMeasurable fJ μ := hfJ ▸ (hχm.mul hmJq).indicator hEm
  have hf0n : ∀ y, 0 ≤ f0 y := fun y => by
    rw [hf0]; exact indicator_nonneg (fun z _ => mul_nonneg (hχ01 z).1 (vecEuclideanNorm_nonneg _)) y
  have hfpn : ∀ y, 0 ≤ fp y := fun y => by
    rw [hfp]; exact indicator_nonneg (fun z _ => mul_nonneg (hχ01 z).1 (vecEuclideanNorm_nonneg _)) y
  have hfqn : ∀ y, 0 ≤ fq y := fun y => by
    rw [hfq']; exact indicator_nonneg (fun z _ => mul_nonneg (hχ01 z).1 (vecEuclideanNorm_nonneg _)) y
  have hfJn : ∀ y, 0 ≤ fJ y := fun y => by
    rw [hfJ]; exact indicator_nonneg (fun z _ => mul_nonneg (hχ01 z).1 (vecEuclideanNorm_nonneg _)) y
  have hfq'' : MemLp fq 2 μ := hfq' ▸ hfq
  have hQ' : l2n μ fq ≤ Q := hfq' ▸ hQ
  have hfpL : MemLp fp 2 μ := by
    refine hp.mono' hfpm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfpn y), hfp]
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      exact mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (hχ01 y).2
    · rw [indicator_of_notMem hy]; exact vecEuclideanNorm_nonneg _
  have hpq_le : ∀ y, f0 y ≤ fp y + fq y := fun y => by
    rw [hf0, hfp, hfq']
    by_cases hy : y ∈ E
    · simp only [indicator_of_mem hy]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (vec_norm_sub_le_add _ _) (hχ01 y).1
    · simp [indicator_of_notMem hy]
  have hf0L : MemLp f0 2 μ := by
    refine (hfpL.add hfq'').mono' hf0m.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0n y)]
    exact hpq_le y
  have hfJ_le : ∀ᵐ y ∂μ, fJ y ≤ T * fp y + f0 y := by
    filter_upwards [hJp] with y hy
    rw [hfJ, hfp, hf0]
    by_cases hyE : y ∈ E
    · simp only [indicator_of_mem hyE]
      have h1 : vecEuclideanNorm (J y - q y) ≤
          vecEuclideanNorm (J y - p y) + vecEuclideanNorm (p y - q y) := by
        have := vecEuclideanNorm_add_le (J y - p y) (p y - q y)
        rwa [sub_add_sub_cancel] at this
      have h2 := hy hyE
      nlinarith only [mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _)) (hχ01 y).1]
    · simp [indicator_of_notMem hyE]
  have hfJL : MemLp fJ 2 μ := by
    refine ((hfpL.const_mul T).add hf0L).mono' hfJm.aestronglyMeasurable ?_
    filter_upwards [hfJ_le] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hfJn y)]
    exact hy
  have hl2fp : l2n μ fp ≤ l2n μ f0 + Q := by
    have h1 : l2n μ fp ≤ l2n μ (fun y => f0 y + fq y) := by
      refine l2n_mono hfpm.aestronglyMeasurable (hf0L.add hfq'') (ae_of_all _ fun y => ?_)
      rw [abs_of_nonneg (hfpn y)]
      rw [hfp, hf0, hfq']
      by_cases hy : y ∈ E
      · simp only [indicator_of_mem hy]
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hχ01 y).1
        have := vecEuclideanNorm_add_le (p y - q y) (q y)
        rwa [sub_add_cancel] at this
      · simp [indicator_of_notMem hy]
    exact h1.trans ((l2n_add_le hf0L hfq'').trans (add_le_add_right hQ' _))
  have hl2fJ : l2n μ fJ ≤ (1 + T) * l2n μ f0 + T * Q := by
    have h1 : l2n μ fJ ≤ l2n μ (fun y => T * fp y + f0 y) :=
      l2n_mono hfJm.aestronglyMeasurable ((hfpL.const_mul T).add hf0L)
        (hfJ_le.mono fun y hy => by rw [abs_of_nonneg (hfJn y)]; exact hy)
    have h2 := l2n_add_le (hfpL.const_mul T) hf0L
    rw [l2n_const_mul hT0] at h2
    nlinarith only [h1, h2, hl2fp, hT0]
  -- the six pieces
  obtain ⟨R1, hR1⟩ : ∃ R : Vec d → ℝ, R = E.indicator
      (fun y => χ y ^ 2 * vecDot (J y - p y) (p y - q y)) := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R : Vec d → ℝ, R = E.indicator
      (fun y => vecDot (J y - q y)
        (χ y ^ 2 • (q y - r y) + (2 * χ y * (gg y - v y)) • t y)) := ⟨_, rfl⟩
  obtain ⟨R3, hR3⟩ : ∃ R : Vec d → ℝ, R = E.indicator
      (fun y => 2 * χ y * (u y - gg y) * vecDot (J y - q y) (t y)) := ⟨_, rfl⟩
  obtain ⟨R4, hR4⟩ : ∃ R : Vec d → ℝ, R = K.indicator
      (fun y => χ y ^ 2 * vecDot (q y) (P y)) := ⟨_, rfl⟩
  obtain ⟨Yk, hYk⟩ : ∃ R : Vec d → ℝ, R = K.indicator
      (fun y => χ y ^ 2 * vecDot (J y) (p y)) := ⟨_, rfl⟩
  have hχ2 : AEMeasurable (fun y => χ y ^ 2) μ := hχm.pow_const 2
  have hAe : (fun y => E.indicator (fun y => χ y ^ 2 * vecNormSq (p y - q y)) y) =
      fun y => f0 y * f0 y := by
    funext y
    rw [hf0]
    by_cases hy : y ∈ E
    · simp only [indicator_of_mem hy]
      rw [← vecEuclideanNorm_sq]; ring
    · simp [indicator_of_notMem hy]
  have hVm : MemLp (V.indicator fun _ : Vec d => Cf * M) 2 μ := by
    refine memLp_indicator_const 2 hV _ (Or.inr hVfin)
  have hVm' : MemLp (V.indicator fun _ : Vec d => M) 2 μ := by
    refine memLp_indicator_const 2 hV _ (Or.inr hVfin)
  have hV1 : l2n μ (V.indicator fun _ : Vec d => Cf * M) = Cf * M * (μ V).toReal ^ (1 / 2 : ℝ) :=
    l2n_indicator_const V hV (mul_nonneg hCf hM)
  have hV2 : l2n μ (V.indicator fun _ : Vec d => M) = M * (μ V).toReal ^ (1 / 2 : ℝ) :=
    l2n_indicator_const V hV hM
  have hVn : ∀ (c : ℝ) (y : Vec d), 0 ≤ c → 0 ≤ V.indicator (fun _ : Vec d => c) y :=
    fun c y hc => indicator_nonneg (fun _ _ => hc) y
  -- R1
  have hR1b : Integrable R1 μ ∧ |∫ y, R1 y ∂μ| ≤ T * l2n μ fp * l2n μ f0 := by
    have h := integrable_and_abs_le (hfpL.const_mul T) hf0L (F := R1)
      (by
        rw [hR1]
        exact (((hχ2.mul (aem_dot (hJm.sub hpm) (hpm.sub hqm)))).indicator hEm).aestronglyMeasurable)
      (by
        filter_upwards [hJp] with y hy
        rw [hR1, hfp, hf0]
        by_cases hyE : y ∈ E
        · simp only [indicator_of_mem hyE]
          have h1 := (abs_vecDot_le_vecEuclideanNorm_mul (J y - p y) (p y - q y)).trans
            (mul_le_mul_of_nonneg_right (hy hyE) (vecEuclideanNorm_nonneg _))
          have hχ := hχ01 y
          calc |χ y ^ 2 * vecDot (J y - p y) (p y - q y)|
              = χ y ^ 2 * |vecDot (J y - p y) (p y - q y)| := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            _ ≤ χ y ^ 2 * (T * vecEuclideanNorm (p y) * vecEuclideanNorm (p y - q y)) :=
                mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
            _ = T * (χ y * vecEuclideanNorm (p y)) * (χ y * vecEuclideanNorm (p y - q y)) := by
                ring
        · simp [indicator_of_notMem hyE])
    refine ⟨h.1, ?_⟩
    rw [l2n_const_mul hT0] at h
    exact h.2
  -- R2
  have hR2b : Integrable R2 μ ∧
      |∫ y, R2 y ∂μ| ≤ l2n μ fJ * (Cf * M * (μ V).toReal ^ (1 / 2 : ℝ)) := by
    have h := integrable_and_abs_le hfJL hVm (F := R2)
      (by
        rw [hR2]
        refine (aem_dot (hJm.sub hqm) ?_).indicator hEm |>.aestronglyMeasurable
        exact ((hχ2.smul (hqm.sub hrm)).add
          (((aemeasurable_const.mul hχm).mul (hgm.sub hvm)).smul htm)))
      (by
        filter_upwards [hf] with y hy
        rw [hR2, hfJ]
        by_cases hyE : y ∈ E
        · simp only [indicator_of_mem hyE]
          have hχ := hχ01 y
          calc |vecDot (J y - q y) (χ y ^ 2 • (q y - r y) + (2 * χ y * (gg y - v y)) • t y)|
              ≤ vecEuclideanNorm (J y - q y) *
                vecEuclideanNorm (χ y ^ 2 • (q y - r y) + (2 * χ y * (gg y - v y)) • t y) :=
                abs_vecDot_le_vecEuclideanNorm_mul _ _
            _ ≤ vecEuclideanNorm (J y - q y) * (χ y * V.indicator (fun _ => Cf * M) y) :=
                mul_le_mul_of_nonneg_left hy (vecEuclideanNorm_nonneg _)
            _ = (χ y * vecEuclideanNorm (J y - q y)) * V.indicator (fun _ => Cf * M) y := by ring
        · simp [indicator_of_notMem hyE])
    exact ⟨h.1, h.2.trans_eq (by rw [hV1])⟩
  -- R3
  have hR3b : Integrable R3 μ ∧ |∫ y, R3 y ∂μ| ≤ l2n μ fJ * (2 * Lt * ε) := by
    have h := integrable_and_abs_le hfJL (he.const_mul (2 * Lt)) (F := R3)
      (by
        rw [hR3]
        exact ((((aemeasurable_const.mul hχm).mul (hum.sub hgm)).mul
          (aem_dot (hJm.sub hqm) htm)).indicator hEm).aestronglyMeasurable)
      (by
        filter_upwards [heu, ht] with y hy1 hy2
        rw [hR3, hfJ]
        by_cases hyE : y ∈ E
        · simp only [indicator_of_mem hyE]
          have hχ := hχ01 y
          have h1 := (abs_vecDot_le_vecEuclideanNorm_mul (J y - q y) (t y)).trans
            (mul_le_mul_of_nonneg_left hy2 (vecEuclideanNorm_nonneg _))
          by_cases hχ0 : χ y = 0
          · rw [hχ0]; simp
          have h2 := hy1 hχ0 hyE
          calc |2 * χ y * (u y - gg y) * vecDot (J y - q y) (t y)|
              = 2 * χ y * |u y - gg y| * |vecDot (J y - q y) (t y)| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hχ.1]; norm_num
            _ ≤ 2 * χ y * e y * (vecEuclideanNorm (J y - q y) * Lt) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h2 (by linarith only [hχ.1])) h1
                  (abs_nonneg _) (mul_nonneg (by linarith only [hχ.1]) (he0 y))
            _ = (χ y * vecEuclideanNorm (J y - q y)) * (2 * Lt * e y) := by ring
        · simp [indicator_of_notMem hyE])
    refine ⟨h.1, ?_⟩
    have h3 : l2n μ (fun y => 2 * Lt * e y) = 2 * Lt * l2n μ e :=
      l2n_const_mul (by positivity) e
    rw [h3] at h
    refine h.2.trans (mul_le_mul_of_nonneg_left ?_ (l2n_nonneg _))
    exact mul_le_mul_of_nonneg_left hε (by positivity)
  -- R4
  have hR4b : Integrable R4 μ ∧
      |∫ y, R4 y ∂μ| ≤ M * (μ V).toReal ^ (1 / 2 : ℝ) * Pn := by
    have h := integrable_and_abs_le hVm' hP (F := R4)
      (by
        rw [hR4]
        exact ((hχ2.mul (aem_dot hqm hPm)).indicator hK).aestronglyMeasurable)
      (by
        filter_upwards [hq, hKV] with y hy1 hy2
        rw [hR4]
        by_cases hyK : y ∈ K
        · simp only [indicator_of_mem hyK]
          by_cases hχ0 : χ y = 0
          · rw [hχ0]; simp only [zero_pow (two_ne_zero), zero_mul, abs_zero]
            exact mul_nonneg (hVn M y hM) (vecEuclideanNorm_nonneg _)
          · have hyV := hy2 hyK hχ0
            have hM' := hy1 hχ0
            have hχ := hχ01 y
            rw [indicator_of_mem hyV]
            calc |χ y ^ 2 * vecDot (q y) (P y)| = χ y ^ 2 * |vecDot (q y) (P y)| := by
                  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
              _ ≤ 1 * (vecEuclideanNorm (q y) * vecEuclideanNorm (P y)) := by
                  refine mul_le_mul (by nlinarith only [hχ.1, hχ.2]) 
                    (abs_vecDot_le_vecEuclideanNorm_mul _ _) (abs_nonneg _) zero_le_one
              _ ≤ M * vecEuclideanNorm (P y) := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_right hM' (vecEuclideanNorm_nonneg _)
        · simp only [indicator_of_notMem hyK, abs_zero]
          exact mul_nonneg (hVn M y hM) (vecEuclideanNorm_nonneg _))
    refine ⟨h.1, ?_⟩
    rw [hV2] at h
    refine h.2.trans (mul_le_mul_of_nonneg_left hPn (by positivity))
  -- Yk
  have hYkb : Integrable Yk μ ∧ ∀ᵐ y ∂μ, 0 ≤ Yk y := by
    have h := integrable_and_abs_le hJ hp (F := Yk)
      (by
        rw [hYk]
        exact ((hχ2.mul (aem_dot hJm hpm)).indicator hK).aestronglyMeasurable)
      (by
        filter_upwards with y
        rw [hYk]
        by_cases hyK : y ∈ K
        · simp only [indicator_of_mem hyK]
          have hχ := hχ01 y
          calc |χ y ^ 2 * vecDot (J y) (p y)| = χ y ^ 2 * |vecDot (J y) (p y)| := by
                rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            _ ≤ 1 * (vecEuclideanNorm (J y) * vecEuclideanNorm (p y)) :=
                mul_le_mul (by nlinarith only [hχ.1, hχ.2])
                  (abs_vecDot_le_vecEuclideanNorm_mul _ _) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        · simp only [indicator_of_notMem hyK, abs_zero]
          exact mul_nonneg (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _))
    refine ⟨h.1, ?_⟩
    filter_upwards [hpos] with y hy
    rw [hYk]
    by_cases hyK : y ∈ K
    · rw [indicator_of_mem hyK]; exact mul_nonneg (sq_nonneg _) (hy hyK)
    · rw [indicator_of_notMem hyK]
  -- integrability of the two test integrands
  have hLt' : ∀ᵐ y ∂μ, vecEuclideanNorm (t y) ≤ Lt := ht
  have hFh : Integrable (fun y => vecDot (J y)
      (χ y ^ 2 • (p y - r y) + (2 * χ y * (u y - v y)) • t y)) μ := by
    have hG : MemLp (fun y => vecEuclideanNorm (p y) + vecEuclideanNorm (r y) +
        2 * Lt * |u y - v y|) 2 μ :=
      (hp.add hr).add (huv.norm.const_mul (2 * Lt))
    refine (integrable_and_abs_le hJ hG (F := fun y => vecDot (J y)
      (χ y ^ 2 • (p y - r y) + (2 * χ y * (u y - v y)) • t y)) ?_ ?_).1
    · refine (aem_dot hJm ?_).aestronglyMeasurable
      exact (hχ2.smul (hpm.sub hrm)).add (((aemeasurable_const.mul hχm).mul (hum.sub hvm)).smul htm)
    · filter_upwards [ht] with y hy
      have hχ := hχ01 y
      have h1 := abs_vecDot_le_vecEuclideanNorm_mul (J y)
        (χ y ^ 2 • (p y - r y) + (2 * χ y * (u y - v y)) • t y)
      have h2 := norm_test_le (p := p y) (r := r y) (w := u y - v y) hχ.1 hχ.2 hy
      have h3 : χ y * (vecEuclideanNorm (p y) + vecEuclideanNorm (r y) + 2 * Lt * |u y - v y|) ≤
          vecEuclideanNorm (p y) + vecEuclideanNorm (r y) + 2 * Lt * |u y - v y| :=
        mul_le_of_le_one_left (add_nonneg (add_nonneg (vecEuclideanNorm_nonneg _)
          (vecEuclideanNorm_nonneg _)) (mul_nonneg (mul_nonneg two_pos.le hLt) (abs_nonneg _))) hχ.2
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (vecEuclideanNorm_nonneg _))
  have hfχq : MemLp (fun y => χ y * vecEuclideanNorm (q y)) 2 μ := by
    refine MemLp.of_bound (C := M) ((hχm.mul (aem_norm hqm)).aestronglyMeasurable) ?_
    filter_upwards [hq] with y hy
    rw [Real.norm_eq_abs]
    by_cases hχ0 : χ y = 0
    · rw [hχ0]; simpa using hM
    · rw [abs_of_nonneg (mul_nonneg (hχ01 y).1 (vecEuclideanNorm_nonneg _))]
      exact (mul_le_of_le_one_left (vecEuclideanNorm_nonneg _) (hχ01 y).2).trans (hy hχ0)
  have hFg : Integrable (fun y => vecDot (q y)
      (χ y ^ 2 • (P y - r y) + (2 * χ y * (Hs y - v y)) • t y)) μ := by
    have hG : MemLp (fun y => vecEuclideanNorm (P y) + vecEuclideanNorm (r y) +
        2 * Lt * |Hs y - v y|) 2 μ :=
      (hP.add hr).add (hHv.norm.const_mul (2 * Lt))
    refine (integrable_and_abs_le hfχq hG (F := fun y => vecDot (q y)
      (χ y ^ 2 • (P y - r y) + (2 * χ y * (Hs y - v y)) • t y)) ?_ ?_).1
    · refine (aem_dot hqm ?_).aestronglyMeasurable
      exact (hχ2.smul (hPm.sub hrm)).add (((aemeasurable_const.mul hχm).mul (hHm.sub hvm)).smul htm)
    · filter_upwards [ht] with y hy
      have hχ := hχ01 y
      by_cases hχ0 : χ y = 0
      · rw [hχ0]; simp [vecDot]
      have h1 := abs_vecDot_le_vecEuclideanNorm_mul (q y)
        (χ y ^ 2 • (P y - r y) + (2 * χ y * (Hs y - v y)) • t y)
      have h2 := norm_test_le (p := P y) (r := r y) (w := Hs y - v y) hχ.1 hχ.2 hy
      calc _ ≤ vecEuclideanNorm (q y) * vecEuclideanNorm
              (χ y ^ 2 • (P y - r y) + (2 * χ y * (Hs y - v y)) • t y) := h1
        _ ≤ vecEuclideanNorm (q y) * (χ y * (vecEuclideanNorm (P y) + vecEuclideanNorm (r y) +
              2 * Lt * |Hs y - v y|)) := mul_le_mul_of_nonneg_left h2 (vecEuclideanNorm_nonneg _)
        _ = (χ y * vecEuclideanNorm (q y)) * (vecEuclideanNorm (P y) + vecEuclideanNorm (r y) +
              2 * Lt * |Hs y - v y|) := by ring
  -- the pointwise identity
  have hid : ∀ᵐ y ∂μ, vecDot (J y) (χ y ^ 2 • (p y - r y) + (2 * χ y * (u y - v y)) • t y) -
      vecDot (q y) (χ y ^ 2 • (P y - r y) + (2 * χ y * (Hs y - v y)) • t y) =
      f0 y * f0 y + R1 y + R2 y + R3 y + Yk y - R4 y := by
    filter_upwards [hEu, hKr] with y h1 h2
    by_cases hyK : y ∈ K
    · have hyE : y ∉ E := fun h => h hyK
      rw [harmonic_energy_on_identity (p y) (P y) (q y) (J y) (r y) (t y) (χ y) (u y) (Hs y)
        (v y) (h2 hyK), hf0, hR1, hR2, hR3, hR4, hYk]
      simp only [indicator_of_notMem hyE, indicator_of_mem hyK]
      ring
    · have hyE : y ∈ E := hyK
      obtain ⟨hu, hP'⟩ := h1 hyK
      rw [← hu, hP', harmonic_energy_off_identity (p y) (q y) (J y) (r y) (t y) (χ y) (u y)
        (gg y) (v y), hf0, hR1, hR2, hR3, hR4, hYk]
      simp only [indicator_of_mem hyE, indicator_of_notMem hyK]
      rw [← vecEuclideanNorm_sq]
      ring
  have hi0 : Integrable (fun y => f0 y * f0 y) μ := hf0L.integrable_mul hf0L
  have hi1 : Integrable (fun y => f0 y * f0 y + R1 y) μ := hi0.add hR1b.1
  have hi2 : Integrable (fun y => f0 y * f0 y + R1 y + R2 y) μ := hi1.add hR2b.1
  have hi3 : Integrable (fun y => f0 y * f0 y + R1 y + R2 y + R3 y) μ := hi2.add hR3b.1
  have hi4 : Integrable (fun y => f0 y * f0 y + R1 y + R2 y + R3 y + Yk y) μ :=
    hi3.add hYkb.1
  have hzero : ∫ y, (f0 y * f0 y + R1 y + R2 y + R3 y + Yk y - R4 y) ∂μ = 0 := by
    rw [← integral_congr_ae hid, integral_sub hFh hFg, hFh0, hFg0, sub_zero]
  rw [integral_sub hi4 hR4b.1, integral_add hi3 hYkb.1, integral_add hi2 hR3b.1,
    integral_add hi1 hR2b.1, integral_add hi0 hR1b.1] at hzero
  have hA : ∫ y, f0 y * f0 y ∂μ = l2n μ f0 ^ 2 := by
    rw [l2n_sq hf0L]; simp only [sq]
  rw [hA] at hzero
  have hX : 0 ≤ l2n μ f0 := l2n_nonneg _
  have hYv : 0 ≤ ∫ y, Yk y ∂μ := integral_nonneg_of_ae hYkb.2
  have hε0 : 0 ≤ ε := (l2n_nonneg _).trans hε
  have hQ0 : 0 ≤ Q := (l2n_nonneg _).trans hQ'
  have hPn0 : 0 ≤ Pn := (l2n_nonneg _).trans hPn
  have hVm0 : 0 ≤ (μ V).toReal ^ (1 / 2 : ℝ) := by positivity
  have hB0 : 0 ≤ Cf * M * (μ V).toReal ^ (1 / 2 : ℝ) := by positivity
  have hB1 : 0 ≤ 2 * Lt * ε := by positivity
  have hJ0 : 0 ≤ (1 + T) * l2n μ f0 + T * Q := by positivity
  have e1 : |∫ y, R1 y ∂μ| ≤ T * (l2n μ f0 + Q) * l2n μ f0 :=
    hR1b.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2fp hT0) hX)
  have e2 : |∫ y, R2 y ∂μ| ≤ ((1 + T) * l2n μ f0 + T * Q) * (Cf * M * (μ V).toReal ^ (1 / 2 : ℝ)) :=
    hR2b.2.trans (mul_le_mul_of_nonneg_right hl2fJ hB0)
  have e3 : |∫ y, R3 y ∂μ| ≤ ((1 + T) * l2n μ f0 + T * Q) * (2 * Lt * ε) :=
    hR3b.2.trans (mul_le_mul_of_nonneg_right hl2fJ hB1)
  have hmain : l2n μ f0 ^ 2 + ∫ y, Yk y ∂μ ≤
      T * l2n μ f0 * (l2n μ f0 + Q) + ((1 + T) * l2n μ f0 + T * Q) *
        (Cf * M * (μ V).toReal ^ (1 / 2 : ℝ) + 2 * Lt * ε) +
        M * (μ V).toReal ^ (1 / 2 : ℝ) * Pn := by
    have a1 := neg_abs_le (∫ y, R1 y ∂μ)
    have a2 := neg_abs_le (∫ y, R2 y ∂μ)
    have a3 := neg_abs_le (∫ y, R3 y ∂μ)
    have a4 := le_abs_self (∫ y, R4 y ∂μ)
    have := hR4b.2
    nlinarith only [hzero, e1, e2, e3, hR4b.2, a1, a2, a3, a4]
  have hyoung := harmonic_energy_young hX hYv hT0 hT hQ0 (add_nonneg hB0 hB1)
    (by positivity) hmain
  have hZ : (fun y => E.indicator (fun y => χ y ^ 2 * vecNormSq (p y - q y)) y +
      K.indicator (fun y => χ y ^ 2 * vecDot (J y) (p y)) y) =
      fun y => f0 y * f0 y + Yk y := by
    funext y
    rw [congrFun hAe y, hYk]
  rw [hZ]
  refine ⟨hi0.add hYkb.1, ?_⟩
  rw [integral_add hi0 hYkb.1, hA]
  refine hyoung.trans (le_of_eq ?_)
  ring

end IsotropicDrift.Construction

end
