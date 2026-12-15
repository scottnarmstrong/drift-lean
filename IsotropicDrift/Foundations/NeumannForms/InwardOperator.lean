/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardKernelBound
public import IsotropicDrift.Foundations.DeRham.KernelLp

/-!
# The scalar inward operator on the unit ball: values and integrability

For a density `θ ∈ C_c^∞(B_1)` the scalar operator `S_i f(x) = ∫_{B_1} K_i(x, z) f(z) dz` with the
kernel `K` of `I_{B*}` is defined for every `x ∈ B_1` and `f ∈ L^q(B_1)`, `q > d`, and bounded by
`A ‖f‖_{L^q}`: the kernel is dominated by the truncated Riesz majorant `|x - z|^{1-d}`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.NeumannForms

open PDE

variable {d : ℕ}

/-- The scalar inward operator on the ball `B_R(c)`. -/
noncomputable def inwardScalar (c : Vec d) (R : ℝ) (θ : Vec d → ℝ) (i : Fin d) (f : Vec d → ℝ)
    (x : Vec d) : ℝ :=
  ∫ z in euclideanBall c R, inwardKernel θ x z i * f z

/-- The kernel is dominated by the truncated Riesz majorant on the unit ball. -/
theorem abs_inwardKernel_le_majorant (hd : 2 ≤ d) {θ : Vec d → ℝ} (hθ : Continuous θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) {M : ℝ} (hM : ∀ y, |θ y| ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ euclideanBall (0 : Vec d) 1, ∀ z ∈ euclideanBall (0 : Vec d) 1,
      ∀ i : Fin d, |inwardKernel θ x z i| ≤ A * DeRham.truncatedRayMajorant (d := d) 3 (x - z) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ⟨2 * 4 ^ (k + 1) * M, by positivity, fun x hx z hz i => ?_⟩
  have hG0 := DeRham.truncatedRayMajorant_nonneg (d := k + 2) 3 (x - z)
  by_cases hxz : x = z
  · subst hxz
    have : inwardKernel θ x x i = 0 := by simp [inwardKernel]
    rw [this, abs_zero]
    positivity
  · have hzero : ∀ y ∉ euclideanBall (0 : Vec (k + 2)) 1, θ y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => hy (hθs h)
    have hM' : ∀ y, |θ y| ≤ M / 1 ^ (k + 2) := by simpa using hM
    have h := vecEuclideanNorm_inwardKernel_le hθ one_pos hzero hM' hx hz hxz
    have hq : 0 < vecEuclideanNorm (x - z) := vecEuclideanNorm_pos_iff.mpr (sub_ne_zero.mpr hxz)
    have h3 : vecEuclideanNorm (x - z) < 3 := by
      have hx' := (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).mp hx
      have hz' := (mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).mp hz
      simp only [sub_zero] at hx' hz'
      have := vecEuclideanNorm_add_le x (-z)
      rw [vecEuclideanNorm_neg, ← sub_eq_add_neg] at this
      linarith
    have hmaj : DeRham.truncatedRayMajorant (d := k + 2) 3 (x - z) =
        (vecEuclideanNorm (x - z) ^ (k + 1))⁻¹ := by
      unfold DeRham.truncatedRayMajorant
      rw [indicator_of_mem ((mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)).mpr
        (by simpa only [sub_zero] using h3))]
      rw [show (1 : ℝ) - ((k + 2 : ℕ) : ℝ) = -((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hq.le, Real.rpow_natCast]
    rw [hmaj]
    calc |inwardKernel θ x z i| ≤ vecEuclideanNorm (inwardKernel θ x z) :=
          abs_apply_le_vecEuclideanNorm _ i
      _ ≤ _ := h
      _ = _ := by field_simp

theorem measurable_inwardKernel_apply {θ : Vec d → ℝ} (hθ : Continuous θ) (i : Fin d) :
    Measurable (fun q : Vec d × Vec d => inwardKernel θ q.1 q.2 i) := by
  have hw : StronglyMeasurable (fun q : Vec d × Vec d => inwardWeight θ q.1 q.2) := by
    have hc : Continuous (fun p : (Vec d × Vec d) × ℝ =>
        (1 + p.2) * p.2 ^ (d - 2) * θ (p.1.2 + p.2 • (p.1.2 - p.1.1))) := by fun_prop
    exact hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have : (fun q : Vec d × Vec d => inwardKernel θ q.1 q.2 i) =
      fun q => inwardWeight θ q.1 q.2 * (q.1 i - q.2 i) := by
    funext q
    simp [inwardKernel]
  rw [this]
  exact hw.measurable.mul (by fun_prop)

/-- The conjugate Lebesgue norm of the majorant, for exponents above the dimension. -/
theorem memLp_majorant (hd : 2 ≤ d) {q : ℝ} (hq : (d : ℝ) < q) :
    1 < q ∧ MemLp (DeRham.truncatedRayMajorant (d := d) 3) (ENNReal.ofReal (Real.conjExponent q))
      volume := by
  have hq1 : 1 < q := by
    have := (show (2 : ℝ) ≤ d by exact_mod_cast hd); linarith
  have hconj := Real.HolderConjugate.conjExponent hq1
  refine ⟨hq1, DeRham.memLp_truncatedRayMajorant (by omega) (by norm_num) hconj.symm.pos ?_⟩
  rw [Real.conjExponent, ← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hq1)]
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  nlinarith

/-- A kernel dominated by the truncated Riesz majorant, integrated against `L^q(B_1)`, `q > d`. -/
theorem lintegral_majorant_kernel_le (hd : 2 ≤ d) {q : ℝ} (hq : (d : ℝ) < q) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (x : Vec d) {K : Vec d → ℝ} (hK : AEStronglyMeasurable K (volumeOn (euclideanBall (0 : Vec d) 1)))
    (hbd : ∀ᵐ z ∂(volumeOn (euclideanBall (0 : Vec d) 1)),
      |K z| ≤ A₀ * DeRham.truncatedRayMajorant (d := d) 3 (x - z))
    {f : Vec d → ℝ} (hf : MemLp f (ENNReal.ofReal q) (volumeOn (euclideanBall (0 : Vec d) 1))) :
    Integrable (fun z => K z * f z) (volumeOn (euclideanBall (0 : Vec d) 1)) ∧
      ∫⁻ z in euclideanBall (0 : Vec d) 1, ‖K z * f z‖ₑ ≤
        (ENNReal.ofReal A₀ * eLpNorm (DeRham.truncatedRayMajorant (d := d) 3)
          (ENNReal.ofReal (Real.conjExponent q)) volume) *
          eLpNorm f (ENNReal.ofReal q) (volumeOn (euclideanBall (0 : Vec d) 1)) := by
  obtain ⟨hq1, hG⟩ := memLp_majorant hd hq
  have hconj := Real.HolderConjugate.conjExponent hq1
  set B := euclideanBall (0 : Vec d) 1 with hB
  set G := DeRham.truncatedRayMajorant (d := d) 3 with hGdef
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent q)) (ENNReal.ofReal q) :=
    hconj.symm.ennrealOfReal
  have hGx : MemLp (fun z => G (x - z)) (ENNReal.ofReal (Real.conjExponent q)) (volumeOn B) := by
    have h := hG.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    exact (h.mono_measure Measure.restrict_le_self)
  have hGxn : eLpNorm (fun z => G (x - z)) (ENNReal.ofReal (Real.conjExponent q)) (volumeOn B) ≤
      eLpNorm G (ENNReal.ofReal (Real.conjExponent q)) volume := by
    have h := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal (Real.conjExponent q))
      hG.aestronglyMeasurable (Measure.measurePreserving_sub_left volume x)
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_of_eq ?_)
    exact h
  have hdom : Integrable (fun z => G (x - z) * |f z|) (volumeOn B) :=
    hGx.integrable_mul hf.norm
  have hbd' : ∀ᵐ z ∂(volumeOn B), ‖K z * f z‖ ≤ A₀ * (G (x - z) * |f z|) := by
    filter_upwards [hbd] with z hz
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  refine ⟨(hdom.const_mul A₀).mono' (hK.mul hf.aestronglyMeasurable) hbd', ?_⟩
  have hG0 : ∀ z, 0 ≤ G (x - z) := fun z => DeRham.truncatedRayMajorant_nonneg 3 _
  have hgf : AEStronglyMeasurable (fun z => G (x - z) • f z) (volumeOn B) :=
    hGx.aestronglyMeasurable.smul hf.aestronglyMeasurable
  calc ∫⁻ z in B, ‖K z * f z‖ₑ
      ≤ ∫⁻ z in B, ENNReal.ofReal A₀ * ‖G (x - z) • f z‖ₑ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbd'] with z hz
        rw [← ofReal_norm, ← ofReal_norm (G (x - z) • f z), ← ENNReal.ofReal_mul hA₀]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hG0 z)]
        simpa only [Real.norm_eq_abs] using hz
    _ = ENNReal.ofReal A₀ * eLpNorm (fun z => G (x - z) • f z) 1 (volumeOn B) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          eLpNorm_one_eq_lintegral_enorm hgf]
    _ ≤ ENNReal.ofReal A₀ * (eLpNorm (fun z => G (x - z)) (ENNReal.ofReal (Real.conjExponent q))
          (volumeOn B) * eLpNorm f (ENNReal.ofReal q) (volumeOn B)) := by
        gcongr
        exact eLpNorm_smul_le_mul_eLpNorm hGx.aestronglyMeasurable hf.aestronglyMeasurable
    _ ≤ _ := by
        rw [← mul_assoc]
        gcongr

/-- Pointwise evaluation of the scalar inward operator on the unit ball at an exponent above the
dimension. -/
theorem inwardScalar_eval_bound (hd : 2 ≤ d) {θ : Vec d → ℝ} (hθ : Continuous θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) {M : ℝ} (hM : ∀ y, |θ y| ≤ M) {q : ℝ}
    (hq : (d : ℝ) < q) (i : Fin d) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ x ∈ euclideanBall (0 : Vec d) 1, ∀ {f : Vec d → ℝ},
      MemLp f (ENNReal.ofReal q) (volumeOn (euclideanBall (0 : Vec d) 1)) →
      IntegrableOn (fun z => inwardKernel θ x z i * f z) (euclideanBall (0 : Vec d) 1) ∧
      ∫⁻ z in euclideanBall (0 : Vec d) 1, ‖inwardKernel θ x z i * f z‖ₑ ≤
        A * eLpNorm f (ENNReal.ofReal q) (volumeOn (euclideanBall (0 : Vec d) 1)) := by
  obtain ⟨A₀, hA₀, hA⟩ := abs_inwardKernel_le_majorant hd hθ hθs hM
  have hq1 : 1 < q := by
    have := (show (2 : ℝ) ≤ d by exact_mod_cast hd); linarith
  have hconj := Real.HolderConjugate.conjExponent hq1
  have hG : MemLp (DeRham.truncatedRayMajorant (d := d) 3) (ENNReal.ofReal (Real.conjExponent q))
      volume := by
    refine DeRham.memLp_truncatedRayMajorant (by omega) (by norm_num) hconj.symm.pos ?_
    rw [Real.conjExponent, ← mul_div_assoc, lt_div_iff₀ (sub_pos.mpr hq1)]
    have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    nlinarith
  refine ⟨ENNReal.ofReal A₀ * eLpNorm (DeRham.truncatedRayMajorant (d := d) 3)
    (ENNReal.ofReal (Real.conjExponent q)) volume,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top, fun x hx f hf => ?_⟩
  set B := euclideanBall (0 : Vec d) 1 with hB
  set G := DeRham.truncatedRayMajorant (d := d) 3 with hGdef
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have : ENNReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent q)) (ENNReal.ofReal q) :=
    hconj.symm.ennrealOfReal
  have hGx : MemLp (fun z => G (x - z)) (ENNReal.ofReal (Real.conjExponent q)) (volumeOn B) := by
    have h := hG.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    exact (h.mono_measure Measure.restrict_le_self)
  have hGxn : eLpNorm (fun z => G (x - z)) (ENNReal.ofReal (Real.conjExponent q)) (volumeOn B) ≤
      eLpNorm G (ENNReal.ofReal (Real.conjExponent q)) volume := by
    have h := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal (Real.conjExponent q)) hG.aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume x)
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_of_eq ?_)
    exact h
  have hmeas : AEStronglyMeasurable (fun z => inwardKernel θ x z i * f z) (volumeOn B) :=
    ((measurable_inwardKernel_apply hθ i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hdom : Integrable (fun z => G (x - z) * |f z|) (volumeOn B) :=
    hGx.integrable_mul hf.norm
  have hbd : ∀ᵐ z ∂(volumeOn B), ‖inwardKernel θ x z i * f z‖ ≤ A₀ * (G (x - z) * |f z|) := by
    filter_upwards [ae_restrict_mem hBm] with z hz
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hA x hx z hz i) (abs_nonneg _)
  refine ⟨(hdom.const_mul A₀).mono' hmeas hbd, ?_⟩
  have hG0 : ∀ z, 0 ≤ G (x - z) := fun z => DeRham.truncatedRayMajorant_nonneg 3 _
  have hgf : AEStronglyMeasurable (fun z => G (x - z) • f z) (volumeOn B) :=
    hGx.aestronglyMeasurable.smul hf.aestronglyMeasurable
  calc ∫⁻ z in B, ‖inwardKernel θ x z i * f z‖ₑ
      ≤ ∫⁻ z in B, ENNReal.ofReal A₀ * ‖G (x - z) • f z‖ₑ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbd] with z hz
        rw [← ofReal_norm, ← ofReal_norm (G (x - z) • f z), ← ENNReal.ofReal_mul hA₀]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hG0 z)]
        simpa only [Real.norm_eq_abs] using hz
    _ = ENNReal.ofReal A₀ * eLpNorm (fun z => G (x - z) • f z) 1 (volumeOn B) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          eLpNorm_one_eq_lintegral_enorm hgf]
    _ ≤ ENNReal.ofReal A₀ * (eLpNorm (fun z => G (x - z)) (ENNReal.ofReal (Real.conjExponent q))
          (volumeOn B) * eLpNorm f (ENNReal.ofReal q) (volumeOn B)) := by
        gcongr
        exact eLpNorm_smul_le_mul_eLpNorm hGx.aestronglyMeasurable hf.aestronglyMeasurable
    _ ≤ _ := by
        rw [← mul_assoc]
        gcongr

theorem aestronglyMeasurable_inwardScalar {θ : Vec d → ℝ} (hθ : Continuous θ) (i : Fin d)
    (c : Vec d) (R : ℝ) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volumeOn (euclideanBall c R))) :
    AEStronglyMeasurable (inwardScalar c R θ i f) volume := by
  have h1 : AEStronglyMeasurable (fun q : Vec d × Vec d => inwardKernel θ q.1 q.2 i * f q.2)
      (volume.prod (volumeOn (euclideanBall c R))) :=
    ((measurable_inwardKernel_apply hθ i).aestronglyMeasurable).mul
      (hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd))
  exact h1.integral_prod_right'

/-- On the unit ball the scalar inward operator maps `L^q` into `L^∞ ⊆ L^q`, `q > d`. -/
theorem memLp_inwardScalar (hd : 2 ≤ d) {θ : Vec d → ℝ} (hθ : Continuous θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) {M : ℝ} (hM : ∀ y, |θ y| ≤ M) {q : ℝ}
    (hq : (d : ℝ) < q) (i : Fin d) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ {f : Vec d → ℝ},
      MemLp f (ENNReal.ofReal q) (volumeOn (euclideanBall (0 : Vec d) 1)) →
      MemLp (inwardScalar 0 1 θ i f) (ENNReal.ofReal q) (volumeOn (euclideanBall (0 : Vec d) 1)) := by
  obtain ⟨A, hA, h⟩ := inwardScalar_eval_bound hd hθ hθs hM hq i
  refine ⟨A, hA, fun {f} hf => ?_⟩
  have hfin : IsFiniteMeasure (volumeOn (euclideanBall (0 : Vec d) 1)) :=
    isFiniteMeasure_restrict.mpr
      (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).volume_lt_top.ne
  refine MemLp.of_bound (aestronglyMeasurable_inwardScalar hθ i 0 1 hf.aestronglyMeasurable).restrict
    (A * eLpNorm f (ENNReal.ofReal q) (volumeOn (euclideanBall (0 : Vec d) 1))).toReal ?_
  filter_upwards [ae_restrict_mem (measurableSet_euclideanBall (0 : Vec d) 1)] with x hx
  have h2 : ‖∫ z in euclideanBall (0 : Vec d) 1, inwardKernel θ x z i * f z‖ₑ ≤
      A * eLpNorm f (ENNReal.ofReal q) (volumeOn (euclideanBall (0 : Vec d) 1)) :=
    (enorm_integral_le_lintegral_enorm _).trans (h x hx hf).2
  rw [← ofReal_norm] at h2
  have h3 := (ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.mul_ne_top hA hf.eLpNorm_ne_top)).mp h2
  unfold inwardScalar
  simpa only [Real.norm_eq_abs] using h3

end IsotropicDrift.Foundations.NeumannForms
