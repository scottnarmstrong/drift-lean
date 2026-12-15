/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.InwardGradBound
import IsotropicDrift.Foundations.Bogovskii.AffineCurrentL2
import IsotropicDrift.Foundations.Bogovskii.AffineSupport

/-!
# The zero-order term in the commutator

For `f ∈ L^q(B_1)`, `q = 2d`, and `g ∈ C_c^∞(B_1)`, the pairing `∫_B f · A^a(g)` of `f` with the affine
average of weight `(1-s)^{d-2}` is bounded by `C ‖f‖_q ‖g‖_{q'}`. The affine average is the integral against
the scalar kernel `inwardScalarKernel`, dominated by the truncated Riesz majorant; Fubini transfers the
kernel to `f`.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.NeumannForms

open PDE Bogovskii

variable {d : ℕ}

theorem measurable_inwardScalarKernel {θ : Vec d → ℝ} (hθ : Continuous θ) :
    Measurable (fun q : Vec d × Vec d => inwardScalarKernel θ q.1 q.2) := by
  have hc : Continuous (fun p : (Vec d × Vec d) × ℝ =>
      p.2 ^ (d - 2) * θ (p.1.1 + p.2 • (p.1.1 - p.1.2))) := by fun_prop
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem abs_inwardScalarKernel_le_majorant (hd : 2 ≤ d) {θ : Vec d → ℝ} (hθ : Continuous θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) {M : ℝ} (hM : ∀ y, |θ y| ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ euclideanBall (0 : Vec d) 1, ∀ z ∈ euclideanBall (0 : Vec d) 1, x ≠ z →
      |inwardScalarKernel θ x z| ≤ A * DeRham.truncatedRayMajorant (d := d) 3 (x - z) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ⟨2 ^ (k + 1) * M, by positivity, fun x hx z hz hxz => ?_⟩
  have hG0 := DeRham.truncatedRayMajorant_nonneg (d := k + 2) 3 (x - z)
  · have hzero : ∀ y ∉ euclideanBall (0 : Vec (k + 2)) 1, θ y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => hy (hθs h)
    have hM' : ∀ y, |θ y| ≤ M / 1 ^ (k + 2) := by simpa using hM
    have h := abs_inwardScalarKernel_le hθ one_pos hzero hM' hx hz hxz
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
    refine h.trans (le_of_eq ?_)
    field_simp

/-- The zero-order term: `|∫_B f · A^a(g)| ≤ C ‖f‖_q ‖g‖_{q'}`, `q = 2d`. -/
theorem abs_integral_mul_affineAverage_le (hd : 2 ≤ d) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {f g : Vec d → ℝ},
      MemLp f (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall (0 : Vec d) 1)) →
      ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → tsupport g ⊆ euclideanBall (0 : Vec d) 1 →
      Integrable (fun x => f x * affineAverage (Ioc 0 1) (inwardTime d) g θ x)
        (volumeOn (euclideanBall (0 : Vec d) 1)) ∧
      |∫ x in euclideanBall (0 : Vec d) 1, f x *
          affineAverage (Ioc 0 1) (inwardTime d) g θ x| ≤
        C₂ * (eLpNorm f (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall (0 : Vec d) 1))).toReal *
          (eLpNorm g (ENNReal.ofReal (Real.conjExponent (2 * d)))
            (volumeOn (euclideanBall (0 : Vec d) 1))).toReal := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < 2 * (d : ℝ) := by linarith
  have hqd : (d : ℝ) < 2 * d := by linarith
  have : NeZero d := ⟨by omega⟩
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hM' : ∀ y, |θ y| ≤ M := fun y => by simpa only [Real.norm_eq_abs] using hM y
  obtain ⟨A₁, hA₁, hA⟩ := abs_inwardScalarKernel_le_majorant hd hθ.continuous hθs hM'
  set B := euclideanBall (0 : Vec d) 1 with hB
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have hfin : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr
    (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).volume_lt_top.ne
  obtain ⟨-, hG⟩ := memLp_majorant hd hqd
  have hconj := Real.HolderConjugate.conjExponent hq1
  set G := DeRham.truncatedRayMajorant (d := d) 3 with hGdef
  set Cst : ℝ≥0∞ := ENNReal.ofReal A₁ *
    eLpNorm G (ENNReal.ofReal (Real.conjExponent (2 * d))) volume with hCst
  have hCstt : Cst ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.eLpNorm_ne_top
  have hGeven : ∀ w, G (-w) = G w := fun w => by
    simp only [hGdef, DeRham.truncatedRayMajorant]
    by_cases hw : w ∈ euclideanBall (0 : Vec d) 3
    · have : -w ∈ euclideanBall (0 : Vec d) 3 := by
        rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)] at hw ⊢
        simpa [vecEuclideanNorm_neg] using hw
      rw [indicator_of_mem hw, indicator_of_mem this, vecEuclideanNorm_neg]
    · have : -w ∉ euclideanBall (0 : Vec d) 3 := by
        rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num)] at hw ⊢
        simpa [vecEuclideanNorm_neg] using hw
      rw [indicator_of_notMem hw, indicator_of_notMem this]
  refine ⟨Cst.toReal * (eLpNorm (fun _ : Vec d => (1 : ℝ)) (ENNReal.ofReal (2 * d))
    (volumeOn B)).toReal, by positivity, fun {f g} hf hg hgc hgs => ⟨?_, ?_⟩⟩
  · have hai : IntegrableOn (inwardTime d) (Ioc 0 1) := integrableOn_inwardTime d
    have hAsm : ContDiff ℝ (⊤ : ℕ∞) (affineAverage (Ioc 0 1) (inwardTime d) g θ) :=
      contDiff_affineAverage_Ioc (continuous_inwardTime d).measurable hai hg hgc hθ hθc
    have hseg : ∀ y ∈ tsupport θ, ∀ z ∈ tsupport g, segment ℝ y z ⊆ B := fun y hy z hz =>
      (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).convex.segment_subset
        (hθs hy) (hgs hz)
    have hAc := (hasCompactSupport_affineAverage_of_segments hgc hθc hseg (T := Ioc 0 1)
      Subset.rfl (inwardTime d)).1
    have hfin' : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr
      (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).volume_lt_top.ne
    have hconj' := Real.HolderConjugate.conjExponent hq1
    have : ENNReal.HolderConjugate (ENNReal.ofReal (2 * (d : ℝ)))
        (ENNReal.ofReal (Real.conjExponent (2 * d))) := hconj'.ennrealOfReal
    have hAm : MemLp (affineAverage (Ioc 0 1) (inwardTime d) g θ)
        (ENNReal.ofReal (Real.conjExponent (2 * d))) (volumeOn B) :=
      hAsm.continuous.memLp_of_hasCompactSupport hAc
    exact hf.integrable_mul hAm
  set N := eLpNorm f (ENNReal.ofReal (2 * d)) (volumeOn B) with hN
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  have hθi : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hgzero : ∀ z, z ∉ B → g z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun h => hz (hgs h))
  -- the kernel against `f` in the first variable, for every second variable
  have hker : ∀ z ∈ B, Integrable (fun x => inwardScalarKernel θ x z * f x) (volumeOn B) ∧
      ∫⁻ x in B, ‖inwardScalarKernel θ x z * f x‖ₑ ≤ Cst * N := by
    intro z hz
    have hmeas : AEStronglyMeasurable (fun x => inwardScalarKernel θ x z) (volumeOn B) :=
      ((measurable_inwardScalarKernel hθ.continuous).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hbd : ∀ᵐ x ∂(volumeOn B), |inwardScalarKernel θ x z| ≤ A₁ * G (z - x) := by
      filter_upwards [ae_restrict_mem hBm,
        ae_restrict_of_ae ((Set.countable_singleton z).ae_notMem volume)] with x hx hxz
      have := hA x hx z hz (fun h => hxz (by simp [h]))
      rwa [show x - z = -(z - x) by abel, hGeven] at this
    exact lintegral_majorant_kernel_le hd hqd hA₁ z hmeas hbd hf
  set F₂ : Vec d × Vec d → ℝ := fun p => f p.1 * (g p.2 * inwardScalarKernel θ p.1 p.2) with hF₂
  have hF₂meas : AEStronglyMeasurable F₂ ((volumeOn B).prod (volumeOn B)) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((hg.continuous.comp continuous_snd).aestronglyMeasurable.mul
        (measurable_inwardScalarKernel hθ.continuous).aestronglyMeasurable)
  have hF₂int : Integrable F₂ ((volumeOn B).prod (volumeOn B)) := by
    rw [integrable_prod_iff' hF₂meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hBm] with z hz
      refine ((hker z hz).1.const_mul (g z)).congr (ae_of_all _ fun x => ?_)
      simp only [hF₂]
      ring
    · have hmeas : AEStronglyMeasurable (fun z => ∫ x, ‖F₂ (x, z)‖ ∂(volumeOn B)) (volumeOn B) :=
        hF₂meas.norm.prod_swap.integral_prod_right'
      refine Integrable.mono' (hgi.restrict.norm.mul_const (Cst * N).toReal) hmeas
        (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ B
      · have h1 : ∫ x, ‖F₂ (x, z)‖ ∂(volumeOn B) =
            ‖g z‖ * ∫ x, ‖inwardScalarKernel θ x z * f x‖ ∂(volumeOn B) := by
          rw [← integral_const_mul]
          congr 1
          funext x
          simp only [hF₂, norm_mul]
          ring
        have hmk : AEStronglyMeasurable (fun x => inwardScalarKernel θ x z * f x) (volumeOn B) :=
          ((measurable_inwardScalarKernel hθ.continuous).comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable.mul hf.aestronglyMeasurable
        have h2 : ∫ x, ‖inwardScalarKernel θ x z * f x‖ ∂(volumeOn B) ≤ (Cst * N).toReal := by
          rw [integral_norm_eq_lintegral_enorm hmk]
          exact ENNReal.toReal_mono (ENNReal.mul_ne_top hCstt hf.eLpNorm_ne_top) (hker z hz).2
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), h1]
        exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      · simp [hF₂, hgzero z hz]
  have hAae := affineAverage_inwardTime_ae_eq hd hg.continuous.measurable hgi
    hθ.continuous.measurable hθi
  have e1 : (∫ x in B, f x * affineAverage (Ioc 0 1) (inwardTime d) g θ x) =
      ∫ x in B, ∫ z in B, F₂ (x, z) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hAae] with x hx
    rw [hx]
    simp only [hF₂]
    rw [integral_const_mul]
    congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by simp [hgzero z hz])).symm
  have e2 : (∫ x in B, ∫ z in B, F₂ (x, z)) = ∫ z in B, ∫ x in B, F₂ (x, z) :=
    integral_integral_swap hF₂int
  have e3 : ∀ z, (∫ x in B, F₂ (x, z)) = g z * ∫ x in B, inwardScalarKernel θ x z * f x := by
    intro z
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [hF₂]
    ring
  have hH : ∀ z ∈ B, |∫ x in B, inwardScalarKernel θ x z * f x| ≤ (Cst * N).toReal := by
    intro z hz
    have hmk : AEStronglyMeasurable (fun x => inwardScalarKernel θ x z * f x) (volumeOn B) :=
      ((measurable_inwardScalarKernel hθ.continuous).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.mul hf.aestronglyMeasurable
    calc |∫ x in B, inwardScalarKernel θ x z * f x| ≤ ∫ x in B, ‖inwardScalarKernel θ x z * f x‖ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := volumeOn B) (fun x => inwardScalarKernel θ x z * f x)
      _ ≤ (Cst * N).toReal := by
          rw [integral_norm_eq_lintegral_enorm hmk]
          exact ENNReal.toReal_mono (ENNReal.mul_ne_top hCstt hf.eLpNorm_ne_top) (hker z hz).2
  have hgabs : ∫ z in B, |g z| ≤
      (eLpNorm (fun _ : Vec d => (1 : ℝ)) (ENNReal.ofReal (2 * d)) (volumeOn B)).toReal *
        (eLpNorm g (ENNReal.ofReal (Real.conjExponent (2 * d))) (volumeOn B)).toReal := by
    have h1 := abs_integral_mul_le_eLpNorm (μ := volumeOn B) hq1
      (f := fun _ : Vec d => (1 : ℝ)) (h := fun z => |g z|) (memLp_const 1)
      (hg.continuous.abs.memLp_of_hasCompactSupport hgc.abs)
    simp only [one_mul] at h1
    refine le_trans (le_abs_self _) (h1.trans (le_of_eq ?_))
    have : (fun z => |g z|) = fun z => ‖g z‖ := by funext z; simp
    rw [this, eLpNorm_norm _ hg.continuous.aestronglyMeasurable]
  rw [e1, e2]
  simp_rw [e3]
  calc |∫ z in B, g z * ∫ x in B, inwardScalarKernel θ x z * f x|
      ≤ ∫ z in B, |g z| * (Cst * N).toReal := by
        simp only [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hgi.restrict.norm.mul_const _) ?_
        filter_upwards [ae_restrict_mem hBm] with z hz
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hH z hz)
          (norm_nonneg _)
    _ = (∫ z in B, |g z|) * (Cst * N).toReal := by rw [integral_mul_const]
    _ ≤ _ := by
        rw [ENNReal.toReal_mul]
        calc _ ≤ ((eLpNorm (fun _ : Vec d => (1 : ℝ)) (ENNReal.ofReal (2 * d)) (volumeOn B)).toReal *
            (eLpNorm g (ENNReal.ofReal (Real.conjExponent (2 * d))) (volumeOn B)).toReal) *
            (Cst.toReal * N.toReal) :=
              mul_le_mul_of_nonneg_right hgabs (by positivity)
          _ = _ := by ring

/-- **The dual bound for `∂_k S_i f`.** For `f ∈ L^{2d}(B_1)` and `g ∈ C_c^∞(B_1)`,
`|∫_B S_i f · ∂_k g| ≤ C ‖f‖_{2d} ‖g‖_{(2d)'}`. -/
theorem abs_integral_inwardScalar_gradient_le (hd : 2 ≤ d) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall (0 : Vec d) 1) (i k : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f g : Vec d → ℝ},
      MemLp f (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall (0 : Vec d) 1)) →
      ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → tsupport g ⊆ euclideanBall (0 : Vec d) 1 →
      |∫ x in euclideanBall (0 : Vec d) 1, inwardScalar 0 1 θ i f x * classicalGradient g x k| ≤
        C * (eLpNorm f (ENNReal.ofReal (2 * d)) (volumeOn (euclideanBall (0 : Vec d) 1))).toReal *
          (eLpNorm g (ENNReal.ofReal (Real.conjExponent (2 * d)))
            (volumeOn (euclideanBall (0 : Vec d) 1))).toReal := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : 1 < 2 * (d : ℝ) := by linarith
  have hqd : (d : ℝ) < 2 * d := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := abs_integral_mul_gradient_current_le hd hθ hθc hθs i k
  obtain ⟨C₂, hC₂, h₂⟩ := abs_integral_mul_affineAverage_le hd hθ hθc hθs
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {f g} hf hg hgc hgs => ?_⟩
  set B := euclideanBall (0 : Vec d) 1 with hB
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have hfin : IsFiniteMeasure (volumeOn B) := isFiniteMeasure_restrict.mpr
    (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).volume_lt_top.ne
  have hGsm : ContDiff ℝ (⊤ : ℕ∞) (fun z => classicalGradient g z k) :=
    (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hGc : HasCompactSupport (fun z => classicalGradient g z k) := hgc.fderiv_apply ℝ (basisVec k)
  have hGs : tsupport (fun z => classicalGradient g z k) ⊆ B :=
    (tsupport_fderiv_apply_subset ℝ (basisVec k)).trans hgs
  have hdual := integral_mul_inwardScalar hd hθ hθc hθs hqd i hGsm hGc hGs hf
  have hGzero : ∀ x, x ∉ B → classicalGradient g x k = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := fun z => classicalGradient g z k) (fun h => hx (hGs h))
  have h₀ : (∫ x in B, inwardScalar 0 1 θ i f x * classicalGradient g x k) =
      ∫ x, classicalGradient g x k * inwardScalar 0 1 θ i f x := by
    have := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B)
      (f := fun x => classicalGradient g x k * inwardScalar 0 1 θ i f x)
      (fun x hx => by rw [hGzero x hx, zero_mul])
    rw [← this]
    congr 1
    funext x
    ring
  have hae := weightedAffineCurrent_gradient_ae (continuous_inwardTime d) (abs_inwardTime_le d)
    hθ hθc hg hgc i k
  obtain ⟨hI₂, hb₂⟩ := h₂ hf hg hgc hgs
  obtain ⟨hI₁, hb₁⟩ := h₁ hf hg hgc hgs
  have hsplit : (∫ z in B, f z * weightedAffineCurrent (inwardTime d)
      (fun z => classicalGradient g z k) θ z i) =
      (∫ z in B, f z * (if i = k then affineAverage (Ioc 0 1) (inwardTime d) g θ z else 0)) +
      ∫ z in B, f z * classicalGradient
        (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) g θ y i) z k := by
    have hae' : ∀ᵐ z ∂(volumeOn B), weightedAffineCurrent (inwardTime d)
        (fun z => classicalGradient g z k) θ z i =
        (if i = k then affineAverage (Ioc 0 1) (inwardTime d) g θ z else 0) +
          classicalGradient (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s) g θ y i) z k :=
      ae_restrict_of_ae hae
    rw [← integral_add]
    · refine integral_congr_ae ?_
      filter_upwards [hae'] with z hz
      rw [hz, mul_add]
    · by_cases hik : i = k
      · simpa [hik] using hI₂
      · simp [hik]
    · exact hI₁
  rw [h₀, hdual, hsplit]
  rw [abs_neg]
  by_cases hik : i = k
  · subst hik
    simp only [ite_true] at hb₂ ⊢
    calc _ ≤ |∫ z in B, f z * affineAverage (Ioc 0 1) (inwardTime d) g θ z| + |∫ z in B, f z *
          classicalGradient (fun y => weightedAffineCurrent (fun s => (1 - s) * inwardTime d s)
            g θ y i) z i| := abs_add_le _ _
      _ ≤ _ := by
        have := add_le_add hb₂ hb₁
        refine this.trans (le_of_eq ?_)
        ring
  · simp only [hik, ite_false, mul_zero, integral_zero, zero_add]
    refine hb₁.trans ?_
    have hn1 : 0 ≤ (eLpNorm f (ENNReal.ofReal (2 * d)) (volumeOn B)).toReal *
        (eLpNorm g (ENNReal.ofReal (Real.conjExponent (2 * d))) (volumeOn B)).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    nlinarith [mul_nonneg hC₂ hn1]

end IsotropicDrift.Foundations.NeumannForms
