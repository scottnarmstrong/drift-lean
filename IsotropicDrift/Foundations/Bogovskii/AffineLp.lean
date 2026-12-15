/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.DerivativeKernelCZ
public import IsotropicDrift.Foundations.Bogovskii.KernelDuality
public import IsotropicDrift.Foundations.Bogovskii.KernelInterpolation
public import IsotropicDrift.Foundations.Bogovskii.TruncatedDerivativeL2
public import IsotropicDrift.Foundations.Bogovskii.TruncationLimit
import PDEFoundation.Geometry.BoxCenter
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite-exponent bounds for the smooth differentiated affine average

For the top-degree Bogovskiĭ operator and next-to-top degree
skew homotopy. The kernel estimates imply weak type for the cutoff
and its transpose. Interpolation and duality give the bounds below
and above exponent two. Fatou's lemma removes the cutoff on smooth data.
-/

public section

open BoxIntegral MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

namespace IsotropicDrift.Foundations.Bogovskii

open PDE PDE.NewtonWeakType

private theorem isOpen_boxInterior {d : ℕ} (I : Box (Fin d)) : IsOpen (Box.Ioo I) := by
  change IsOpen (Set.univ.pi fun i => Ioo (I.lower i) (I.upper i))
  exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private theorem conjExponent_lt_two {p : ℝ} (hp : 2 < p) :
    Real.conjExponent p < 2 := by
  unfold Real.conjExponent
  exact (div_lt_iff₀ (by linarith : 0 < p - 1)).mpr (by linarith)

private theorem eLpNorm_truncated_kernel_le {d : ℕ} (hd : 0 < d)
    (I : Box (Fin d)) {ℓ : ℝ} (hwidth : ∀ i, I.upper i - I.lower i = ℓ)
    {p : ℝ} (hp : 2 < p) {K : Vec d → Vec d → ℝ} {A M : ℝ} {D : ℝ≥0∞}
    (hK : KernelSourceDifference (I : Set (Vec d)) K A M)
    (hKt : KernelSourceDifference (I : Set (Vec d)) (fun x z => K z x) A M)
    (h₂ : ∀ g : Vec d → ℝ, MemLp g 2 (volumeOn (I : Set (Vec d))) →
      (∫⁻ x in (I : Set (Vec d)), ‖kernelIntegral (I : Set (Vec d)) K g x‖ₑ ^ 2) ≤
        D * ∫⁻ x in (I : Set (Vec d)), ‖g x‖ₑ ^ 2)
    {f : Vec d → ℝ} (hf : MemLp f (ENNReal.ofReal p) (volumeOn (I : Set (Vec d)))) :
    let q := Real.conjExponent p
    let C := 1 + czDilateConst d + D * (2 : ℝ≥0∞) ^ d + 2 * ENNReal.ofReal (hormanderConst d * A)
    let B := ENNReal.ofReal ((2 : ℝ) ^ q * q) *
      ((2 * C) * ENNReal.ofReal ((q - 1)⁻¹) + D * ENNReal.ofReal ((2 - q)⁻¹))
    eLpNorm (kernelIntegral (I : Set (Vec d)) K f) (ENNReal.ofReal p) (volumeOn (I : Set (Vec d))) ≤
      B ^ q⁻¹ * eLpNorm f (ENNReal.ofReal p) (volumeOn (I : Set (Vec d))) := by
  let V : Set (Vec d) := I
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := .conjExponent (by linarith)
  let : IsFiniteMeasure (volumeOn V) := ⟨by
    rw [volumeOn, Measure.restrict_apply_univ]; exact I.measure_coe_lt_top volume⟩
  have h₂t (g : Vec d → ℝ) (hg : MemLp g 2 (volumeOn V)) :
      (∫⁻ x in V, ‖kernelIntegral V (fun x z => K z x) g x‖ₑ ^ 2) ≤
        D * ∫⁻ x in V, ‖g x‖ₑ ^ 2 :=
    lintegral_sq_kernelIntegral_transpose_le I.measurableSet_coe hK.measurable hK.bounded h₂ hg
  apply eLpNorm_kernelIntegral_le_of_transpose I.measurableSet_coe hK.measurable hK.bounded hpq hp.le _ hf
  intro g hgm hgmq
  have hq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hpq.symm.lt.le
  have hgi : IntegrableOn g V := hgmq.integrable hq
  let H := kernelIntegral V (fun x z => K z x) g
  have hHm : AEStronglyMeasurable H (volumeOn V) := (measurable_kernelIntegral V hKt.measurable hgi.aemeasurable).aestronglyMeasurable
  have hq₂ : q < 2 := conjExponent_lt_two hp
  have h := lintegral_rpow_kernelIntegral_le I.measurableSet_coe hKt
    (fun _ hfi _ ht => weakType_kernelIntegral hd I hwidth hKt h₂t hfi ht)
    h₂t hgm hgi hpq.symm.lt hq₂
  rw [lintegral_ofReal_abs_rpow_eq hHm hpq.symm.pos,
    lintegral_ofReal_abs_rpow_eq hgmq.aestronglyMeasurable hpq.symm.pos] at h
  exact (ENNReal.rpow_le_rpow_iff hpq.symm.pos).mp (h.trans_eq (by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hpq.symm.ne_zero, ENNReal.rpow_one]))

/-- Uniform (L^p) control of the differentiated affine average for
smooth compactly supported sources in an equal-side box, at every
finite exponent different from two. The time weight and the source do not affect the constant. -/
theorem exists_eLpNorm_classicalGradient_affineAverage_le {d : ℕ} (hd : 0 < d)
    (I : Box (Fin d)) {ℓ : ℝ} (hwidth : ∀ i, I.upper i - I.lower i = ℓ)
    {c : Vec d} {R : ℝ} (hR : 0 < R) (hI : (I : Set (Vec d)) ⊆ euclideanBall c R)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≠ 2) {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ euclideanBall c R) (i : Fin d) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {a : ℝ → ℝ}, Measurable a →
      (∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) →
      ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ (I : Set (Vec d)) →
      eLpNorm (fun x => classicalGradient (affineAverage (Ioc 0 1) a f θ) x i)
        (ENNReal.ofReal p) (volumeOn (I : Set (Vec d))) ≤
        B * eLpNorm f (ENNReal.ofReal p) (volumeOn (I : Set (Vec d))) := by
  let V : Set (Vec d) := I
  let W := Box.Ioo I
  have hW : IsOpen W := isOpen_boxInterior I
  have hVW : volumeOn V = volumeOn W := Measure.restrict_congr_set (PDE.Box.coe_ae_eq_Ioo I)
  have hVfin : volume V ≠ ⊤ := (I.measure_coe_lt_top volume).ne
  have hWfin : volume W ≠ ⊤ := by
    have he := congrArg (fun μ : Measure (Vec d) => μ univ) hVW
    simp only [volumeOn, Measure.restrict_apply_univ] at he
    rwa [← he]
  let g := fun x => classicalGradient θ x i
  have hg : ContDiff ℝ 1 g :=
    (hθ.fderiv_right (m := 1) (by simp)).clm_apply (contDiff_const (c := basisVec i))
  have hgc : HasCompactSupport g := hθc.fderiv_apply (𝕜 := ℝ) (basisVec i)
  have hgs : tsupport g ⊆ euclideanBall c R :=
    (tsupport_fderiv_apply_subset ℝ (basisVec i)).trans hθs
  obtain ⟨A, _, hKernel⟩ := exists_truncatedRay_kernelSourceDifference hd hR hI hg hgc hgs
  obtain ⟨D, hD, hL2⟩ := exists_lintegral_sq_truncatedRay_le hd hW hWfin hθ hθc i
  let q := if 2 < p then Real.conjExponent p else p
  have hq₁ : 1 < q := by
    dsimp only [q]
    split_ifs with h
    · exact (Real.HolderConjugate.conjExponent hp).symm.lt
    · exact hp
  have hq₀ : 0 < q := by linarith
  have hp₀' : 0 < p := by linarith
  let : IsFiniteMeasure (volumeOn V) := ⟨by
    rw [volumeOn, Measure.restrict_apply_univ]; exact hVfin.lt_top⟩
  let C := 1 + czDilateConst d + D * (2 : ℝ≥0∞) ^ d + 2 * ENNReal.ofReal (hormanderConst d * A)
  have hC : C ≠ ⊤ := by
    have hCZ : czDilateConst d ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) one_pos).isSobolevRegularDomain.volume_lt_top.ne)
    dsimp only [C]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hCZ⟩,
        ENNReal.mul_ne_top hD (ENNReal.pow_ne_top (by norm_num))⟩,
      ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top⟩
  let B := ENNReal.ofReal ((2 : ℝ) ^ q * q) *
      ((2 * C) * ENNReal.ofReal ((q - 1)⁻¹) + D * ENNReal.ofReal ((2 - q)⁻¹))
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC)
      ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top⟩)
  refine ⟨B ^ q⁻¹, ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hq₀.le) hB, ?_⟩
  intro a ha ha₁ f hf hfc hfs
  have hfI : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hfLp : MemLp f (ENNReal.ofReal p) (volumeOn V) :=
    (hf.continuous.memLp_of_hasCompactSupport hfc).restrict V
  let H (ε : ℝ) (x : Vec d) := classicalGradient (affineAverage (Ioc ε 1) a f θ) x i
  have ht (ε : ℝ) (hε : 0 < ε) :
      eLpNorm (H ε) (ENNReal.ofReal p) (volumeOn V) ≤
        B ^ q⁻¹ * eLpNorm f (ENNReal.ofReal p) (volumeOn V) := by
    let K := scalarRayIntegral (d - 1) (truncatedRayWeight ε a) g
    obtain ⟨M, hM, hK, hKt⟩ := hKernel ha ha₁ hε
    have hIoo : W ⊆ V := fun x hx => (Box.Ioo_subset_coe I) hx
    have h₂ (v : Vec d → ℝ) (hv : MemLp v 2 (volumeOn V)) :
        (∫⁻ x in V, ‖kernelIntegral V K v x‖ₑ ^ 2) ≤ D * ∫⁻ x in V, ‖v x‖ₑ ^ 2 := by
      have hv' : MemLp v 2 (volumeOn W) := hVW ▸ hv
      have hL := hL2 ha ha₁ hε hM
        (fun x hx z hz => hK.bounded x (hIoo hx) z (hIoo hz)) v hv'
      have he (x : Vec d) : kernelIntegral V K v x = kernelIntegral W K v x := by
        unfold kernelIntegral
        change (∫ z, K x z * v z ∂volumeOn V) = ∫ z, K x z * v z ∂volumeOn W
        rw [hVW]
      change (∫⁻ x, ‖kernelIntegral V K v x‖ₑ ^ 2 ∂volumeOn V) ≤
        D * ∫⁻ x, ‖v x‖ₑ ^ 2 ∂volumeOn V
      simp_rw [he, hVW]
      exact hL
    have hEq : H ε = kernelIntegral V K f := by
      funext x
      change classicalGradient (affineAverage (Ioc ε 1) a f θ) x i = _
      rw [classicalGradient_affineAverage_truncated_eq_ray (by omega : 1 ≤ d) hε ha
        (integrableOn_timeWeight measurableSet_Ioc (Ioc_subset_Ioc_left hε.le) ha ha₁)
        hf.continuous.measurable hfI hθ hθc]
      unfold kernelIntegral
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · apply integral_congr_ae
        exact ae_of_all _ fun z => mul_comm _ _
      · intro z hz
        rw [image_eq_zero_of_notMem_tsupport (fun hh => hz (hfs hh)), mul_zero]
    rw [hEq]
    by_cases h : 2 < p
    · have hq : q = Real.conjExponent p := ite_eq_left h
      simpa only [B, C, hq] using eLpNorm_truncated_kernel_le hd I hwidth h hK hKt h₂ hfLp
    · have hlt : p < 2 := lt_of_le_of_ne (le_of_not_gt h) hp₂
      have hq : q = p := ite_eq_right h
      have hfi : IntegrableOn f V := hfI.integrableOn
      have hmeas : AEStronglyMeasurable (kernelIntegral V K f) (volumeOn V) :=
        (measurable_kernelIntegral V hK.measurable hfi.aemeasurable).aestronglyMeasurable
      have hnorm := lintegral_rpow_kernelIntegral_le I.measurableSet_coe hK
        (fun _ hgi _ ht => weakType_kernelIntegral hd I hwidth hK h₂ hgi ht)
        h₂ hf.continuous.measurable hfi hp hlt
      rw [lintegral_ofReal_abs_rpow_eq hmeas hp₀',
        lintegral_ofReal_abs_rpow_eq hfLp.aestronglyMeasurable hp₀'] at hnorm
      rw [show B = ENNReal.ofReal ((2 : ℝ) ^ p * p) *
        ((2 * C) * ENNReal.ofReal ((p - 1)⁻¹) + D * ENNReal.ofReal ((2 - p)⁻¹)) by simp only [B, hq], hq]
      refine (ENNReal.rpow_le_rpow_iff hp₀').mp (hnorm.trans_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀'.le, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ hp₀'.ne', ENNReal.rpow_one]
  let ε (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have he₀ (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have he : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
      Eventually.of_forall he₀⟩
  have hconv : ∀ᵐ x ∂volumeOn V, Tendsto (fun n => H (ε n) x) atTop (𝓝 (H 0 x)) :=
    ae_of_all _ fun x => (tendsto_classicalGradient_affineAverage_timeTruncation ha ha₁ hf hfc hθ hθc x i).comp he
  have hM (n : ℕ) : AEStronglyMeasurable (H (ε n)) (volumeOn V) :=
    aestronglyMeasurable_of_eLpNorm_ne_top ((ht _ (he₀ n)).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hq₀.le) hB) hfLp.eLpNorm_ne_top))).ne
  have hM₀ : AEStronglyMeasurable (H 0) (volumeOn V) :=
    aestronglyMeasurable_of_tendsto_ae atTop hM hconv
  have hp₀ := (ENNReal.ofReal_pos.mpr hp₀').ne'
  have hnorm (ε : ℝ) (hm : AEStronglyMeasurable (H ε) (volumeOn V)) :
      eLpNorm (H ε) (ENNReal.ofReal p) (volumeOn V) = eLpNorm' (H ε) p (volumeOn V) := by
    rw [eLpNorm_eq_eLpNorm' hp₀ ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp₀'.le]
  change eLpNorm (H 0) (ENNReal.ofReal p) (volumeOn V) ≤ _
  rw [hnorm 0 hM₀]
  refine (Lp.eLpNorm'_lim_le_liminf_eLpNorm' hp₀' hM hconv).trans ?_
  apply liminf_le_of_frequently_le'
  exact Frequently.of_forall (fun n => (hnorm _ (hM n)).symm ▸ ht (ε n) (he₀ n))

end IsotropicDrift.Foundations.Bogovskii
