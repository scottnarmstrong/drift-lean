/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineCurrent
public import IsotropicDrift.Foundations.Bogovskii.AffineL2
public import IsotropicDrift.Foundations.Bogovskii.AffineSupport
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Smooth Bogovskiĭ current and its (L^2) derivative bounds

Section 2 of an earlier version and Section 11 of an earlier version.
The coordinate moments of the densities express the displacement
factor, and the derivative estimates apply to both terms.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE IsotropicDrift.Foundations.DeRham

private theorem integrableOn_one : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
  integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem contDiff_mul_coord {d : ℕ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => f x * x i) :=
  hf.mul (contDiff_apply ℝ ℝ i)

/-- Compact smooth input and centre densities give a smooth current
in every coordinate. -/
theorem contDiff_weightedAffineCurrent_apply {d : ℕ} {f θ : Vec d → ℝ}
    {a : ℝ → ℝ} (ham : Measurable a) (hai : IntegrableOn a (Ioc 0 1))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => weightedAffineCurrent a f θ x i) :=
  (contDiff_affineAverage_Ioc ham hai hf hfc (contDiff_mul_coord hθ i)
    hθc.mul_right).sub
    (contDiff_affineAverage_Ioc ham hai (contDiff_mul_coord hf i)
      hfc.mul_right hθ hθc)

/-- Each component of a smooth affine current has compact support
inside the solve domain whenever it contains the endpoint segments. -/
theorem hasCompactSupport_weightedAffineCurrent_apply_of_segments {d : ℕ}
    {U : Set (Vec d)} {f θ : Vec d → ℝ}
    (a : ℝ → ℝ) (hf : HasCompactSupport f) (hθ : HasCompactSupport θ)
    (hseg : ∀ y ∈ tsupport θ, ∀ z ∈ tsupport f, segment ℝ y z ⊆ U) (i : Fin d) :
    HasCompactSupport (fun x => weightedAffineCurrent a f θ x i) ∧
    tsupport (fun x => weightedAffineCurrent a f θ x i) ⊆ U := by
  have hθ' : tsupport (fun x => θ x * x i) ⊆ tsupport θ :=
    tsupport_mul_subset_left
  have hf' : tsupport (fun x => f x * x i) ⊆ tsupport f :=
    tsupport_mul_subset_left
  obtain ⟨h₁c, h₁⟩ := hasCompactSupport_affineAverage_of_segments hf hθ.mul_right
    (fun y hy z hz => hseg y (hθ' hy) z hz) (T := Ioc 0 1) Subset.rfl a
  obtain ⟨h₂c, h₂⟩ := hasCompactSupport_affineAverage_of_segments hf.mul_right hθ
    (fun y hy z hz => hseg y hy z (hf' hz)) (T := Ioc 0 1) Subset.rfl a
  exact ⟨h₁c.sub h₂c, (tsupport_sub _ _).trans (union_subset h₁ h₂)⟩

/-- The (L^2) derivative bound for a smooth affine current, with the
source moment made explicit. On a bounded support the moment costs
only the radius of the enclosing ball. -/
theorem eLpNorm_classicalGradient_weightedAffineCurrent_apply_le {d : ℕ} {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (i j : Fin d)
    {a : ℝ → ℝ} (ham : Measurable a) (hai : IntegrableOn a (Ioc 0 1))
    (ha : ∀ s ∈ Ioc 0 1, |a s| ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      eLpNorm (fun x => classicalGradient (fun y => weightedAffineCurrent a f θ y i) x j) 2 volume ≤
        C * ((eLpNorm f 2 volume + eLpNorm f 1 volume) +
          (eLpNorm (fun z => f z * z i) 2 volume + eLpNorm (fun z => f z * z i) 1 volume)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := eLpNorm_classicalGradient_affineAverage_Ioc_le
    (contDiff_mul_coord hθ i) hθc.mul_right j
  obtain ⟨C₂, hC₂, h₂⟩ := eLpNorm_classicalGradient_affineAverage_Ioc_le hθ hθc j
  refine ⟨C₁ + C₂, ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩, ?_⟩
  intro f hf hfc
  let H₁ := affineAverage (Ioc 0 1) a f (fun y => θ y * y i)
  let H₂ := affineAverage (Ioc 0 1) a (fun z => f z * z i) θ
  have hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁ :=
    contDiff_affineAverage_Ioc ham hai hf hfc (contDiff_mul_coord hθ i)
      hθc.mul_right
  have hH₂ : ContDiff ℝ (⊤ : ℕ∞) H₂ :=
    contDiff_affineAverage_Ioc ham hai (contDiff_mul_coord hf i)
      hfc.mul_right hθ hθc
  have hL (x : Vec d) : classicalGradient (fun y => weightedAffineCurrent a f θ y i) x j =
      classicalGradient H₁ x j - classicalGradient H₂ x j := by
    change (fderiv ℝ (H₁ - H₂) x) (basisVec j) = _
    rw [fderiv_sub (hH₁.differentiable (by simp) x) (hH₂.differentiable (by simp) x)]
    rfl
  have hB₁ := h₁ ham hai ha hf hfc
  have hB₂ := h₂ ham hai ha (contDiff_mul_coord hf i) hfc.mul_right
  simp_rw [hL]
  refine (eLpNorm_sub_le (μ := volume) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  refine (add_le_add hB₁ hB₂).trans ?_
  rw [mul_add (C₁ + C₂)]
  exact add_le_add (mul_le_mul_left (le_self_add : C₁ ≤ C₁ + C₂) _)
    (mul_le_mul_left (le_add_self : C₂ ≤ C₁ + C₂) _)

/-- Compact smooth input and centre densities give a smooth current
in every coordinate. -/
theorem contDiff_affineCurrent_apply {d : ℕ} {f θ : Vec d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => affineCurrent f θ x i) :=
  contDiff_weightedAffineCurrent_apply measurable_const integrableOn_one hf hfc hθ hθc i

/-- Compact endpoint supports and their connecting segments constrain
the support of every current component. -/
theorem hasCompactSupport_affineCurrent_apply_of_segments {d : ℕ}
    {U : Set (Vec d)} {f θ : Vec d → ℝ}
    (hf : HasCompactSupport f) (hθ : HasCompactSupport θ)
    (hseg : ∀ y ∈ tsupport θ, ∀ z ∈ tsupport f, segment ℝ y z ⊆ U) (i : Fin d) :
    HasCompactSupport (fun x => affineCurrent f θ x i) ∧
    tsupport (fun x => affineCurrent f θ x i) ⊆ U :=
  hasCompactSupport_weightedAffineCurrent_apply_of_segments (fun _ => 1) hf hθ hseg i

/-- Restricting to a set containing the support preserves the seminorm. -/
theorem eLpNorm_eq_restrict_of_tsupport_subset {d : ℕ} {U : Set (Vec d)}
    (hU : MeasurableSet U) {f : Vec d → ℝ} (hf : tsupport f ⊆ U) (p : ℝ≥0∞) :
    eLpNorm f p volume = eLpNorm f p (volume.restrict U) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU]
  congr 1
  ext x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun hx' => hx (hf hx'))]

/-- A coordinate moment costs only the coordinate bound of the support. -/
theorem eLpNorm_mul_coord_le {d : ℕ} {U : Set (Vec d)} {M : ℝ}
    (hM : 0 ≤ M) (hU : ∀ x ∈ U, ∀ i, |x i| ≤ M) {f : Vec d → ℝ}
    (hf : Continuous f) (hfs : tsupport f ⊆ U) (p : ℝ≥0∞) (i : Fin d) :
    eLpNorm (fun x => f x * x i) p volume ≤ ENNReal.ofReal M * eLpNorm f p volume := by
  rw [← Real.norm_of_nonneg hM, ofReal_norm, ← eLpNorm_const_smul]
  apply eLpNorm_mono (hf.mul (continuous_apply i)).aestronglyMeasurable
  intro x
  by_cases hx : x ∈ U
  · simp only [Pi.mul_apply, Pi.smul_apply]
    rw [norm_mul, norm_smul, Real.norm_of_nonneg hM, Real.norm_eq_abs (x i), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hU x hx i) (norm_nonneg _)
  · have hx0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' => hx (hfs hx'))
    simp [hx0]

/-- For a fixed bounded source region, the (L^2) derivative of
the affine current is controlled by the (L^2) norm alone. -/
theorem eLpNorm_classicalGradient_weightedAffineCurrent_apply_le_of_tsupport {d : ℕ}
    {U : Set (Vec d)} (hU : MeasurableSet U) (hUfin : volume U ≠ ⊤)
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x ∈ U, ∀ i, |x i| ≤ M)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (i j : Fin d)
    {a : ℝ → ℝ} (ham : Measurable a) (hai : IntegrableOn a (Ioc 0 1))
    (ha : ∀ s ∈ Ioc 0 1, |a s| ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ U →
      eLpNorm (fun x => classicalGradient (fun y => weightedAffineCurrent a f θ y i) x j) 2 volume ≤
        C * eLpNorm f 2 (volume.restrict U) := by
  obtain ⟨A, hA, hbound⟩ := eLpNorm_classicalGradient_weightedAffineCurrent_apply_le hθ hθc i j ham hai ha
  let L := (volume U) ^ (1 / 2 : ℝ)
  let K := ENNReal.ofReal M
  have hL : L ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hUfin
  have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨A * (1 + K) * (1 + L), ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hA (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hK⟩))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hL⟩), ?_⟩
  intro f hf hfc hfs
  have hnorm₁ : eLpNorm f 1 volume ≤ L * eLpNorm f 2 volume := by
    rw [eLpNorm_eq_restrict_of_tsupport_subset hU hfs 1,
      eLpNorm_eq_restrict_of_tsupport_subset hU hfs 2, mul_comm]
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hf.continuous.aestronglyMeasurable
    simpa only [ENNReal.toReal_one, ENNReal.toReal_ofNat, Measure.restrict_apply_univ,
      one_div_one, (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2), L] using h
  have hnorm₂ (p : ℝ≥0∞) :
      eLpNorm (fun z => f z * z i) p volume ≤ K * eLpNorm f p volume :=
    eLpNorm_mul_coord_le hM hUM hf.continuous hfs p i
  refine (hbound hf hfc).trans ?_
  calc
    _ ≤ A * ((eLpNorm f 2 volume + L * eLpNorm f 2 volume) +
      (K * eLpNorm f 2 volume + K * (L * eLpNorm f 2 volume))) :=
      mul_le_mul_right (add_le_add (add_le_add le_rfl hnorm₁)
        (add_le_add (hnorm₂ _) ((hnorm₂ _).trans (mul_le_mul_right hnorm₁ K)))) A
    _ = _ := by
      rw [← eLpNorm_eq_restrict_of_tsupport_subset hU hfs 2]
      ring

/-- Uniform (L²) bounds for the smooth unweighted Bogovskiĭ operator on
a fixed bounded source region. -/
theorem eLpNorm_classicalGradient_affineCurrent_apply_le_of_tsupport {d : ℕ}
    {U : Set (Vec d)} (hU : MeasurableSet U) (hUfin : volume U ≠ ⊤)
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x ∈ U, ∀ i, |x i| ≤ M)
    {θ : Vec d → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (i j : Fin d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ U →
      eLpNorm (fun x => classicalGradient (fun y => affineCurrent f θ y i) x j) 2 volume ≤
        C * eLpNorm f 2 (volume.restrict U) :=
  eLpNorm_classicalGradient_weightedAffineCurrent_apply_le_of_tsupport hU hUfin hM hUM
    hθ hθc i j measurable_const integrableOn_one (fun _ _ => by norm_num)

end IsotropicDrift.Foundations.Bogovskii
