/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorKernel

/-!
# Derivative of the normalized exterior fill

Section 4 of an earlier version. Subtract a constant before differentiating the
normalized average. The resulting classical derivative is bounded by the
inverse depth times the average oscillation on the exact observation ball.
-/

public section

open MeasureTheory Set Metric PDE Filter
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {E : Set (Vec d)} {η : Vec d → ℝ}

private theorem norm_fderiv_div_le {x : Vec d} {f g : Vec d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg₀ : 0 < g x) :
    ‖fderiv ℝ (fun z => f z / g z) x‖ ≤
      (‖fderiv ℝ f x‖ + |f x| / g x * ‖fderiv ℝ g x‖) / g x := by
  let q := fun z => f z / g z
  have hq : DifferentiableAt ℝ q x := by
    simpa only [q, div_eq_mul_inv, Pi.mul_def, Pi.inv_apply] using hf.mul (hg.inv hg₀.ne')
  have hev : ∀ᶠ z in 𝓝 x, 0 < g z :=
    hg.continuousAt.eventually (Ioi_mem_nhds hg₀)
  have hfg : f =ᶠ[𝓝 x] (fun z => q z * g z) := by
    filter_upwards [hev] with z hz
    exact (div_mul_cancel₀ _ hz.ne').symm
  have hprod := hq.hasFDerivAt.mul hg.hasFDerivAt
  have heq := (hprod.congr_of_eventuallyEq hfg).fderiv
  have hsplit : g x • fderiv ℝ q x =
      fderiv ℝ f x - q x • fderiv ℝ g x := eq_sub_of_add_eq' heq.symm
  apply (le_div_iff₀ hg₀).mpr
  change ‖fderiv ℝ q x‖ * g x ≤ _
  rw [mul_comm, ← abs_of_pos hg₀, ← Real.norm_eq_abs, ← norm_smul, hsplit]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs (q x), show q x = f x / g x from rfl, abs_div,
    Real.norm_eq_abs (g x), abs_of_pos hg₀]

/-- A pointwise gradient estimate for E.6 expressed in terms of the local
(L^1) oscillation around any constant. The (L^{3/2}) Poincaré estimate E.1 can
be applied to this oscillation using Hölder's inequality. -/
theorem norm_fderiv_exteriorFill_le {x : Vec d} {u : Vec d → ℝ} (a : ℝ)
    (hne : E.Nonempty) (hE : MeasurableSet E) (hx : x ∉ closure E)
    {K : ℝ≥0} (hlip : LipschitzWith K η) (hη : ContDiff ℝ 1 η)
    (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hone : EqOn η 1 (euclideanBall 0 2)) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal)
    (hD : DifferentiableAt ℝ (exteriorDepth E) x)
    (hu : IntegrableOn u (euclideanBall x (4 * exteriorDepth E x) ∩ E)) :
    DifferentiableAt ℝ (exteriorFill E η u) x ∧
      ‖fderiv ℝ (exteriorFill E η u) x‖ ≤
        (((K : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / exteriorDepth E x) /
          ((θ / (6 : ℝ) ^ d) * (volume (euclideanBall x (3 * exteriorDepth E x))).toReal)) *
          (1 + (θ / (6 : ℝ) ^ d)⁻¹) *
          ∫ y in euclideanBall x (3 * exteriorDepth E x) ∩ E, |u y - a| := by
  classical
  let t := exteriorDepth E x
  let C : ℝ := (K : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / t
  let L : ℝ := θ / (6 : ℝ) ^ d
  let B := euclideanBall x (3 * t)
  let B₄ := euclideanBall x (4 * t)
  let S := B₄ ∩ E
  let V := (volume B).toReal
  let g := exteriorMass E η
  let f := fun z => ∫ y in E, exteriorWeight E η z y * (u y - a)
  let J := ∫ y in B ∩ E, |u y - a|
  have ht : 0 < t := exteriorDepth_pos hne hx
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hV : 0 < V := volume_euclideanBall_toReal_pos _ (by positivity)
  have hLV : 0 < L * V := mul_pos hL hV
  have hmass : L * V ≤ g x := exteriorMass_lower_bound hne hE ht hη.continuous hbounds hone hzero hdens
  have hg₀ := hLV.trans_le hmass
  have hfin : volume S ≠ ⊤ := ne_top_of_le_ne_top
    (volume_euclideanBall_ne_top _ (by positivity)) (measure_mono inter_subset_left)
  have hu' : IntegrableOn (fun y => u y - a) S := by
    simpa only [Pi.sub_def] using hu.sub (integrableOn_const (C := a) hfin)
  have hsub : B ⊆ B₄ := euclideanBall_subset_of_center_norm_add_le
    (by positivity) (by positivity) (by
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
      linarith)
  have hu₃ : IntegrableOn (fun y => u y - a) (B ∩ E) :=
    hu'.mono_set (inter_subset_inter_left _ hsub)
  obtain ⟨hfd, hfder⟩ := norm_fderiv_exteriorWeight_integral_le hne hE ht hlip hη
    hbounds hzero hD hu'
  have hden := norm_fderiv_exteriorWeight_integral_le hne hE ht hlip hη
    hbounds hzero hD (integrableOn_const (C := (1 : ℝ)) hfin)
  simp only [mul_one, abs_one] at hden
  have hgd : DifferentiableAt ℝ g x := hden.1
  have hgder : ‖fderiv ℝ g x‖ ≤ C * V := by
    apply hden.2.trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
    exact ENNReal.toReal_mono (volume_euclideanBall_ne_top _ (by positivity))
      (measure_mono inter_subset_left)
  have hfval : |f x| ≤ J := by
    change |∫ y in E, exteriorWeight E η x y * (u y - a)| ≤ _
    rw [integral_exteriorWeight_mul_eq_inter ht hzero]
    exact abs_integral_exteriorWeight_mul_le hη.continuous hbounds hu₃
  have hJ : 0 ≤ J := (abs_nonneg _).trans hfval
  obtain ⟨δ, hδ, hnear⟩ := exists_lipschitzOnWith_exteriorWeight_near hne ht hlip hzero
  have hball := ball_mem_nhds x hδ
  have hext : (closure E)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
  have hshift : (fun z => exteriorFill E η u z - a) =ᶠ[𝓝 x] (fun z => f z / g z) := by
    filter_upwards [hball, hext, hgd.continuousAt.eventually (Ioi_mem_nhds hg₀)] with z hz hzE hzpos
    have hcut (v : Vec d → ℝ) : (∫ y in E, exteriorWeight E η z y * v y) =
        ∫ y in S, exteriorWeight E η z y * v y := by
      change (∫ y in E, exteriorWeight E η z y * v y) =
        ∫ y in B₄ ∩ E, exteriorWeight E η z y * v y
      rw [← Measure.restrict_restrict (isOpen_euclideanBall _ _).measurableSet]
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [(hnear y).2 hy z hz, zero_mul]
    have hgi : IntegrableOn (exteriorWeight E η z) S := by
      simpa only [mul_one] using integrableOn_exteriorWeight_mul
        hη.continuous hbounds (integrableOn_const (C := (1 : ℝ)) hfin)
    have hgz : g z = ∫ y in S, exteriorWeight E η z y := by
      simpa only [g, exteriorMass, mul_one] using hcut (fun _ => 1)
    have hnum := integrableOn_exteriorWeight_mul (E := E) (x := z) hη.continuous hbounds hu
    have hnuma : f z = (∫ y in S, exteriorWeight E η z y * u y) - g z * a := by
      change (∫ y in E, exteriorWeight E η z y * (u y - a)) = _
      rw [hcut, hgz]
      simp_rw [mul_sub]
      rw [integral_sub hnum (hgi.mul_const a), integral_mul_const]
    rw [exteriorFill, ite_eq_right (show z ∉ closure E from hzE), hcut, hnuma]
    change (∫ y in S, exteriorWeight E η z y * u y) / g z - a = _
    field_simp
  have hq : DifferentiableAt ℝ (fun z => f z / g z) x := by
    simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_apply] using hfd.mul (hgd.inv hg₀.ne')
  have hd := hq.hasFDerivAt.congr_of_eventuallyEq hshift
  have hfill := (hasFDerivAt_sub_const_iff a).mp hd
  refine ⟨hfill.differentiableAt, ?_⟩
  rw [hfill.fderiv]
  refine (norm_fderiv_div_le (f := f) (g := g) hfd hgd hg₀).trans ?_
  have hvaldiv : |f x| / g x ≤ J / (L * V) :=
    (div_le_div_of_nonneg_right hfval hg₀.le).trans (div_le_div_of_nonneg_left hJ hLV hmass)
  calc
    _ ≤ (C * J + J / (L * V) * (C * V)) / (L * V) := by
      have hnum : ‖fderiv ℝ f x‖ + |f x| / g x * ‖fderiv ℝ g x‖ ≤
          C * J + J / (L * V) * (C * V) :=
        add_le_add hfder (mul_le_mul hvaldiv hgder (norm_nonneg _) (div_nonneg hJ hLV.le))
      exact (div_le_div_of_nonneg_right hnum hg₀.le).trans
        (div_le_div_of_nonneg_left (by positivity) hLV hmass)
    _ = C / (L * V) * (1 + L⁻¹) * J := by field_simp [hL.ne', hV.ne']

end IsotropicDrift.Foundations.Extension
