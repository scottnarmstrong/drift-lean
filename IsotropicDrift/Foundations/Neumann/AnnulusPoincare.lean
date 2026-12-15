/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.AnnulusGeometry
public import IsotropicDrift.Foundations.Neumann.Cover
public import PDEFoundation.Sobolev.H1.Affine
public import PDEFoundation.Sobolev.Trace.Density.Atlas
public import PDEFoundation.Sobolev.Trace.Chart.AtlasPartition
public import PDEFoundation.Measure.NormalizedLpTendsto

/-!
# Scale-invariant Poincaré for round annuli

Section 7 of an earlier version, uses the Poincaré
inequality on each fixed annular template, scaled by its physical radius.
-/

@[expose] public section

open MeasureTheory PDE Set Filter
open scoped ENNReal Pointwise Topology

namespace IsotropicDrift.Foundations.Neumann

variable {d : ℕ} {U : Set (Vec d)}

private theorem tendsto_sq_integral
    {f : Vec d → ℝ} {F : ℕ → Vec d → ℝ}
    (hf : MemL2On U f) (hF : ∀ n, MemL2On U (F n))
    (h : Tendsto (fun n => eLpNorm (F n - f) 2 (volumeOn U)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in U, (F n x) ^ 2) atTop (𝓝 (∫ x in U, (f x) ^ 2)) := by
  have hnorm := tendsto_eLpNorm_of_tendsto_sub (by norm_num)
    (fun n => (hF n).aestronglyMeasurable) hf.aestronglyMeasurable hf.eLpNorm_ne_top h
  have hreal := (ENNReal.tendsto_toReal hf.eLpNorm_ne_top).comp hnorm
  simpa only [Function.comp_def, toReal_eLpNorm_two_sq_eq_integral_sq hf,
    fun n => toReal_eLpNorm_two_sq_eq_integral_sq (hF n)] using hreal.pow 2

private theorem tendsto_centered_sq_integral
    (hUpos : 0 < volume U) (hUtop : volume U < ∞)
    {f : Vec d → ℝ} {F : ℕ → Vec d → ℝ}
    (hf : MemL2On U f) (hF : ∀ n, MemL2On U (F n))
    (h : Tendsto (fun n => eLpNorm (F n - f) 2 (volumeOn U)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in U, (F n x - integralAverage U (F n)) ^ 2) atTop
      (𝓝 (∫ x in U, (f x - integralAverage U f) ^ 2)) := by
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hUtop.ne
  let : IsProbabilityMeasure (normalizedVolumeOn U) :=
    isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hUpos hUtop
  have hnorm := tendsto_eLpMeanNormOn_sub_zero_of_tendsto_eLpNormOn_sub_zero hUpos hUtop h
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) (normalizedVolumeOn U) :=
    (hF n).aestronglyMeasurable.smul_measure _
  have hfi : Integrable f (normalizedVolumeOn U) :=
    (hf.integrable (by norm_num)).smul_measure (ENNReal.inv_ne_top.mpr hUpos.ne')
  have hc := tendsto_eLpNorm_centered_sub_zero (p := 2) (by norm_num) (by norm_num) hFm hfi hnorm
  have hc' :
      Tendsto (fun n => eLpMeanNormOn U 2
        ((fun x => F n x - integralAverage U (F n)) - (fun x => f x - integralAverage U f)))
        atTop (𝓝 0) := by
    simpa only [integral_normalizedVolumeOn_eq_integralAverage, eLpMeanNormOn, Pi.sub_def] using hc
  have hcu := tendsto_eLpNormOn_sub_zero_of_tendsto_eLpMeanNormOn_sub_zero hUpos hUtop hc'
  exact tendsto_sq_integral (hf.sub (memLp_const _)) (fun n => (hF n).sub (memLp_const _)) hcu

private theorem tendsto_gradient_energy
    {f : Vec d → Vec d} {F : ℕ → Vec d → Vec d}
    (hf : GradMemLpOn U 2 f) (hF : ∀ n, GradMemLpOn U 2 (F n))
    (h : Tendsto (fun n => euclideanFieldELpNormOn U 2 (F n - f)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in U, vecNormSq (F n x)) atTop
      (𝓝 (∫ x in U, vecNormSq (f x))) := by
  have hdiff (n : ℕ) (x : Vec d) :
      ‖vecEuclideanNorm (F n x) - vecEuclideanNorm (f x)‖ ≤
        ‖vecEuclideanNorm ((F n - f) x)‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (vecEuclideanNorm_nonneg _),
      Pi.sub_apply, abs_le]
    have h₁ := vecEuclideanNorm_add_le (F n x - f x) (f x)
    have h₂ := vecEuclideanNorm_add_le (f x - F n x) (F n x)
    rw [sub_add_cancel] at h₁ h₂
    rw [vecEuclideanNorm_sub_comm (f x) (F n x)] at h₂
    exact ⟨by linarith only [h₂], by linarith only [h₁]⟩
  have ht : Tendsto (fun n => eLpNorm
      ((fun x => vecEuclideanNorm (F n x)) - fun x => vecEuclideanNorm (f x))
      2 (volumeOn U)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun n =>
        eLpNorm_mono ((hF n).memLp_vecEuclideanNorm.aestronglyMeasurable.sub
          hf.memLp_vecEuclideanNorm.aestronglyMeasurable) (hdiff n))
  simpa only [vecEuclideanNorm_sq] using
    tendsto_sq_integral hf.memLp_vecEuclideanNorm (fun n => (hF n).memLp_vecEuclideanNorm) ht

/-- A centered smooth Poincaré estimate passes to the energy space by strong
Sobolev density. This also applies to the corner domains in Section 4 of an earlier version. -/
theorem centered_poincare_of_smooth_density
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUn : U.Nonempty)
    (happrox : ∀ w : W1pFunction U (ENNReal.ofReal 2), TraceLane.ApproxW1p U 2 w) {C : ℝ}
    (hS : ∀ u : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) u →
      ∫ x in U, (u x - integralAverage U u) ^ 2 ≤
        C * ∫ x in U, vecNormSq (classicalGradient u x))
    (u : H1Function U) :
    ∫ x in U, (u x - integralAverage U u) ^ 2 ≤
      C * ∫ x in U, vecNormSq (u.grad x) := by
  let u' : W1pFunction U (ENNReal.ofReal 2) := {
    toFun := u.toFun
    grad := u.grad
    memLp := by simpa only [ENNReal.ofReal_ofNat] using u.memL2
    gradMemLp := by simpa only [ENNReal.ofReal_ofNat] using u.gradMemL2
    hasWeakGradient := u.hasWeakGradient }
  choose F hF hdist using fun k : ℕ => happrox u' ((k : ℝ≥0∞)⁻¹)
    (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k))
  have htt :
      Tendsto (fun k => w1pPairNorm U 2 (F k - u.toFun)
        (classicalGradient (F k) - u.grad)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) (fun k => ?_)
    exact (hdist k).le
  have htF : Tendsto (fun k => eLpNorm (F k - u.toFun) 2 (volumeOn U)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htt (fun _ => bot_le)
    intro k
    unfold w1pPairNorm
    rw [ENNReal.ofReal_ofNat]
    exact le_add_right le_rfl
  have htG : Tendsto (fun k => euclideanFieldELpNormOn U 2
      (classicalGradient (F k) - u.grad)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htt (fun _ => bot_le)
    intro k
    unfold w1pPairNorm euclideanFieldELpNormOn eLpNormOn
    rw [ENNReal.ofReal_ofNat]
    exact le_add_left le_rfl
  let v (k : ℕ) := H1Function.ofContDiffOnIsSobolevRegularDomain
    ⟨hUo.measurableSet, PDE.Bornology.IsBounded.isBoundedDomain hUb⟩
    ((hF k).of_le (by simp) : ContDiff ℝ 1 (F k))
  exact le_of_tendsto_of_tendsto'
    (tendsto_centered_sq_integral (hUo.measure_pos volume hUn) hUb.measure_lt_top
      u.memL2 (fun k => (v k).memL2) htF)
    ((tendsto_gradient_energy u.gradMemL2 (fun k => (v k).gradMemL2) htG).const_mul C)
    (fun k => hS (F k) (hF k))

/-- On a fixed round annulus, the Poincaré constant is independent of the
function. This is the unit-template estimate before translating and scaling. -/
private theorem exists_centered_poincare_on_roundAnnulus_zero
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1Function (roundAnnulus (0 : Vec d) a b),
      ∫ x in roundAnnulus 0 a b, (u x - integralAverage (roundAnnulus 0 a b) u) ^ 2 ≤
        C * ∫ x in roundAnnulus 0 a b, vecNormSq (u.grad x) := by
  let U := roundAnnulus (0 : Vec d) a b
  have hb := ha.trans hab
  have hs := roundAnnulus_subset_ball (0 : Vec d) a hb
  have hUb : Bornology.IsBounded U :=
    (isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) hb).isBoundedDomain.isBounded.subset hs
  have hUn := roundAnnulus_nonempty (by omega : 0 < d) (0 : Vec d) ha.le hab
  obtain ⟨N, V, B, hUnion, hVo, hB⟩ := exists_annulus_cap_cover (d := d) ha.le hab
  obtain ⟨C, hC, hS⟩ := exists_smooth_poincare_of_finite_star_cover hUb hUn
    (isPreconnected_roundAnnulus hd (0 : Vec d) ha.le) hUnion hVo (fun i => (hB i).1)
    (fun i => (hB i).2.1) (fun i => (hB i).2.2.1) (fun i => (hB i).2.2.2)
    (fun {_} hx {_} hy => hasEuclideanDiameterLE_euclideanBall (0 : Vec d) hb (hs hx) (hs hy))
  cases d with
  | zero => omega
  | succ n =>
    have hUo := isOpen_roundAnnulus (0 : Vec (n+1)) a b
    obtain ⟨A⟩ := TraceLane.exists_traceAtlas hUo hUb (hasC1Boundary_roundAnnulus 0 ha hab)
    exact ⟨C, hC, centered_poincare_of_smooth_density hUo hUb hUn
      (TraceLane.exists_approxW1p hUo hUb A (p := 2) (by norm_num)) hS⟩

/-- Translating a centered round annulus moves its center. -/
theorem translate_roundAnnulus (z : Vec d) (a b : ℝ) :
    translateSet z (roundAnnulus (0 : Vec d) a b) = roundAnnulus z a b := by
  ext x
  rw [mem_translateSet_iff_sub_mem]
  simp only [roundAnnulus, mem_ofPred_eq, sub_zero]

/-- Positive dilation multiplies both radii of a centered round annulus. -/
theorem smul_roundAnnulus_zero {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    r • roundAnnulus (0 : Vec d) a b = roundAnnulus 0 (r*a) (r*b) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change a < vecEuclideanNorm (y - 0) ∧ vecEuclideanNorm (y - 0) < b at hy
    change r*a < vecEuclideanNorm (r • y - 0) ∧ vecEuclideanNorm (r • y - 0) < r*b
    rw [sub_zero] at hy
    rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos hr]
    exact ⟨mul_lt_mul_of_pos_left hy.1 hr, mul_lt_mul_of_pos_left hy.2 hr⟩
  · intro hx
    refine ⟨r⁻¹ • x, ?_, by
      change r • (r⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
    change r*a < vecEuclideanNorm (x - 0) ∧ vecEuclideanNorm (x - 0) < r*b at hx
    change a < vecEuclideanNorm (r⁻¹ • x - 0) ∧ vecEuclideanNorm (r⁻¹ • x - 0) < b
    rw [sub_zero] at hx
    rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
    exact ⟨(lt_div_iff₀ hr).2 (by simpa only [mul_comm a r] using hx.1),
      (div_lt_iff₀ hr).2 (by simpa only [mul_comm b r] using hx.2)⟩

private theorem transport_h1 {A B : Set (Vec d)} (h : A = B) (u : H1Function A) :
    ∃ v : H1Function B, v.toFun = u.toFun ∧ v.grad = u.grad := by
  subst B
  exact ⟨u, rfl, rfl⟩

private theorem integralAverage_const_mul (c : ℝ) (f : Vec d → ℝ) :
    integralAverage U (fun x => c * f x) = c * integralAverage U f := by
  rw [integralAverage, integralAverage, integral_const_mul]
  ring

/-- Dilation multiplies a squared centered Poincaré constant by the square
of the dilation factor. -/
theorem centered_poincare_dilate {C : ℝ}
    (h : ∀ u : H1Function U, ∫ x in U, (u x - integralAverage U u) ^ 2 ≤
      C * ∫ x in U, vecNormSq (u.grad x))
    {r : ℝ} (hr : 0 < r) (u : H1Function (r • U)) :
    ∫ x in r • U, (u x - integralAverage (r • U) u) ^ 2 ≤
      C * r ^ 2 * ∫ x in r • U, vecNormSq (u.grad x) := by
  have hset : r⁻¹ • (r • U) = U := by
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  obtain ⟨v, hv, hG⟩ := transport_h1 hset (u.dilate (inv_pos.mpr hr))
  have hv' : v.toFun = fun x => r⁻¹ * u (r • x) := by
    rw [hv]
    funext x
    rw [H1Function.dilate_toFun, inv_inv]
  have hG' : v.grad = fun x => u.grad (r • x) := by
    rw [hG]
    funext x
    rw [H1Function.dilate_grad, inv_inv]
  have hm :
      integralAverage U (fun x => u (r • x)) = integralAverage (r • U) u := by
    have hh := integralAverage_comp_inv_smul_smul_set_of_pos (inv_pos.mpr hr) (r • U) u.toFun
    rw [hset, inv_inv] at hh
    exact hh
  have hp := h v
  change (∫ x in U, (v.toFun x - integralAverage U v.toFun) ^ 2) ≤
    C * ∫ x in U, vecNormSq (v.grad x) at hp
  rw [hv', hG', integralAverage_const_mul, hm] at hp
  have hL : (fun x => (r⁻¹ * u (r • x) - r⁻¹ * integralAverage (r • U) u) ^ 2) =
      fun x => (r⁻¹) ^ 2 * (u (r • x) - integralAverage (r • U) u) ^ 2 := by
    funext x
    ring
  rw [hL, integral_const_mul,
    (show (∫ x in U, (u (r • x) - integralAverage (r • U) u) ^ 2) =
      (r ^ d)⁻¹ * ∫ x in r • U, (u x - integralAverage (r • U) u) ^ 2 from
        setIntegral_comp_smul_of_pos hr U (fun x => (u x - integralAverage (r • U) u) ^ 2)),
    (show (∫ x in U, vecNormSq (u.grad (r • x))) =
      (r ^ d)⁻¹ * ∫ x in r • U, vecNormSq (u.grad x) from
        setIntegral_comp_smul_of_pos hr U (fun x => vecNormSq (u.grad x)))] at hp
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ r ^ 2 * r ^ d by positivity)
  calc
    _ = (r ^ 2 * r ^ d) * ((r⁻¹) ^ 2 * ((r ^ d)⁻¹ *
        ∫ x in r • U, (u x - integralAverage (r • U) u) ^ 2)) := by
      field_simp
    _ ≤ (r ^ 2 * r ^ d) * (C * ((r ^ d)⁻¹ * ∫ x in r • U, vecNormSq (u.grad x))) := hh
    _ = _ := by field_simp

/-- Translation preserves a squared centered Poincaré constant. -/
theorem centered_poincare_translate {C : ℝ}
    (h : ∀ u : H1Function U, ∫ x in U, (u x - integralAverage U u) ^ 2 ≤
      C * ∫ x in U, vecNormSq (u.grad x))
    (z : Vec d) (u : H1Function (translateSet z U)) :
    ∫ x in translateSet z U, (u x - integralAverage (translateSet z U) u) ^ 2 ≤
      C * ∫ x in translateSet z U, vecNormSq (u.grad x) := by
  have hset : translateSet (-z) (translateSet z U) = U := by
    rw [translateSet_translateSet, add_neg_cancel, translateSet_zero]
  obtain ⟨v, hv, hG⟩ := transport_h1 hset (u.translate (-z))
  have hv' : v.toFun = fun x => u (x + z) := by
    rw [hv]
    funext x
    rw [H1Function.translate_toFun, sub_neg_eq_add]
  have hG' : v.grad = fun x => u.grad (x + z) := by
    rw [hG]
    funext x
    rw [H1Function.translate_grad, sub_neg_eq_add]
  have hm : integralAverage U (fun x => u (x+z)) = integralAverage (translateSet z U) u := by
    have hh := integralAverage_comp_subRight_translateSet (-z) (translateSet z U) u.toFun
    rw [hset] at hh
    simpa only [sub_neg_eq_add] using hh
  have hp := h v
  change (∫ x in U, (v.toFun x - integralAverage U v.toFun) ^ 2) ≤
    C * ∫ x in U, vecNormSq (v.grad x) at hp
  rw [hv', hG', hm,
    (show (∫ x in U, (u (x + z) - integralAverage (translateSet z U) u) ^ 2) =
      ∫ x in translateSet z U, (u x - integralAverage (translateSet z U) u) ^ 2 from
        setIntegral_comp_addRight_translateSet z U
          (fun x => (u x - integralAverage (translateSet z U) u) ^ 2)),
    (show (∫ x in U, vecNormSq (u.grad (x+z))) =
      ∫ x in translateSet z U, vecNormSq (u.grad x) from
        setIntegral_comp_addRight_translateSet z U (fun x => vecNormSq (u.grad x)))] at hp
  exact hp

/-- The Poincaré constant of a round annulus depends only on the dimension
and the two radii. -/
theorem exists_centered_poincare_on_roundAnnulus
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (u : H1Function (roundAnnulus z a b)),
      ∫ x in roundAnnulus z a b, (u x - integralAverage (roundAnnulus z a b) u) ^ 2 ≤
        C * ∫ x in roundAnnulus z a b, vecNormSq (u.grad x) := by
  obtain ⟨C, hC, h⟩ := exists_centered_poincare_on_roundAnnulus_zero hd ha hab
  refine ⟨C, hC, fun z => ?_⟩
  rw [← translate_roundAnnulus z]
  exact centered_poincare_translate h z

/-- One constant works for every center and dilation of the same annular template. -/
theorem exists_centered_poincare_on_scaled_roundAnnulus
    (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ u : H1Function (roundAnnulus z (r*a) (r*b)),
        ∫ x in roundAnnulus z (r*a) (r*b),
          (u x - integralAverage (roundAnnulus z (r*a) (r*b)) u) ^ 2 ≤
        C * r ^ 2 * ∫ x in roundAnnulus z (r*a) (r*b), vecNormSq (u.grad x) := by
  obtain ⟨C, hC, h⟩ := exists_centered_poincare_on_roundAnnulus_zero hd ha hab
  refine ⟨C, hC, fun z r hr => ?_⟩
  rw [← translate_roundAnnulus z, ← smul_roundAnnulus_zero hr]
  exact centered_poincare_translate (centered_poincare_dilate h hr) z

end IsotropicDrift.Foundations.Neumann
