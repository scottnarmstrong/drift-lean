/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorAverage
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Differentiation of the exterior averaging kernel

Section 4 of an earlier version. Control the kernel variation at a positive-depth
point and differentiate under the integral. Its derivative has support in the
same triple-radius ball as the weight.
-/

public section

open MeasureTheory Set Metric PDE Filter
open scoped ENNReal NNReal Topology

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {E : Set (Vec d)} {η : Vec d → ℝ}

private theorem norm_depth_sub_le (hne : E.Nonempty) (z w : Vec d) :
    |exteriorDepth E z - exteriorDepth E w| ≤ Real.sqrt (d : ℝ) * dist z w := by
  have h := (lipschitzWith_exteriorDepth hne).dist_le_mul z w
  rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.dist_eq] at h

private theorem norm_inv_sub_inv_le {a b t : ℝ} (ht : 0 < t)
    (ha : t / 2 ≤ a) (hb : t / 2 ≤ b) :
    |a⁻¹ - b⁻¹| ≤ 4 / t ^ 2 * |a - b| := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  have hab : 0 < a * b := mul_pos ha₀ hb₀
  have hden : t / 2 * (t / 2) ≤ a * b := mul_le_mul ha hb (by positivity) ha₀.le
  have he : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    field_simp
  rw [he, abs_div, abs_of_pos hab, abs_sub_comm b a]
  apply (div_le_iff₀ hab).2
  have hfour : 0 ≤ 4 / t ^ 2 := by positivity
  have hbase : 1 ≤ (4 / t ^ 2) * (a * b) := by
    calc
      1 = (4 / t ^ 2) * (t / 2 * (t / 2)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden hfour
  calc
    |a - b| ≤ ((4 / t ^ 2) * (a * b)) * |a - b| :=
      le_mul_of_one_le_left (abs_nonneg _) hbase
    _ = _ := by ring

/-- A neighborhood of any positive-depth point has a common supporting ball
and a Lipschitz bound for all kernels, at the inverse depth scale. -/
theorem exists_lipschitzOnWith_exteriorWeight_near {x : Vec d}
    (hne : E.Nonempty) (ht : 0 < exteriorDepth E x) {K : ℝ≥0} (hη : LipschitzWith K η)
    (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ) :
    ∃ δ > 0, ∀ y,
      LipschitzOnWith
        (((K : ℝ) * (2 + 20 * Real.sqrt (d : ℝ))) / exteriorDepth E x).toNNReal
        (fun z => exteriorWeight E η z y) (ball x δ) ∧
      (y ∉ euclideanBall x (4 * exteriorDepth E x) →
        ∀ z ∈ ball x δ, exteriorWeight E η z y = 0) := by
  let t := exteriorDepth E x
  let D := Real.sqrt (d : ℝ)
  let δ := t / (8 * (D + 1))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hnear (z : Vec d) (hz : z ∈ ball x δ) : vecEuclideanNorm (z - x) < t / 8 := by
    have hd : dist z x < δ := mem_ball.mp hz
    have heq : δ * (8 * (D + 1)) = t := div_mul_cancel₀ _ (by positivity)
    have hprod := mul_lt_mul_of_pos_right hd (show 0 < 8 * (D + 1) by positivity)
    rw [heq] at hprod
    have hb := vecEuclideanNorm_le_sqrt_natCast_mul_norm (z - x)
    rw [← dist_eq_norm] at hb
    have h0 : 0 ≤ dist z x := dist_nonneg
    change vecEuclideanNorm (z - x) ≤ D * dist z x at hb
    nlinarith only [hprod, hb, h0]
  have hdepth (z : Vec d) (hz : z ∈ ball x δ) :
      t / 2 ≤ exteriorDepth E z ∧ exteriorDepth E z < 9 * t / 8 := by
    have h₁ := exteriorDepth_le_add hne x z
    have h₂ := exteriorDepth_le_add hne z x
    rw [vecEuclideanNorm_sub_comm x z] at h₁
    have h := hnear z hz
    constructor <;> linarith only [h₁, h₂, h, ht]
  have hvanish (y : Vec d) (hy : y ∉ euclideanBall x (4 * t)) (z : Vec d) (hz : z ∈ ball x δ) :
      exteriorWeight E η z y = 0 := by
    obtain ⟨hlo, hhi⟩ := hdepth z hz
    have htz : 0 < exteriorDepth E z := by linarith
    apply exteriorWeight_eq_zero htz hzero
    intro hy'
    exact hy (euclideanBall_subset_of_center_norm_add_le
      (c := x) (z := z) (by positivity : 0 < 3 * exteriorDepth E z)
      (by positivity : 0 < 4 * t) (by linarith only [hhi, hnear z hz, ht]) hy')
  refine ⟨δ, hδ, fun y => ⟨?_, hvanish y⟩⟩
  by_cases hy : y ∈ euclideanBall x (4 * t)
  · apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    let a := exteriorDepth E z
    let b := exteriorDepth E w
    have ha := (hdepth z hz).1
    have hb := (hdepth w hw).1
    have ha₀ : 0 < a := by linarith only [ha, ht]
    have hinv : a⁻¹ ≤ 2 / t := by
      rw [inv_eq_one_div]
      exact (div_le_div_of_nonneg_left zero_le_one (show 0 < t / 2 by positivity) ha).trans_eq
        (by ring)
    have hab := (norm_inv_sub_inv_le ht ha hb).trans
      (mul_le_mul_of_nonneg_left (norm_depth_sub_le hne z w) (show 0 ≤ 4 / t ^ 2 by positivity))
    have hyw : ‖y - w‖ ≤ 5 * t := by
      have hy' := (mem_euclideanBall_iff_vecEuclideanNorm_lt (show 0 < 4 * t by positivity)).mp hy
      have hwy : vecEuclideanNorm (y - w) ≤
          vecEuclideanNorm (y - x) + vecEuclideanNorm (x - w) := by
        simpa only [sub_add_sub_cancel] using vecEuclideanNorm_add_le (y - x) (x - w)
      rw [vecEuclideanNorm_sub_comm x w] at hwy
      exact (norm_le_vecEuclideanNorm _).trans (by linarith only [hwy, hy', hnear w hw, ht])
    have hsplit : a⁻¹ • (y - z) - b⁻¹ • (y - w) =
        a⁻¹ • (w - z) + (a⁻¹ - b⁻¹) • (y - w) := by
      simp only [smul_sub, sub_smul]
      abel
    have harg : dist (a⁻¹ • (y - z)) (b⁻¹ • (y - w)) ≤
        ((2 + 20 * D) / t) * dist z w := by
      rw [dist_eq_norm, hsplit]
      have hnorm := norm_add_le (a⁻¹ • (w - z)) ((a⁻¹ - b⁻¹) • (y - w))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ha₀), ← dist_eq_norm, dist_comm w z] at hnorm
      refine hnorm.trans ?_
      calc
        _ ≤ 2 / t * dist z w + (4 / t ^ 2 * (D * dist z w)) * (5 * t) :=
          add_le_add (mul_le_mul_of_nonneg_right hinv dist_nonneg)
            (mul_le_mul hab hyw (norm_nonneg _) (by positivity))
        _ = _ := by field_simp; ring
    rw [Real.coe_toNNReal _ (by positivity)]
    have hη' := hη.dist_le_mul (a⁻¹ • (y - z)) (b⁻¹ • (y - w))
    refine hη'.trans ((mul_le_mul_of_nonneg_left harg K.coe_nonneg).trans_eq ?_)
    change (K : ℝ) * (((2 + 20 * D) / t) * dist z w) =
      ((K : ℝ) * (2 + 20 * D) / t) * dist z w
    ring
  · apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    rw [hvanish y hy z hz, hvanish y hy w hw, dist_self]
    positivity

private theorem continuous_fderiv_exteriorWeight {x : Vec d}
    (ht : 0 < exteriorDepth E x) (hη : ContDiff ℝ 1 η)
    (hD : DifferentiableAt ℝ (exteriorDepth E) x) :
    Continuous (fun y => fderiv ℝ (fun z => exteriorWeight E η z y) x) := by
  let t := exteriorDepth E x
  let I := fun z => (exteriorDepth E z)⁻¹
  have hI : DifferentiableAt ℝ I x := hD.inv ht.ne'
  let L : Vec d →L[ℝ] Vec d := -(ContinuousLinearMap.id ℝ (Vec d))
  have hin (y : Vec d) : HasFDerivAt (fun z : Vec d => I z • (y - z))
      (t⁻¹ • L + (fderiv ℝ I x).smulRight (y - x)) x := by
    have hyx : HasFDerivAt (fun z : Vec d => y - z) L x := by
      simpa only [L, zero_sub, Pi.sub_def, id_eq] using (hasFDerivAt_const y x).sub (hasFDerivAt_id x)
    exact hI.hasFDerivAt.smul hyx
  have hd (y : Vec d) :=
    ((hη.differentiable (by norm_num) (t⁻¹ • (y - x))).hasFDerivAt.comp x
      (hin y))
  have hform (y : Vec d) : fderiv ℝ (fun z => exteriorWeight E η z y) x =
      (fderiv ℝ η (t⁻¹ • (y - x))).comp (t⁻¹ • L + (fderiv ℝ I x).smulRight (y - x)) :=
    (hd y).fderiv
  simp_rw [hform]
  have hc : Continuous (fun y : Vec d => y - x) := continuous_id.sub continuous_const
  apply (((hη.continuous_fderiv (by norm_num)).comp
    ((continuous_const (y := t⁻¹)).smul hc))).clm_comp
  exact continuous_const.add ((ContinuousLinearMap.smulRightL ℝ (Vec d) (Vec d)
    (fderiv ℝ I x)).continuous.comp hc)

private theorem differentiableAt_exteriorWeight {x y : Vec d} (ht : 0 < exteriorDepth E x)
    (hη : ContDiff ℝ 1 η) (hD : DifferentiableAt ℝ (exteriorDepth E) x) :
    DifferentiableAt ℝ (fun z => exteriorWeight E η z y) x := by
  have hI : DifferentiableAt ℝ (fun z => (exteriorDepth E z)⁻¹) x := hD.inv ht.ne'
  have hy : DifferentiableAt ℝ (fun z : Vec d => y - z) x := by
    simpa only [Pi.sub_def, id_eq] using
      ((hasFDerivAt_const y x).sub (hasFDerivAt_id x)).differentiableAt
  exact (hη.differentiable (by norm_num) _).comp x (hI.smul hy)

private theorem fderiv_exteriorWeight_eq_zero {x y : Vec d} (ht : 0 < exteriorDepth E x)
    (hnonneg : ∀ z, 0 ≤ η z) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    (hy : y ∉ euclideanBall x (3 * exteriorDepth E x)) :
    fderiv ℝ (fun z => exteriorWeight E η z y) x = 0 := by
  have hm : IsLocalMin (fun z => exteriorWeight E η z y) x := by
    refine Eventually.of_forall fun z => ?_
    change exteriorWeight E η x y ≤ exteriorWeight E η z y
    rw [exteriorWeight_eq_zero ht hzero hy]
    exact hnonneg _
  exact hm.fderiv_eq_zero

/-- At a differentiability point of the distance, differentiation of the
unnormalized fill costs at most the inverse distance times the local L¹ mass.
The derivative uses only the original triple-depth ball. -/
theorem norm_fderiv_exteriorWeight_integral_le {x : Vec d} {u : Vec d → ℝ}
    (hne : E.Nonempty) (hE : MeasurableSet E) (ht : 0 < exteriorDepth E x)
    {K : ℝ≥0} (hlip : LipschitzWith K η) (hη : ContDiff ℝ 1 η)
    (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    (hD : DifferentiableAt ℝ (exteriorDepth E) x)
    (hu : IntegrableOn u (euclideanBall x (4 * exteriorDepth E x) ∩ E)) :
    DifferentiableAt ℝ (fun z => ∫ y in E, exteriorWeight E η z y * u y) x ∧
      ‖fderiv ℝ (fun z => ∫ y in E, exteriorWeight E η z y * u y) x‖ ≤
        ((K : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / exteriorDepth E x) *
          ∫ y in euclideanBall x (3 * exteriorDepth E x) ∩ E, |u y| := by
  let t := exteriorDepth E x
  let C : ℝ := (K : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / t
  let B := euclideanBall x (4 * t)
  let S := B ∩ E
  let μ : Measure (Vec d) := volumeOn S
  let F (z y : Vec d) := exteriorWeight E η z y * u y
  let L (y : Vec d) := fderiv ℝ (fun z => exteriorWeight E η z y) x
  let F' (y : Vec d) := u y • L y
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨δ, hδ, hnear⟩ := exists_lipschitzOnWith_exteriorWeight_near hne ht hlip hzero
  have hδn := ball_mem_nhds x hδ
  have hmem : x ∈ ball x δ := mem_ball_self hδ
  have hmeas (z : Vec d) : AEStronglyMeasurable (F z) μ :=
    (hη.continuous.comp ((continuous_const (y := (exteriorDepth E z)⁻¹)).smul
      (continuous_id.sub (continuous_const (y := z))))).aestronglyMeasurable.mul hu.aestronglyMeasurable
  have hF' : AEStronglyMeasurable F' μ :=
    hu.aestronglyMeasurable.smul (continuous_fderiv_exteriorWeight ht hη hD).aestronglyMeasurable
  have hdiff (y : Vec d) : HasFDerivAt (fun z => F z y) (F' y) x := by
    exact (differentiableAt_exteriorWeight ht hη hD :
      DifferentiableAt ℝ (fun z => exteriorWeight E η z y) x).hasFDerivAt.mul_const (u y)
  have hL (y z : Vec d) (hz : z ∈ ball x δ) : ‖F z y - F x y‖ ≤ (C * |u y|) * ‖z - x‖ := by
    have h := (hnear y).1.norm_sub_le hz hmem
    rw [Real.coe_toNNReal _ hC] at h
    change ‖exteriorWeight E η z y * u y - exteriorWeight E η x y * u y‖ ≤ _
    rw [← sub_mul, norm_mul, Real.norm_eq_abs (u y)]
    exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by ring)
  have hbound : Integrable (fun y => C * |u y|) μ := hu.abs.const_mul C
  obtain ⟨hF'int, hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := F) (F' := F') (bound := fun y => C * |u y|) hδn (fun z _ => hmeas z)
    (integrableOn_exteriorWeight_mul hη.continuous hbounds hu) hF'
    (Eventually.of_forall hL) hbound (Eventually.of_forall hdiff)
  have heq : (fun z => ∫ y in E, F z y) =ᶠ[𝓝 x] (fun z => ∫ y, F z y ∂μ) := by
    filter_upwards [hδn] with z hz
    change (∫ y in E, F z y) = ∫ y in B ∩ E, F z y
    rw [← Measure.restrict_restrict (isOpen_euclideanBall _ _).measurableSet]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      change exteriorWeight E η z y * u y = 0
      rw [(hnear y).2 hy z hz, zero_mul])
  have hder := hderiv.congr_of_eventuallyEq heq
  refine ⟨hder.differentiableAt, ?_⟩
  change ‖fderiv ℝ (fun z => ∫ y in E, F z y) x‖ ≤ _
  rw [hder.fderiv]
  apply (norm_integral_le_integral_norm F').trans
  let B' := euclideanBall x (3 * t)
  have hB' : MeasurableSet B' := (isOpen_euclideanBall _ _).measurableSet
  have hsub : B' ⊆ B := euclideanBall_subset_of_center_norm_add_le
    (by positivity) (by positivity) (by
      rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
      linarith)
  have hI : (∫ y, ‖F' y‖ ∂μ) = ∫ y in B' ∩ E, ‖F' y‖ := by
    calc
      _ = ∫ y in B', ‖F' y‖ ∂μ := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
        change ‖u y • L y‖ = 0
        rw [show L y = 0 from fderiv_exteriorWeight_eq_zero ht (fun z => (hbounds z).1) hzero hy,
          smul_zero, norm_zero]
      _ = _ := by
        change (∫ y, ‖F' y‖ ∂(volume.restrict (B ∩ E)).restrict B') = _
        rw [Measure.restrict_restrict hB', ← inter_assoc, inter_eq_left.mpr hsub]
  rw [hI, ← integral_const_mul]
  have hsm : MeasurableSet (B' ∩ E) := hB'.inter hE
  have hμ : volumeOn (B' ∩ E) ≤ μ := Measure.restrict_mono
    (inter_subset_inter_left _ hsub) le_rfl
  apply setIntegral_mono_on (hF'int.norm.mono_measure hμ)
    ((hu.abs.const_mul C).mono_measure hμ) hsm
  intro y _
  have hy := norm_fderiv_le_of_lipschitzOn ℝ hδn (hnear y).1
  rw [Real.coe_toNNReal _ hC] at hy
  change ‖u y • L y‖ ≤ C * |u y|
  rw [norm_smul, Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

end IsotropicDrift.Foundations.Extension
