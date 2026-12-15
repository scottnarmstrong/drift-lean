/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Harmonic.FlatLipschitz
public import IsotropicDrift.Frozen.Defs.EBall
import IsotropicDrift.Proofs.Harmonic.FlatTest
import IsotropicDrift.Foundations.HarnackCore.BallTools
import PDEFoundation.Sobolev.Ch4.Cutoff
import PDEFoundation.Sobolev.H1.Mean
import PDEFoundation.PDE.Ch4.CaccioppoliEnergy
import Mathlib.Analysis.Calculus.MeanValue

/-! # The cutoffs and comparison function in the energy test -/

public section

open PDE PDE.Ch4Infra Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace IsotropicDrift.Construction

open Foundations.Flattening Foundations.HarnackCore

variable {d : ℕ}

private theorem harmonic_bounded_lipschitz_extension (x : Vec d) {r : ℝ} (hr : 0 < r)
    {g : Vec d → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (eBall x r))
    {M : ℝ} (hM : 0 ≤ M) (hgrad : ∀ y ∈ eBall x r, vecEuclideanNorm (classicalGradient g y) ≤ M) :
    ∃ (g' : Vec d → ℝ) (B : ℝ), EqOn g' g (eBall x r) ∧
      EucLip (M * Real.sqrt d) g' ∧ ∀ y, |g' y| ≤ B := by
  let S := eBall x r
  let L : ℝ≥0 := ⟨M * Real.sqrt d, by positivity⟩
  have hS : IsOpen S := isOpen_eBall x hr
  have hconv : Convex ℝ S := by
    rw [show S = eBall x r from rfl, eBall_eq_euclideanBall x hr]
    exact convex_euclideanBall _ _
  have hcenter : x ∈ S := by
    rw [show S = eBall x r from rfl, eBall_eq_euclideanBall x hr]
    exact center_mem_euclideanBall x hr
  have hlip : LipschitzOnWith L g S := by
    apply hconv.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · exact fun y hy => (hg.differentiableOn (by simp) y hy).differentiableAt (hS.mem_nhds hy)
    · intro y hy
      change ‖fderiv ℝ g y‖ ≤ (L : ℝ)
      refine ContinuousLinearMap.opNorm_le_bound _ L.coe_nonneg fun z => ?_
      rw [Real.norm_eq_abs]
      calc
        _ ≤ vecEuclideanNorm (classicalGradient g y) * vecEuclideanNorm z :=
          abs_fderiv_apply_le_vecEuclideanNorm_gradient_mul g y z
        _ ≤ M * (Real.sqrt d * ‖z‖) :=
          mul_le_mul (hgrad y hy) (vecEuclideanNorm_le_sqrt_natCast_mul_norm z)
            (vecEuclideanNorm_nonneg _) hM
        _ = (L : ℝ) * ‖z‖ := by change _ = (M * Real.sqrt d) * ‖z‖; ring
  obtain ⟨g', hglip, hgeq⟩ := hlip.extend_real
  let B := |g x| + (L : ℝ) * r
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsmall (y : Vec d) (hy : y ∈ S) : |g y| ≤ B := by
    have hh := hlip.dist_le_mul y hy x hcenter
    rw [Real.dist_eq, dist_eq_norm] at hh
    have hnorm : ‖y - x‖ ≤ r :=
      (norm_le_vecEuclideanNorm _).trans (show vecEuclideanNorm (y - x) < r from hy).le
    calc
      _ = |(g y - g x) + g x| := by rw [sub_add_cancel]
      _ ≤ |g y - g x| + |g x| := abs_add_le _ _
      _ ≤ B := by
        dsimp only [B]
        linarith only [hh.trans (mul_le_mul_of_nonneg_left hnorm L.coe_nonneg)]
  let gt := fun y => max (min (g' y) B) (-B)
  have he (y : Vec d) (hy : y ∈ S) : gt y = g y := by
    obtain ⟨ha, hb⟩ := abs_le.mp (hsmall y hy)
    change max (min (g' y) B) (-B) = g y
    rw [← hgeq hy, min_eq_left hb, max_eq_left ha]
  have h' : EucLip (L : ℝ) g' := EucLip.of_norm L.coe_nonneg fun y z => by
    have hh := hglip.dist_le_mul y z
    rwa [Real.dist_eq, dist_eq_norm] at hh
  refine ⟨gt, B, fun y hy => he y hy, ?_, ?_⟩
  · exact ((h'.min (EucLip.const B)).max (EucLip.const (-B))).mono
      (by rw [max_eq_left L.coe_nonneg, max_eq_left L.coe_nonneg]; exact le_rfl)
  · intro y
    apply abs_le.mpr
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) (neg_le_self hB)⟩

private theorem abs_classical_flat_eq (v : Vec d → ℝ) {U : Set (Vec d)}
    (hU : IsOpen U) {g : Vec d → ℝ} (hvg : EqOn v g U) {y : Vec d} (hy : y ∈ U) :
    classicalGradient v y = classicalGradient g y := by
  have he : v =ᶠ[nhds y] g := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hvg hz
  change (fun i => (fderiv ℝ v y) (basisVec i)) = fun i => (fderiv ℝ g y) (basisVec i)
  rw [he.fderiv_eq]

/-- The two flattened energy test factors from Section 8. -/
theorem exists_harmonic_energy_cutoffs (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (x : Vec d) {s : ℝ}, 0 < s →
      ∀ (A : SamplingFamily d ι (eBall x (1.6 * s)) 4.5),
        (∀ i, A.radius i ≤ 0.0015 * s) →
        ∀ (g : Vec d → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) g (eBall x (1.55 * s)) →
        ∀ {M : ℝ}, 0 ≤ M →
        (∀ y ∈ eBall x (1.51 * s), vecEuclideanNorm (classicalGradient g y) ≤ M) →
        let Ω := eBall x (1.6 * s)
        let V := ⋃ i, A.ball i
        ∃ (χ v : H1Function Ω),
          (∃ L : ℝ, 0 ≤ L ∧ EucLip L χ.toFun) ∧
          (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
          (∀ y ∈ eBall x (1.45 * s), χ y = 1) ∧
          (∀ y ∉ eBall x (1.49 * s), χ y = 0) ∧
          (∀ y ∈ eBall x (1.5 * s), |g y - v y| ≤
            V.indicator (fun _ => 0.003 * s * (M * Real.sqrt d)) y) ∧
          (∀ᵐ y ∂volumeOn Ω, χ.grad y = classicalGradient χ.toFun y) ∧
          (∀ᵐ y ∂volumeOn Ω, vecEuclideanNorm (χ.grad y) ≤ C * s⁻¹ ∧
            vecEuclideanNorm (v.grad y) ≤ C * M ∧
            (y ∈ A.coreUnion → χ.grad y = 0 ∧ v.grad y = 0) ∧
            (y ∈ eBall x (1.5 * s) \ V → v.grad y = classicalGradient g y)) := by
  obtain ⟨Cf, hCf, hflat⟩ := SamplingFamily.exists_flat_gradient_bound hd 4.5
  let C := Cf * (50 + Real.sqrt d)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ι _ x s hs A hrad g hg M hM hgrad
  let Ω := eBall x (1.6 * s)
  let V := ⋃ i, A.ball i
  have hΩ : IsOpen Ω := isOpen_eBall x (by positivity)
  have : IsFiniteMeasure (volumeOn Ω) := ⟨by
    rw [volumeOn, Measure.restrict_apply_univ]
    exact (volume_eBall_ne_top x (by positivity)).lt_top⟩
  let u := H1Function.const (U := Ω) 1
  let r := 1.46 * s
  let R := 1.48 * s
  have hrR : r < R := by dsimp [r, R]; linarith only [hs]
  let η := radialCutoff x r R
  let L := (R - r)⁻¹
  have hL : 0 ≤ L := inv_nonneg.mpr (sub_nonneg.mpr hrR.le)
  have hη : EucLip L η := radialCutoff_eucLip x hrR
  have hηB (y : Vec d) : |η y| ≤ 1 := abs_radialCutoff_le_one _ _ _ _
  let uη := mulLip hΩ u hη hL hηB
  have huη : uη.toFun = η := by funext y; exact mul_one _
  have hfη : uη.grad = classicalGradient η := by
    funext y
    change η y • (0 : Vec d) + (1 : ℝ) • classicalGradient η y = _
    rw [smul_zero, one_smul, zero_add]
  let χ := A.flatH1 hΩ uη
  have hχ (y : Vec d) : χ y = A.flat η y := by
    rw [A.flatH1_apply hΩ uη y, huη]
  obtain ⟨g', B, hge, hgl, hgB⟩ := harmonic_bounded_lipschitz_extension x
    (by positivity : 0 < 1.51 * s)
    (hg.mono (eBall_mono_radius x (by linarith only [hs]))) hM hgrad
  have hgL : 0 ≤ M * Real.sqrt d := by positivity
  let ug := mulLip hΩ u hgl hgL hgB
  have hug : ug.toFun = g' := by funext y; exact mul_one _
  have hfg : ug.grad = classicalGradient g' := by
    funext y
    change g' y • (0 : Vec d) + (1 : ℝ) • classicalGradient g' y = _
    rw [smul_zero, one_smul, zero_add]
  let v := A.flatH1 hΩ ug
  have hv (y : Vec d) : v y = A.flat g' y := by rw [A.flatH1_apply hΩ ug y, hug]
  obtain ⟨Lχ, hLχ, hχlip⟩ := A.flat_eucLip hη hL hηB
  have hχlip' : EucLip Lχ χ.toFun := (funext hχ).symm ▸ hχlip
  have hχrange (y : Vec d) : 0 ≤ χ y ∧ χ y ≤ 1 := by
    have hi (z : Vec d) : |η z - 1 / 2| ≤ 1 / 2 := by
      exact abs_le.mpr ⟨by linarith only [radialCutoff_nonneg x r R z],
        by linarith only [radialCutoff_le_one x r R z]⟩
    have hh := abs_le.mp (A.abs_flat_sub_le (hη.continuous hL) hi y)
    rw [hχ]
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  have hχae := A.flatH1_grad_ae_eq_classicalGradient hΩ uη hLχ
    (show EucLip Lχ (A.flat uη) from huη.symm ▸ hχlip)
    (fun y => by rw [← A.flatH1_apply hΩ uη y, abs_of_nonneg (hχrange y).1]; exact (hχrange y).2)
  have hχae' : χ.grad =ᵐ[volumeOn Ω] classicalGradient χ.toFun := by
    rw [show χ.toFun = A.flat uη from funext (A.flatH1_apply hΩ uη)]
    exact hχae
  refine ⟨χ, v, ⟨Lχ, hLχ, hχlip'⟩, hχrange, ?_, ?_, ?_, hχae', ?_⟩
  · intro y hy
    rw [hχ]
    exact A.flat_eqOn_ball_of_eqOn_ball (r := 1.45 * s) (R := r)
      (fun i => by dsimp [r]; linarith only [hrad i, hs])
      (by dsimp [r]; linarith only [hs]) (fun z hz => radialCutoff_eq_one hrR (le_of_lt hz)) hy
  · rw [show χ.toFun = A.flat η from funext hχ]
    exact A.flat_eq_zero_off_ball (r := R) (R := 1.49 * s)
      (fun i => by dsimp [R]; linarith only [hrad i, hs])
      (by dsimp [R]; linarith only [hs])
      (fun z hz => radialCutoff_eq_zero hrR (le_of_not_gt hz))
  · intro y hy
    rw [hv, ← hge (eBall_mono_radius x (by linarith only [hs]) hy), abs_sub_comm]
    have hh := A.abs_flat_sub_self_le hgl hgL hrad y
    rwa [show (2 : ℝ) * (0.0015 * s) = 0.003 * s by ring] at hh
  have hηgrad : ∀ᵐ y ∂volumeOn Ω, vecEuclideanNorm (uη.grad y) ≤ L := by
    rw [hfη]
    exact Eventually.of_forall fun y => hη.vecEuclideanNorm_classicalGradient_le' hL y
  have hgg : ∀ᵐ y ∂volumeOn Ω, vecEuclideanNorm (ug.grad y) ≤ M * Real.sqrt d := by
    rw [hfg]
    exact Eventually.of_forall fun y => hgl.vecEuclideanNorm_classicalGradient_le' hgL y
  filter_upwards [hflat hΩ A uη hL hηgrad, hflat hΩ A ug hgL hgg,
    A.ae_flatH1_grad_eq_zero_on_coreUnion (by omega) hΩ uη,
    A.ae_flatH1_grad_eq_zero_on_coreUnion (by omega) hΩ ug] with y h1 h2 h3 h4
  have he : L = 50 * s⁻¹ := by
    change ((1.48 * s - 1.46 * s)⁻¹ : ℝ) = _
    rw [show 1.48 * s - 1.46 * s = s / 50 by ring, inv_div]
    rfl
  refine ⟨h1.trans ?_, h2.trans ?_, fun hy => ⟨h3 hy, h4 hy⟩, ?_⟩
  · rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hCf.le)
      (inv_nonneg.mpr hs.le)
  · rw [show Cf * (M * Real.sqrt d) = (Cf * Real.sqrt d) * M by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) hCf.le) hM
  · intro hy
    change (A.flatH1 hΩ ug).grad y = _
    rw [A.flatH1_grad_eq_of_notMem_union hΩ ug hy.2, hfg]
    exact abs_classical_flat_eq (U := eBall x (1.51 * s)) g'
      (isOpen_eBall x (by positivity)) hge (eBall_mono_radius x (by linarith only [hs]) hy.1)

end IsotropicDrift.Construction

end
