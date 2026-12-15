/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
public import IsotropicDrift.Foundations.GoodLambda.MaximalLevel

/-!
# Energy on the children of a comparison ball

The child's normalized squared energy is compared with a parent maximal
function on the undilated sampling ball. Disjointness is used only when
summing over those sampling balls.
-/

public section

open PDE MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda

variable {d : ℕ}

private theorem child_pointwise_energy (f : Vec d → Vec d) (l : Vec d → ℝ≥0)
    {x z : Vec d} {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hallow : (l z : ℝ) < b) (hsub : eBall x (10 * t) ⊆ eBall z b) :
    ballEnergy f x (10 * t) ≤ ENNReal.ofReal ((b / (10 * t)) ^ d) *
      truncatedBallMaximal f l z := by
  have ht' : 0 < 10 * t := by positivity
  let c := b / (10 * t)
  have hc : 0 < c := div_pos hb ht'
  have hct : c * (10 * t) = b := div_mul_cancel₀ b ht'.ne'
  have hvol := volume_eBall_dilate x z ht' hc
  rw [hct] at hvol
  have hc₀ : ENNReal.ofReal (c ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hc _)).ne'
  have hv₀ : volume (eBall x (10 * t)) ≠ 0 := (volume_eBall_pos x ht').ne'
  calc
    ballEnergy f x (10 * t) ≤ (volume (eBall x (10 * t)))⁻¹ *
          ∫⁻ w in eBall z b, ENNReal.ofReal (vecNormSq (f w)) :=
      mul_le_mul_right (lintegral_mono_set hsub) _
    _ = ENNReal.ofReal (c ^ d) * ballEnergy f z b := by
      unfold ballEnergy
      rw [hvol, ← mul_assoc, ENNReal.mul_inv (Or.inl hc₀) (Or.inr hv₀), ← mul_assoc,
        ENNReal.mul_inv_cancel hc₀ ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_right (ballEnergy_le_truncatedBallMaximal f l hallow) _

/-- The estimate of Section 8 before applying `e.grad.O`.
The children have radius `5 t j`, where `t j = μₙ b j / 2000`, and the
allowed sampling radius is `C_rad C_attach b j`. The integrals are
unnormalized; `ballEnergy` on each double child is normalized. -/
theorem sum_child_energy_le (hd : 3 ≤ d) (n : ℕ)
    {ι : Type*} [Countable ι] (x : ι → Vec d) (b : ι → ℝ) (hb : ∀ j, 0 < b j)
    (y : Vec d) (R : ℝ) (f : Vec d → Vec d) (l : Vec d → ℝ≥0)
    (hl : ∀ z w, |(l z : ℝ) - l w| ≤ vecEuclideanNorm (z - w) / 8) :
    let μ := Construction.muStage d n
    let Cₐ := cRad d * Construction.cAttach d
    let t := fun j => μ * b j / 2000
    (∀ j, eBall (x j) (t j) ⊆ eBall y (1.5 * R)) →
    Pairwise (fun i j => Disjoint (eBall (x i) (t i)) (eBall (x j) (t j))) →
    (∀ j, ∀ z ∈ eBall (x j) (t j), (l z : ℝ) < Cₐ * b j ∧
      eBall (x j) (10 * t j) ⊆ eBall z (Cₐ * b j)) →
    (∑' j, volume (eBall (x j) (5 * t j)) * (ballEnergy f (x j) (10 * t j)) ^ d) ≤
      ENNReal.ofReal ((5 : ℝ) ^ d * (200 * Cₐ) ^ (d ^ 2) * μ⁻¹ ^ (d ^ 2)) *
        ∫⁻ z in eBall y (1.5 * R), (truncatedBallMaximal f l z) ^ d := by
  dsimp only
  intro hparent hdis hsample
  let μ := Construction.muStage d n
  let Cₐ := cRad d * Construction.cAttach d
  let t := fun j => μ * b j / 2000
  let P := fun j => eBall (x j) (t j)
  let N := truncatedBallMaximal f l
  let L := ENNReal.ofReal ((200 * Cₐ / μ) ^ d)
  let Q := ENNReal.ofReal ((5 : ℝ) ^ d)
  change (∑' j, volume (eBall (x j) (5 * t j)) * (ballEnergy f (x j) (10 * t j)) ^ d) ≤
    _ * ∫⁻ z in eBall y (1.5 * R), (N z) ^ d
  have hμ : 0 < μ := by dsimp [μ, Construction.muStage]; positivity
  have hC : 0 < Cₐ := by dsimp [Cₐ, cRad, Construction.cAttach,
    Construction.mAttach]; positivity
  have ht (j : ι) : 0 < t j := div_pos (mul_pos hμ (hb j)) (by norm_num)
  have hN := measurable_truncatedBallMaximal f l hl
  have hstep (j : ι) : volume (eBall (x j) (5 * t j)) * (ballEnergy f (x j) (10 * t j)) ^ d ≤
      Q * L ^ d * ∫⁻ z in P j, (N z) ^ d := by
    have hratio : Cₐ * b j / (10 * t j) = 200 * Cₐ / μ := by
      dsimp [t]
      field_simp [hμ.ne', (hb j).ne']
      all_goals ring
    have hw (z : Vec d) (hz : z ∈ P j) : ballEnergy f (x j) (10 * t j) ≤ L * N z := by
      have h := hsample j z hz
      simpa only [hratio] using child_pointwise_energy f l (ht j) (mul_pos hC (hb j)) h.1 h.2
    rw [volume_eBall_dilate (x j) (x j) (ht j) (by norm_num : 0 < (5 : ℝ))]
    calc
      _ = Q * ∫⁻ z in P j, (ballEnergy f (x j) (10 * t j)) ^ d := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        ac_rfl
      _ ≤ Q * ∫⁻ z in P j, L ^ d * (N z) ^ d := by
        refine mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [ae_restrict_mem (isOpen_eBall (x j) (t j)).measurableSet] with z hz
        rw [← mul_pow]
        exact pow_le_pow_left' (hw z hz) _
      _ = _ := by rw [lintegral_const_mul _ (hN.pow_const d), mul_assoc]
  have hconst : Q * L ^ d = ENNReal.ofReal ((5 : ℝ) ^ d * (200 * Cₐ) ^ (d ^ 2) *
      μ⁻¹ ^ (d ^ 2)) := by
    dsimp [Q, L]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← pow_mul, div_eq_mul_inv, mul_pow, mul_assoc, pow_two]
  rw [← hconst]
  calc
    _ ≤ ∑' j, Q * L ^ d * ∫⁻ z in P j, (N z) ^ d := ENNReal.tsum_le_tsum hstep
    _ ≤ _ := by
      have hUnion := lintegral_iUnion (μ := volume) (s := P)
        (fun j => (isOpen_eBall (x j) (t j)).measurableSet) hdis
        (f := fun z => (N z) ^ d)
      rw [ENNReal.tsum_mul_left, ← hUnion]
      exact mul_le_mul_right (lintegral_mono_set (iUnion_subset hparent)) _

end IsotropicDrift.Foundations.GradientCore

end
