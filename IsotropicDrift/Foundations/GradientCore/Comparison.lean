/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import PDEFoundation.Sobolev.Mean
import PDEFoundation.Measure.BallVolume

/-!
# The harmonic comparison energy off the fixed obstacle

The local error for the field restricted to `Z` is controlled by the two
energy terms of the harmonic approximation, including the weighted term on
the part of the obstacle where ellipticity is bounded below.
-/

public section

open PDE MeasureTheory Set

namespace IsotropicDrift.Foundations.GradientCore

open Construction

variable {d : ℕ}

private theorem vecNormSq_zero' : vecNormSq (0 : Vec d) = 0 := by
  simp [vecNormSq_eq_sum_sq]

/-- The pointwise quadratic comparison on the three regions of
Section 8. Both estimates are on the ambient ball. -/
private theorem comparison_density_le (K Z : Set (Vec d)) (p q : Vec d → Vec d)
    (a : Vec d → Mat d) {x : Vec d} (hcover : x ∉ K → x ∈ Z)
    (ha : 0 ≤ vecDot (p x) (matVecMul (symmPart (a x)) (p x)))
    (hz : x ∈ Z → (1 / 2 : ℝ) * vecNormSq (p x) ≤
      vecDot (p x) (matVecMul (symmPart (a x)) (p x))) :
    vecNormSq (vecIndicator Z p x - vecIndicator Kᶜ q x) ≤
      2 * (Kᶜ.indicator (fun y => vecNormSq (p y - q y)) x +
        K.indicator (fun y => vecDot (p y) (matVecMul (symmPart (a y)) (p y))) x) := by
  classical
  by_cases hx : x ∈ K
  · by_cases hxZ : x ∈ Z
    · simp only [vecIndicator, ite_eq_left hxZ, mem_compl_iff, ite_eq_right (not_not_intro hx),
        sub_zero, indicator_of_notMem (show x ∉ Kᶜ from not_not_intro hx),
        indicator_of_mem hx, zero_add]
      linarith only [hz hxZ]
    · simp only [vecIndicator, ite_eq_right hxZ, mem_compl_iff, ite_eq_right (not_not_intro hx),
        sub_zero, vecNormSq_zero', indicator_of_notMem (show x ∉ Kᶜ from not_not_intro hx),
        indicator_of_mem hx, zero_add]
      exact mul_nonneg (by norm_num) ha
  · simp only [vecIndicator, mem_compl_iff, ite_eq_left hx, ite_eq_left (hcover hx),
      indicator_of_mem (show x ∈ Kᶜ from hx), indicator_of_notMem hx, add_zero]
    linarith only [vecNormSq_nonneg (p x - q x)]

private theorem eBall_eq_euclideanBall (x : Vec d) {r : ℝ} (hr : 0 < r) :
    eBall x r = euclideanBall x r :=
  Set.ext fun _ => (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).symm

/-- The normalized squared error on `B_(6s/5)` in Section 8
is at most twice the harmonic approximation energy on `B_(1.45s)`
times the volume ratio. The gradient fields here are `p = ∇v` and `q = ∇g`. -/
theorem harmonic_comparison_mean_sq (K Z : Set (Vec d)) (p q : Vec d → Vec d)
    (a : Vec d → Mat d) (x : Vec d) {s : ℝ} (hs : 0 < s)
    (hcover : eBall x (1.45 * s) \ K ⊆ Z)
    (ha : ∀ᵐ y ∂volume.restrict (eBall x (1.45 * s)),
      0 ≤ vecDot (p y) (matVecMul (symmPart (a y)) (p y)))
    (hz : ∀ᵐ y ∂volume.restrict (eBall x (1.45 * s)),
      y ∈ Z → (1 / 2 : ℝ) * vecNormSq (p y) ≤
        vecDot (p y) (matVecMul (symmPart (a y)) (p y)))
    (herr : IntegrableOn (fun y =>
      vecNormSq (vecIndicator Z p y - vecIndicator Kᶜ q y)) (eBall x (1.45 * s)))
    (henergy : IntegrableOn (fun y => Kᶜ.indicator (fun z => vecNormSq (p z - q z)) y +
      K.indicator (fun z => vecDot (p z) (matVecMul (symmPart (a z)) (p z))) y)
      (eBall x (1.45 * s))) :
    integralAverage (eBall x (6 * s / 5)) (fun y =>
      vecNormSq (vecIndicator Z p y - vecIndicator Kᶜ q y)) ≤
      (2 * (29 / 24 : ℝ) ^ d) *
        integralAverage (eBall x (1.45 * s)) (fun y =>
          Kᶜ.indicator (fun z => vecNormSq (p z - q z)) y +
          K.indicator (fun z => vecDot (p z) (matVecMul (symmPart (a z)) (p z))) y) := by
  let B := eBall x (1.45 * s)
  let b := eBall x (6 * s / 5)
  let err := fun y => vecNormSq (vecIndicator Z p y - vecIndicator Kᶜ q y)
  let energy := fun y => Kᶜ.indicator (fun z => vecNormSq (p z - q z)) y +
    K.indicator (fun z => vecDot (p z) (matVecMul (symmPart (a z)) (p z))) y
  change integralAverage b err ≤ (2 * (29 / 24 : ℝ) ^ d) * integralAverage B energy
  have hrad : 6 * s / 5 ≤ 1.45 * s := by linarith only [hs]
  have hb : b ⊆ B := fun _ hy => lt_of_lt_of_le hy hrad
  have hbm : MeasurableSet B := by
    dsimp only [B]
    rw [eBall_eq_euclideanBall x (by positivity)]
    exact (isOpen_euclideanBall _ _).measurableSet
  have hcompare : ∀ᵐ y ∂volume.restrict B, err y ≤ 2 * energy y := by
    filter_upwards [ha, hz, ae_restrict_mem hbm] with y hay hzy hy
    exact comparison_density_le K Z p q a (fun hyK => hcover ⟨hy, hyK⟩) hay hzy
  have hint : (∫ y in b, err y) ≤ 2 * ∫ y in B, energy y := by
    calc
      _ ≤ ∫ y in B, err y :=
        setIntegral_mono_set herr (ae_of_all _ fun _ => vecNormSq_nonneg _) hb.eventuallyLE
      _ ≤ ∫ y in B, 2 * energy y := integral_mono_ae herr (henergy.const_mul 2) hcompare
      _ = _ := integral_const_mul 2 energy
  have hbpos : 0 < (volume b).toReal := by
    dsimp only [b]
    rw [eBall_eq_euclideanBall x (by positivity)]
    exact volume_euclideanBall_toReal_pos x (by positivity)
  have hBpos : 0 < (volume B).toReal := by
    dsimp only [B]
    rw [eBall_eq_euclideanBall x (by positivity)]
    exact volume_euclideanBall_toReal_pos x (by positivity)
  have hratio : (volume B).toReal / (volume b).toReal = (29 / 24 : ℝ) ^ d := by
    dsimp only [b, B]
    rw [eBall_eq_euclideanBall x (show 0 < 1.45 * s by positivity),
      eBall_eq_euclideanBall x (show 0 < 6 * s / 5 by positivity),
      volume_euclideanBall_toReal_div_eq_div_pow x x (by positivity) (by positivity),
      show 1.45 * s / (6 * s / 5) = (29 / 24 : ℝ) by field_simp [hs.ne']; ring]
  have hinv : (volume b).toReal⁻¹ = (29 / 24 : ℝ) ^ d * (volume B).toReal⁻¹ := by
    rw [← hratio]
    field_simp [hbpos.ne', hBpos.ne']
  rw [integralAverage, integralAverage]
  calc
    _ ≤ (volume b).toReal⁻¹ * (2 * ∫ y in B, energy y) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by rw [hinv]; ring

end IsotropicDrift.Foundations.GradientCore

end
