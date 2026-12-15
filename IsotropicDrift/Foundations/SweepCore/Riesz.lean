/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSweep
public import IsotropicDrift.Foundations.Bogovskii.RoundSkewOperator
public import IsotropicDrift.Foundations.NeumannForms.InwardPointwise
import IsotropicDrift.Foundations.Potentials.Kernel
import IsotropicDrift.Foundations.RoughGradient.Embedding

/-!
# The pointwise order-one Riesz majorant

The homotopy estimates in Section 8 and the Hölder step in Section 8
use the kernel on the observation ball and the unnormalized (L^{2d}) norm.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE Bogovskii NeumannForms IsotropicDrift.Construction

variable {d : ℕ}

private theorem twoDim_exp_eq :
    ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ≥0∞) := by
  exact_mod_cast (ENNReal.ofReal_natCast (2 * d))

/-- The Hölder estimate in Section 8, with the volume-unnormalized current norm. -/
theorem exists_sweep_riesz_bound (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ x ∈ euclideanBall c R,
      ∀ {F : Vec d → Vec d}, VecMemLp (2 * d : ℕ) (euclideanBall c R) F →
      let U := euclideanBall c R
      let g := fun y => vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) * vecEuclideanNorm (F y)
      IntegrableOn g U ∧
        ENNReal.ofReal (∫ y in U, g y) ≤
          ENNReal.ofReal (K * R ^ (1 / 2 : ℝ)) * vecLpNorm (2 * d : ℕ) U F := by
  obtain ⟨D, hD, hbound⟩ := Potentials.exists_eLpNorm_ball_rieszKernelOne_le d hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let p := 2 * (d : ℝ)
  let q := Real.conjExponent p
  have hp : 1 < p := by dsimp [p]; linarith only [hd']
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let _ := hpq.symm.ennrealOfReal
  refine ⟨D * 2 ^ (1 / 2 : ℝ), by positivity, ?_⟩
  intro c R hR x hx F hF U g
  let k := fun y => rieszKernelOne d (x - y)
  let f := fun y => vecEuclideanNorm (F y)
  have hf : MemLp f (ENNReal.ofReal p) (volume.restrict U) := by
    rw [show ENNReal.ofReal p = _ from twoDim_exp_eq]
    exact RoughGradient.memLp_vecEuclideanNorm hF
  have hsub : U ⊆ euclideanBall x (2 * R) := by
    intro y hy
    rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2 * R)]
    have hsum := vecEuclideanNorm_add_le (y - c) (c - x)
    rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm c x] at hsum
    exact hsum.trans_lt (by
      have hxc := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
      have hyc := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hy
      linarith only [hxc, hyc])
  have hkn : eLpNorm k (ENNReal.ofReal q) (volume.restrict U) ≤
      ENNReal.ofReal (D * (2 * R) ^ (1 / 2 : ℝ)) :=
    (eLpNorm_mono_measure k (Measure.restrict_mono_set _ hsub)).trans (hbound x _ (by positivity))
  have hklp : MemLp k (ENNReal.ofReal q) (volume.restrict U) := by
    rw [memLp_iff]
    exact hkn.trans_lt ENNReal.ofReal_lt_top
  have hg : MemLp g 1 (volume.restrict U) := hklp.fun_mul hf
  refine ⟨memLp_one_iff_integrable.mp hg, ?_⟩
  have hg₀ : ∀ y, 0 ≤ g y := fun y =>
    mul_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _) (vecEuclideanNorm_nonneg _)
  have heq : ENNReal.ofReal (∫ y in U, g y) = eLpNorm g 1 (volume.restrict U) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal
      (memLp_one_iff_integrable.mp hg) (Filter.Eventually.of_forall hg₀)]
    · exact lintegral_congr fun y => (Real.enorm_eq_ofReal (hg₀ y)).symm
    · exact hg.aestronglyMeasurable
  have hmul : eLpNorm g 1 (volume.restrict U) ≤
      eLpNorm k (ENNReal.ofReal q) (volume.restrict U) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict U) :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := k) (f := f) (by norm_num)
  rw [heq]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le, ← mul_assoc] at hkn
  rw [show ENNReal.ofReal p = _ from twoDim_exp_eq] at hmul
  exact hmul.trans (mul_le_mul_left hkn _)

private theorem matNorm_le_dim_sq_of_abs_le (M : Mat d) {a : ℝ}
    (hM : ∀ i j, |M i j| ≤ a) : matNorm M ≤ (d : ℝ) ^ 2 * a := by
  have hsum₀ : 0 ≤ ∑ i, ∑ j, |M i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum : matNorm M ≤ ∑ i, ∑ j, |M i j| := by
    rw [matNorm, Real.sqrt_le_left hsum₀]
    have h := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := (Finset.univ : Finset (Fin d × Fin d))) (f := fun ij => |M ij.1 ij.2|)
      (fun ij _ => abs_nonneg (M ij.1 ij.2))
    simpa only [Fintype.sum_prod_type, sq_abs] using h
  refine hsum.trans ?_
  calc
    _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, a :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hM i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem matNorm_homotopy_of_entry_bound (M : Mat d) {K iR : ℝ}
    (hK : 0 ≤ K) (hiR : 0 ≤ iR) (hM : ∀ i j, ‖M i j‖ₑ ≤ ENNReal.ofReal K * ENNReal.ofReal iR) :
    matNorm M ≤ ((d : ℝ) ^ 2 * K) * iR := by
  rw [mul_assoc]
  apply matNorm_le_dim_sq_of_abs_le M
  intro i j
  have h := hM i j
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hK] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hiR)).mp h

/-- The pointwise Frobenius bounds for both radial ball homotopies in
Section 8, in the form needed at Section 8. -/
theorem exists_sweep_homotopy_riesz_bound (hd : 2 ≤ d) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ euclideanBall 0 1) (hθ₁ : (∫ x, θ x) = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ x ∈ euclideanBall c R,
      ∀ {F : Vec d → Vec d}, VecMemLp (2 * d : ℕ) (euclideanBall c R) F →
      let u := ∫ y in euclideanBall c R, vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) *
        vecEuclideanNorm (F y)
      matNorm (inwardHomotopy c R (scaledRoundDensity c R θ) F x) ≤ C * u ∧
        matNorm (roundHomotopy c R (scaledRoundDensity c R θ) F x) ≤ C * u := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  let d := k + 2
  obtain ⟨K, hK, hI⟩ := enorm_inwardHomotopy_le hd hθ.continuous hθc hθs
  obtain ⟨M, hM⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let A := 4 * 4 ^ (k + 1) * M
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨_, _, hRi⟩ := exists_sweep_riesz_bound hd
  refine ⟨(d : ℝ) ^ 2 * max K A, by positivity, ?_⟩
  intro c R hR x hx F hF u
  let U := euclideanBall c R
  let g := fun y => vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) * vecEuclideanNorm (F y)
  have hg₀ : ∀ y, 0 ≤ g y := fun _ =>
    mul_nonneg (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _) (vecEuclideanNorm_nonneg _)
  have hu : 0 ≤ u := integral_nonneg hg₀
  have hg : IntegrableOn g U := (hRi c hR x hx hF).1
  have hpow (y : Vec d) :
      (vecEuclideanNorm (x - y) ^ (d - 1))⁻¹ = vecEuclideanNorm (x - y) ^ (1 - (d : ℝ)) := by
    rw [show (1 : ℝ) - (d : ℝ) = -((d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by dsimp [d]; omega : 1 ≤ d)]; push_cast; ring,
      Real.rpow_neg (vecEuclideanNorm_nonneg _), Real.rpow_natCast]
  have he :
      (∫⁻ y in U, ENNReal.ofReal (g y)) = ENNReal.ofReal u :=
    (ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hg₀)).symm
  have hθsR := scaledRoundDensity_properties c hR hθ hθc hθs hθ₁
  have hθzero : ∀ y ∉ U, scaledRoundDensity c R θ y = 0 :=
    fun y hy => image_eq_zero_of_notMem_tsupport (fun ht => hy (hθsR.2.2.1 ht))
  have hθM : ∀ y, |scaledRoundDensity c R θ y| ≤ M / R ^ d := by
    intro y
    have h := hM (R⁻¹ • (y - c))
    rw [Real.norm_eq_abs] at h
    simp only [scaledRoundDensity, abs_mul, abs_inv, abs_pow, abs_of_pos hR, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hFm : AEMeasurable F (volume.restrict U) :=
    aemeasurable_pi_iff.2 fun i => (hF i).aestronglyMeasurable.aemeasurable
  have hRI : lintegralRieszOn U (fun y => ENNReal.ofReal (vecEuclideanNorm (F y))) x =
      ENNReal.ofReal u := by
    rw [← he]
    apply lintegral_congr
    intro y
    exact (ENNReal.ofReal_mul (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _)).symm
  constructor
  · apply matNorm_homotopy_of_entry_bound _ (hK.trans (le_max_left _ _)) hu
    intro i j
    have h := hI c hR F x hx i j
    have heI : (∫⁻ y in U, ENNReal.ofReal
        ((vecEuclideanNorm (x - y) ^ (k + 1))⁻¹ * vecEuclideanNorm (F y))) =
        ENNReal.ofReal u := by
      rw [← he]
      apply lintegral_congr
      intro y
      exact congrArg (fun t : ℝ => ENNReal.ofReal (t * vecEuclideanNorm (F y))) (hpow y)
    change _ ≤ ENNReal.ofReal K * (∫⁻ y in U, ENNReal.ofReal
        ((vecEuclideanNorm (x - y) ^ (k + 1))⁻¹ * vecEuclideanNorm (F y))) at h
    rw [heI] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  · apply matNorm_homotopy_of_entry_bound _ (hA.trans (le_max_right _ _)) hu
    intro i j
    have h := enorm_roundHomotopy_apply_le_riesz hθsR.1.continuous hR hθzero hθM hx hFm i j
    rw [hRI] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right K A)) _)

end IsotropicDrift.Foundations.SweepCore
