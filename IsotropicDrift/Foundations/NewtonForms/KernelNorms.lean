/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.Mollifier
import IsotropicDrift.Foundations.CZ.TruncatedNewton
import IsotropicDrift.Foundations.Gluing.LevelInterface
import IsotropicDrift.Foundations.NewtonGreen.GreenPotential
import IsotropicDrift.Foundations.NewtonForms.TruncatedKernel

/-! # Norms of the truncated Newton gradient and of the mollifier

Section 11 uses `‖∇Γ_S‖_{L^{(2d)'}} + S ‖Φ_S‖_{L^{(2d)'}} ≤ C S^{1/2}` (the
bound `|j_ν| + S |g_ν| ≤ C(1+n) M` in Step 2 of the update) and
`S ‖Φ_S‖_{L^{(4d)'}} + ‖∇Γ_S‖_{L^{(4d)'}} ≤ C S^{3/4}` (the new residual). Both
are the cases `p = 2d` and `p = 4d` of the bound for the conjugate exponent
`q = p/(p-1)`, `p > d`, whose power is `S^{1 - d/p}`. The corresponding
pointwise convolution bounds against data on the ball of radius `S` are also
recorded.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE NewtonGreen

variable {d : ℕ}

/-- The `L^q` norm of the mollifier `Φ_S` is at most `C(d,q) S^{-d + d/q}`. -/
theorem exists_eLpNorm_radialMollifier_le (d : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S →
      eLpNorm (radialMollifier (d := d) S) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (C * S ^ (-(d : ℝ) + (d : ℝ) / q)) := by
  let A : ℝ := radialMollifierNormalizer d * expNegInvGlue 1
  have hA : 0 ≤ A := mul_nonneg (radialMollifierNormalizer_pos d).le (expNegInvGlue.nonneg _)
  let V : ℝ := (2 : ℝ) ^ d
  have hV : 0 ≤ V := by positivity
  refine ⟨A * V ^ q⁻¹, mul_nonneg hA (Real.rpow_nonneg hV _), fun {S} hS => ?_⟩
  let B : Set (Vec d) := Set.univ.pi fun _ => Icc (-S) S
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hvol : volume B = ENNReal.ofReal (V * S ^ d) := by
    change volume (Set.univ.pi fun _ : Fin d => Icc (-S) S) = _
    rw [volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by linarith), ← two_mul, mul_pow]
  have hsupp : Function.support (radialMollifier (d := d) S) ⊆ B := by
    intro x hx i _
    by_contra h
    refine hx (radialMollifierProfile_eq_zero d hS ?_)
    have hi : S ^ 2 ≤ x i ^ 2 := by
      rw [mem_Icc, ← abs_le, not_le] at h
      rw [← sq_abs (x i)]
      exact pow_le_pow_left₀ hS.le h.le 2
    refine hi.trans ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have hm : AEStronglyMeasurable (radialMollifier (d := d) S) volume :=
    (contDiff_radialMollifier d S).continuous.aestronglyMeasurable
  rw [← eLpNorm_restrict_eq_of_support_subset hm hsupp]
  have h := eLpNorm_le_of_ae_bound (μ := volume.restrict B) (p := ENNReal.ofReal q)
    (f := radialMollifier (d := d) S) (C := A * S ^ (-(d : ℝ))) hm.restrict
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact radialMollifier_le hS x)
  refine h.trans (le_of_eq ?_)
  rw [Measure.restrict_apply_univ, hvol, ENNReal.toReal_ofReal hq.le,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hV (pow_nonneg hS.le _)) (inv_nonneg.mpr hq.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hV (pow_nonneg hS.le _)) _)]
  congr 1
  rw [Real.mul_rpow hV (pow_nonneg hS.le _), Real.rpow_add hS, ← Real.rpow_natCast S d,
    ← Real.rpow_mul hS.le, div_eq_mul_inv]
  ring

/-- `‖∇Γ_S‖_{L^q} + S ‖Φ_S‖_{L^q} ≤ C(d,q) S^{1 - d + d/q}` for subcritical `q`. -/
theorem exists_eLpNorm_truncatedNewton_add_mollifier_le (d : ℕ) (hd : 3 ≤ d) {q : ℝ}
    (hq : 1 ≤ q) (hsub : ((d : ℝ) - 1) * q < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S →
      eLpNorm (fun x : Vec d => vecEuclideanNorm (fun i =>
            euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) x))
          (ENNReal.ofReal q) volume +
        ENNReal.ofReal S * eLpNorm (radialMollifier (d := d) S) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal (C * S ^ (1 - (d : ℝ) + (d : ℝ) / q)) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  obtain ⟨C₁, hC₁, h₁⟩ := eLpNorm_truncatedFundamental_radialMollifier_deriv_le hd hq0 hsub
  obtain ⟨C₂, hC₂, h₂⟩ := exists_eLpNorm_radialMollifier_le d hq0
  refine ⟨(d : ℝ) * C₁ + C₂, add_nonneg (mul_nonneg (Nat.cast_nonneg d) hC₁) hC₂,
    fun {S} hS => ?_⟩
  let e : ℝ := 1 - (d : ℝ) + (d : ℝ) / q
  have hSe : 0 ≤ S ^ e := Real.rpow_nonneg hS.le _
  let K := fun i : Fin d => euclideanCoordDeriv i (truncatedFundamental (radialMollifier S))
  have hKm (i : Fin d) : AEStronglyMeasurable (K i) volume :=
    (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
  have hvec : eLpNorm (fun x => vecEuclideanNorm (fun i => K i x)) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((d : ℝ) * C₁ * S ^ e) := by
    have hle : eLpNorm (fun x => vecEuclideanNorm (fun i => K i x)) (ENNReal.ofReal q) volume ≤
        eLpNorm (∑ i, fun x => ‖K i x‖) (ENNReal.ofReal q) volume := by
      refine eLpNorm_mono_real
        (measurable_vecEuclideanNorm.comp_aemeasurable
          (aemeasurable_pi_iff.mpr fun i => (hKm i).aemeasurable)).aestronglyMeasurable
        fun x => ?_
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Finset.sum_apply]
      refine (sq_le_sq₀ (vecEuclideanNorm_nonneg _)
        (Finset.sum_nonneg fun i _ => norm_nonneg _)).mp ?_
      rw [vecEuclideanNorm_sq]
      have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i => ‖K i x‖) fun i _ => norm_nonneg _
      refine le_trans (le_of_eq ?_) h
      change ∑ i, K i x * K i x = ∑ i, ‖K i x‖ ^ 2
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    refine hle.trans ((eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hq)).trans ?_)
    have hterm (i : Fin d) : eLpNorm (fun x => ‖K i x‖) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (C₁ * S ^ e) := by
      rw [eLpNorm_norm _ (hKm i)]
      exact h₁ hS i
    refine (Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d), mul_assoc]
  have hmol : ENNReal.ofReal S * eLpNorm (radialMollifier (d := d) S) (ENNReal.ofReal q)
      volume ≤ ENNReal.ofReal (C₂ * S ^ e) := by
    refine (mul_le_mul_right (h₂ hS) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hS.le]
    congr 1
    have hpow : S * S ^ (-(d : ℝ) + (d : ℝ) / q) = S ^ e := by
      rw [show e = 1 + (-(d : ℝ) + (d : ℝ) / q) by dsimp only [e]; ring,
        Real.rpow_add hS 1, Real.rpow_one]
    rw [← hpow]
    ring
  refine (add_le_add hvec hmol).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hC₁) hSe)
    (mul_nonneg hC₂ hSe)]
  congr 1
  ring

private theorem conjugate_subcritical {p : ℝ} (hd : 3 ≤ d) (hp : (d : ℝ) < p) :
    Real.HolderConjugate p (p / (p - 1)) ∧ ((d : ℝ) - 1) * (p / (p - 1)) < d ∧
      1 - (d : ℝ) + (d : ℝ) / (p / (p - 1)) = 1 - (d : ℝ) / p := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p - 1 := by linarith
  refine ⟨Real.HolderConjugate.conjExponent hp1, ?_, ?_⟩
  · rw [mul_div_assoc', div_lt_iff₀ hpm]
    linarith
  · field_simp
    ring

private theorem abs_integral_kernel_le [NeZero d] {p q M : ℝ}
    (hpq : Real.HolderConjugate p q) {K F : Vec d → ℝ}
    (hK : AEStronglyMeasurable K volume) {S : ℝ} (hS : 0 < S)
    (hsupp : ∀ y ∉ euclideanClosedBall (0 : Vec d) S, K y = 0)
    (hM : 0 ≤ M) (hKn : eLpNorm K (ENNReal.ofReal q) volume ≤ ENNReal.ofReal M)
    (x : Vec d) (hF : MemLp F (ENNReal.ofReal p) (volumeOn (euclideanBall x S))) :
    |∫ y, K (x - y) * F y| ≤
      M * (eLpNorm F (ENNReal.ofReal p) (volumeOn (euclideanBall x S))).toReal := by
  let B := euclideanBall x S
  have hBm : MeasurableSet B := measurableSet_euclideanBall _ _
  have hae : (fun y => K (x - y) * F y) =ᵐ[volume] B.indicator fun y => K (x - y) * F y := by
    have hnull : volume (euclideanSphere x S) = 0 := Gluing.volume_euclideanSphere x hS
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
    by_cases hyB : y ∈ B
    · rw [indicator_of_mem hyB]
    rw [indicator_of_notMem hyB, hsupp (x - y), zero_mul]
    intro h
    rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS.le, sub_zero,
      vecEuclideanNorm_sub_comm] at h
    rw [show (y ∈ B) = (vecEuclideanNorm (y - x) < S) from
      propext (mem_euclideanBall_iff_vecEuclideanNorm_lt hS), not_lt] at hyB
    refine hy ?_
    change vecNormSq (y - x) = S ^ 2
    rw [← vecEuclideanNorm_sq, le_antisymm h hyB]
  have hKx : AEStronglyMeasurable (fun y => K (x - y)) volume :=
    hK.comp_quasiMeasurePreserving
      (volume.measurePreserving_sub_left x).quasiMeasurePreserving
  have hKxn : eLpNorm (fun y => K (x - y)) (ENNReal.ofReal q) (volume.restrict B) ≤
      ENNReal.ofReal M := by
    refine (eLpNorm_restrict_le _ _ _ _).trans (le_trans (le_of_eq ?_) hKn)
    exact eLpNorm_comp_measurePreserving hK (volume.measurePreserving_sub_left x)
  rw [integral_congr_ae hae, integral_indicator hBm]
  exact NewtonGreen.abs_integral_mul_le_of_eLpNorm hpq hF hKxn hM

/-- `|∂ᵢΓ_S * F (x)| ≤ C(d,p) S^{1 - d/p} ‖F‖_{L^p(B_S(x))}` for `p > d`. -/
theorem exists_abs_truncatedNewton_gradient_convolution_le (d : ℕ) (hd : 3 ≤ d) {p : ℝ}
    (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ (i : Fin d) (x : Vec d) {F : Vec d → ℝ},
      MemLp F (ENNReal.ofReal p) (volumeOn (euclideanBall x S)) →
      |∫ y, euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) (x - y) * F y| ≤
        C * S ^ (1 - (d : ℝ) / p) *
          (eLpNorm F (ENNReal.ofReal p) (volumeOn (euclideanBall x S))).toReal := by
  obtain ⟨hpq, hsub, hexp⟩ := conjugate_subcritical hd hp
  obtain ⟨C, hC, h⟩ := eLpNorm_truncatedFundamental_radialMollifier_deriv_le hd hpq.symm.pos hsub
  have : NeZero d := ⟨by omega⟩
  refine ⟨C, hC, fun {S} hS i x {F} hF => ?_⟩
  have h' := h hS i
  rw [hexp] at h'
  exact abs_integral_kernel_le hpq (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable hS
    (fun y hy => CZ.truncated_newton_gradient_eq_zero_off_ball hd hS i hy)
    (mul_nonneg hC (Real.rpow_nonneg hS.le _)) h' x hF

/-- `S |Φ_S * F (x)| ≤ C(d,p) S^{1 - d/p} ‖F‖_{L^p(B_S(x))}` for `p > d`. -/
theorem exists_abs_radialMollifier_convolution_le (d : ℕ) (hd : 3 ≤ d) {p : ℝ}
    (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S → ∀ (x : Vec d) {F : Vec d → ℝ},
      MemLp F (ENNReal.ofReal p) (volumeOn (euclideanBall x S)) →
      S * |∫ y, radialMollifier S (x - y) * F y| ≤
        C * S ^ (1 - (d : ℝ) / p) *
          (eLpNorm F (ENNReal.ofReal p) (volumeOn (euclideanBall x S))).toReal := by
  obtain ⟨hpq, -, hexp⟩ := conjugate_subcritical hd hp
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_radialMollifier_le d hpq.symm.pos
  have : NeZero d := ⟨by omega⟩
  refine ⟨C, hC, fun {S} hS x {F} hF => ?_⟩
  have hsupp (y : Vec d) (hy : y ∉ euclideanClosedBall (0 : Vec d) S) :
      radialMollifier S y = 0 := by
    rw [← tsupport_radialMollifier_eq_closedBall d hS] at hy
    exact image_eq_zero_of_notMem_tsupport hy
  have h' := abs_integral_kernel_le hpq
    (contDiff_radialMollifier d S).continuous.aestronglyMeasurable hS hsupp
    (mul_nonneg hC (Real.rpow_nonneg hS.le _)) (h hS) x hF
  refine (mul_le_mul_of_nonneg_left h' hS.le).trans_eq ?_
  have hpow : S * S ^ (-(d : ℝ) + (d : ℝ) / (p / (p - 1))) = S ^ (1 - (d : ℝ) / p) := by
    rw [← hexp, show 1 - (d : ℝ) + (d : ℝ) / (p / (p - 1)) =
      1 + (-(d : ℝ) + (d : ℝ) / (p / (p - 1))) by ring, Real.rpow_add hS 1, Real.rpow_one]
  rw [← hpow]
  ring

private theorem eLpNorm_kernel_conjugate (d : ℕ) (hd : 3 ≤ d) {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S →
      eLpNorm (fun x : Vec d => vecEuclideanNorm (fun i =>
            euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) x))
          (ENNReal.ofReal (p / (p - 1))) volume +
        ENNReal.ofReal S *
          eLpNorm (radialMollifier (d := d) S) (ENNReal.ofReal (p / (p - 1))) volume ≤
          ENNReal.ofReal (C * S ^ (1 - (d : ℝ) / p)) := by
  obtain ⟨hpq, hsub, hexp⟩ := conjugate_subcritical hd hp
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_truncatedNewton_add_mollifier_le d hd hpq.symm.lt.le hsub
  refine ⟨C, hC, fun {S} hS => ?_⟩
  rw [← hexp]
  exact h hS

/-- Section 11: `‖∇Γ_S‖_{L^{(2d)'}} + S ‖Φ_S‖_{L^{(2d)'}} ≤ C(d) S^{1/2}`. -/
theorem exists_eLpNorm_truncatedNewton_two_dim_dual_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S →
      eLpNorm (fun x : Vec d => vecEuclideanNorm (fun i =>
            euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) x))
          (ENNReal.ofReal (2 * d / (2 * d - 1))) volume +
        ENNReal.ofReal S *
          eLpNorm (radialMollifier (d := d) S) (ENNReal.ofReal (2 * d / (2 * d - 1))) volume ≤
          ENNReal.ofReal (C * S ^ (1 / 2 : ℝ)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC, h⟩ := eLpNorm_kernel_conjugate d hd (p := 2 * d) (by linarith)
  refine ⟨C, hC, fun {S} hS => ?_⟩
  have he : 1 - (d : ℝ) / (2 * d) = 1 / 2 := by
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [← he]
  exact h hS

/-- Section 11: `‖∇Γ_S‖_{L^{(4d)'}} + S ‖Φ_S‖_{L^{(4d)'}} ≤ C(d) S^{3/4}`. -/
theorem exists_eLpNorm_truncatedNewton_four_dim_dual_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : ℝ}, 0 < S →
      eLpNorm (fun x : Vec d => vecEuclideanNorm (fun i =>
            euclideanCoordDeriv i (truncatedFundamental (radialMollifier S)) x))
          (ENNReal.ofReal (4 * d / (4 * d - 1))) volume +
        ENNReal.ofReal S *
          eLpNorm (radialMollifier (d := d) S) (ENNReal.ofReal (4 * d / (4 * d - 1))) volume ≤
          ENNReal.ofReal (C * S ^ (3 / 4 : ℝ)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC, h⟩ := eLpNorm_kernel_conjugate d hd (p := 4 * d) (by linarith)
  refine ⟨C, hC, fun {S} hS => ?_⟩
  have he : 1 - (d : ℝ) / (4 * d) = 3 / 4 := by
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [← he]
  exact h hS

end IsotropicDrift.Foundations.NewtonForms
