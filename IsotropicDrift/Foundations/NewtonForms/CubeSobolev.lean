/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.Cube
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Sobolev.Inequalities.SobolevPoincare
import IsotropicDrift.Foundations.CZ.CubeSineWeak
import SobolevStatements.ConvexSobolevPoincare

/-! # The scale-invariant Sobolev inequality on a cube

`‖u‖_{L^{2*}(U)} ≤ C(d) ‖∇u‖₂ + R⁻¹ ‖u‖₂` for `u ∈ H¹(U)` on a cube `U` of side
`R`, in dimension `d ≥ 3`. Used for the `L²(E)` bound of the Dirichlet gradient
in Section 15.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.NewtonForms

open PDE CZ

variable {d : ℕ}

local notation "Q" => Extension.openCube

private theorem volume_openCube_toReal (z : Vec d) {R : ℝ} (hR : 0 < R) :
    (volume (Q z (R / 2))).toReal = R ^ d := by
  have h : Q z (R / 2) = Set.univ.pi fun i => Ioo (z i - R / 2) (z i + R / 2) := by
    unfold Extension.openCube Homogenization.Box
    rfl
  rw [h, Real.volume_pi_Ioo_toReal (fun i => by linarith)]
  rw [Finset.prod_congr rfl fun i _ => show z i + R / 2 - (z i - R / 2) = R by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The scale-invariant Sobolev inequality on a cube of side `R`:
`‖u‖_{2*} ≤ C(d) ‖∇u‖₂ + R⁻¹ ‖u‖₂`. -/
theorem exists_cube_sobolev_two (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {R : ℝ}, 0 < R →
      ∀ u : H1Function (Q z (R / 2)),
        eLpNorm u.toFun (ENNReal.ofReal (sobolevConjugate d 2)) (volumeOn (Q z (R / 2))) ≤
          ENNReal.ofReal C *
              eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volumeOn (Q z (R / 2))) +
            ENNReal.ofReal R⁻¹ * eLpNorm u.toFun 2 (volumeOn (Q z (R / 2))) := by
  obtain ⟨C, hC, hb⟩ := exists_convexSobolevPoincare_constant d (by omega)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h2d : (2 : ℝ) < d := by linarith
  let K : ℝ := C * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2))
  have hK : 0 ≤ K :=
    mul_nonneg hC.le (div_nonneg (by linarith) (by linarith))
  refine ⟨K * Real.sqrt d, mul_nonneg hK (Real.sqrt_nonneg _), fun z {R} hR u => ?_⟩
  let U := Q z (R / 2)
  let μ := volumeOn U
  let q : ℝ := sobolevConjugate d 2
  have hq : 0 < q := sobolevConjugate_pos two_pos h2d
  have hq2 : 2 ≤ q := by
    change 2 ≤ (d : ℝ) * 2 / ((d : ℝ) - 2)
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hvol : volume U = ENNReal.ofReal R ^ (d : ℝ) := by
    have hfin : volume U ≠ ⊤ :=
      (isOpenBoundedConvexDomain_openCube z R).isBoundedDomain.isBounded.measure_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin, volume_openCube_toReal z hR, ENNReal.ofReal_pow hR.le,
      ENNReal.rpow_natCast]
  have hR0 : ENNReal.ofReal R ≠ 0 := (ENNReal.ofReal_pos.mpr hR).ne'
  have hRt : ENNReal.ofReal R ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm0 : volume U ≠ 0 := by
    rw [hvol]
    exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hR0) hRt).ne'
  have hmt : volume U ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg d) hRt
  have hμ : μ univ = volume U := Measure.restrict_apply_univ U
  have hscale : volume U ^ (1 / q) * (volume U)⁻¹ ^ (1 / 2 : ℝ) =
      ENNReal.ofReal R⁻¹ := by
    rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hm0 hmt, hvol,
      ← ENNReal.rpow_mul, ENNReal.ofReal_inv_of_pos hR, ← ENNReal.rpow_neg_one]
    congr 1
    change (d : ℝ) * (1 / ((d : ℝ) * 2 / ((d : ℝ) - 2)) + -(1 / 2)) = -1
    have h1 : (d : ℝ) ≠ 0 := by positivity
    have h2 : (d : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  have hne : U.Nonempty := ⟨z, fun i _ => ⟨by linarith, by linarith⟩⟩
  have hD : HasEuclideanDiameterLE U (Real.sqrt d * R) := by
    intro x hx y hy
    have hco (i : Fin d) : (x - y) i ^ 2 ≤ R ^ 2 := by
      have hxi := hx i (mem_univ i)
      have hyi := hy i (mem_univ i)
      refine sq_le_sq' ?_ ?_
      · rw [Pi.sub_apply]
        linarith only [hxi.1, hyi.2]
      · rw [Pi.sub_apply]
        linarith only [hxi.2, hyi.1]
    have hsum : vecNormSq (x - y) ≤ (d : ℝ) * R ^ 2 := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hco i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      refine le_trans (le_of_eq ?_) h
      change ∑ i, (x - y) i * (x - y) i = ∑ i, (x - y) i ^ 2
      exact Finset.sum_congr rfl fun i _ => (sq ((x - y) i)).symm
    refine (sq_le_sq₀ (vecEuclideanNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) hR.le)).mp ?_
    rw [vecEuclideanNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact hsum
  let w : W1pFunction U (ENNReal.ofReal 2) :=
    { toFun := u.toFun
      grad := u.grad
      memLp := by rw [ENNReal.ofReal_ofNat]; exact u.memL2
      gradMemLp := by rw [ENNReal.ofReal_ofNat]; exact u.gradMemL2
      hasWeakGradient := u.hasWeakGradient }
  have h := hb 2 one_le_two h2d U (Real.sqrt d * R)
    (isOpenBoundedConvexDomain_openCube z R) hne hD w
  let a := integralAverage U u.toFun
  let G := eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 μ
  have hmean {s : ℝ≥0∞} (f : Vec d → ℝ) :
      eLpMeanNormOn U s f = (volume U)⁻¹ ^ (1 / s).toReal * eLpNorm f s μ :=
    eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hmt.lt_top s f
  have hs1 : (1 / ENNReal.ofReal q).toReal = 1 / q := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le, one_div]
  have hs2 : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have h' : (volume U)⁻¹ ^ (1 / q) * eLpNorm (fun x => u.toFun x - a) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (K * (Real.sqrt d * R)) * ((volume U)⁻¹ ^ (1 / 2 : ℝ) * G) := by
    have h0 : eLpMeanNormOn U (ENNReal.ofReal q) (fun x => u.toFun x - a) ≤
        ENNReal.ofReal (K * (Real.sqrt d * R)) *
          eLpMeanNormOn U (2 : ℝ≥0∞) (fun x => vecEuclideanNorm (u.grad x)) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm]
      exact h
    rwa [hmean, hmean, hs1, hs2] at h0
  have hosc : eLpNorm (fun x => u.toFun x - a) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (K * Real.sqrt d) * G := by
    have hone : volume U ^ (1 / q) * (volume U)⁻¹ ^ (1 / q) = 1 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_inv_cancel hm0 hmt, ENNReal.one_rpow]
    have hc : ENNReal.ofReal (K * (Real.sqrt d * R)) * ENNReal.ofReal R⁻¹ =
        ENNReal.ofReal (K * Real.sqrt d) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hK (mul_nonneg (Real.sqrt_nonneg _) hR.le))]
      congr 1
      field_simp
    calc eLpNorm (fun x => u.toFun x - a) (ENNReal.ofReal q) μ
        = volume U ^ (1 / q) * ((volume U)⁻¹ ^ (1 / q) *
            eLpNorm (fun x => u.toFun x - a) (ENNReal.ofReal q) μ) := by
          rw [← mul_assoc, hone, one_mul]
      _ ≤ volume U ^ (1 / q) * (ENNReal.ofReal (K * (Real.sqrt d * R)) *
            ((volume U)⁻¹ ^ (1 / 2 : ℝ) * G)) := mul_le_mul_right h' _
      _ = ENNReal.ofReal (K * (Real.sqrt d * R)) *
            (volume U ^ (1 / q) * (volume U)⁻¹ ^ (1 / 2 : ℝ)) * G := by ring
      _ = _ := by rw [hscale, hc]
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; exact hmt.lt_top⟩
  have hum : AEStronglyMeasurable u.toFun μ := u.memL2.aestronglyMeasurable
  have ha : ‖a‖ₑ ≤ (volume U)⁻¹ * (eLpNorm u.toFun 2 μ * volume U ^ (1 / 2 : ℝ)) := by
    have h1 : ‖∫ x, u.toFun x ∂μ‖ₑ ≤ eLpNorm u.toFun 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm hum]
      exact enorm_integral_le_lintegral_enorm _
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2)
      one_le_two hum
    rw [hμ, show (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal : ℝ) = 1 / 2 by norm_num] at h2
    have hpos : 0 < (volume U).toReal := ENNReal.toReal_pos hm0 hmt
    change ‖(volume U).toReal⁻¹ * ∫ x, u.toFun x ∂μ‖ₑ ≤ _
    rw [enorm_mul, Real.enorm_of_nonneg (inv_nonneg.mpr hpos.le),
      ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hmt]
    exact mul_le_mul_right (h1.trans h2) _
  have hconst : eLpNorm (fun _ : Vec d => a) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal R⁻¹ * eLpNorm u.toFun 2 μ := by
    have hμ0 : μ ≠ 0 := fun h0 => hm0 (by rw [← hμ, h0]; rfl)
    rw [eLpNorm_const a (ENNReal.ofReal_pos.mpr hq).ne' hμ0, hμ,
      ENNReal.toReal_ofReal hq.le]
    have hcancel : (volume U)⁻¹ * volume U ^ (1 / 2 : ℝ) =
        (volume U)⁻¹ ^ (1 / 2 : ℝ) := by
      rw [ENNReal.inv_rpow (volume U) (1 / 2), ← ENNReal.rpow_neg, ← ENNReal.rpow_neg_one,
        ← ENNReal.rpow_add _ _ hm0 hmt]
      norm_num
    calc ‖a‖ₑ * volume U ^ (1 / q)
        ≤ ((volume U)⁻¹ * (eLpNorm u.toFun 2 μ * volume U ^ (1 / 2 : ℝ))) *
            volume U ^ (1 / q) := mul_le_mul_left ha _
      _ = (volume U ^ (1 / q) * ((volume U)⁻¹ * volume U ^ (1 / 2 : ℝ))) *
            eLpNorm u.toFun 2 μ := by ring
      _ = _ := by rw [hcancel, hscale]
  have hsum : u.toFun = (fun x => u.toFun x - a) + fun _ => a := by
    funext x
    rw [Pi.add_apply, sub_add_cancel]
  have hq1 : 1 ≤ ENNReal.ofReal q :=
    ENNReal.one_le_ofReal.mpr (one_le_two.trans hq2)
  calc eLpNorm u.toFun (ENNReal.ofReal q) μ
      = eLpNorm ((fun x => u.toFun x - a) + fun _ => a) (ENNReal.ofReal q) μ := by
        rw [← hsum]
    _ ≤ eLpNorm (fun x => u.toFun x - a) (ENNReal.ofReal q) μ +
          eLpNorm (fun _ : Vec d => a) (ENNReal.ofReal q) μ := eLpNorm_add_le hq1
    _ ≤ _ := add_le_add hosc hconst

end IsotropicDrift.Foundations.NewtonForms
