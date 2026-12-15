/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Sobolev.H1.Pairing
public import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.PoincareForms.Wirtinger
import PDEFoundation.Sobolev.H1.VectorL2Bounds
import PDEFoundation.Measure.LpPower
import Mathlib.MeasureTheory.Integral.Average

/-!
# The mean and oscillation of a cell test

Use the signed average of the vector residual for the constant part of
the test, and Poincaré–Wirtinger for its oscillation (Section 11).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ}

private theorem sqrt_integral_sub_average_sq_le (c : Vec d) {l : ℝ} (hl : 0 < l)
    (w : H1Function (cube c l)) :
    Real.sqrt (∫ x in cube c l, (w.toFun x - ⨍ y in cube c l, w.toFun y) ^ 2) ≤
      ((2 : ℝ) ^ d * (Real.sqrt d * l)) *
        Real.sqrt (∫ x in cube c l, vecNormSq (w.grad x)) := by
  let Q := cube c l
  let m := ⨍ y in Q, w.toFun y
  let K := (2 : ℝ) ^ d * (Real.sqrt d * l)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr (PoincareForms.volume_cube_lt_top c hl).ne
  have hw : MemLp (fun x => w.toFun x - m) 2 (volume.restrict Q) := w.memL2.sub (memLp_const _)
  have hD : MemVectorL2On Q w.grad := w.gradMemL2
  have ht : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  let w₂ : W1pFunction Q (ENNReal.ofReal 2) :=
    ⟨w.toFun, w.grad, ht.symm ▸ w.memL2, fun i => ht.symm ▸ w.gradMemL2 i, w.hasWeakGradient⟩
  have h := PoincareForms.poincareWirtinger_cube (p := 2) (by norm_num) c hl w₂
  have h' : eLpNorm (fun x => w.toFun x - m) 2 (volume.restrict Q) ≤
      ENNReal.ofReal K * eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict Q) := by
    simpa only [ht, integralAverage, setAverage_eq, Q, m, K, w₂, smul_eq_mul, measureReal_def]
      using h
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hD.memLp_vecEuclideanNorm.eLpNorm_ne_top) h'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at hb
  have h₁ : Real.sqrt (∫ x in Q, (w.toFun x - m) ^ 2) =
      (eLpNorm (fun x => w.toFun x - m) 2 (volume.restrict Q)).toReal := by
    rw [← toReal_eLpNorm_two_sq_eq_integral_sq hw, Real.sqrt_sq ENNReal.toReal_nonneg]
  have h₂ : Real.sqrt (∫ x in Q, vecNormSq (w.grad x)) =
      (eLpNorm (fun x => vecEuclideanNorm (w.grad x)) 2 (volume.restrict Q)).toReal := by
    rw [← Real.sqrt_sq (show 0 ≤ (eLpNorm (fun x => vecEuclideanNorm (w.grad x))
      2 (volume.restrict Q)).toReal from ENNReal.toReal_nonneg), toReal_eLpNorm_two_sq_eq_integral_sq
      hD.memLp_vecEuclideanNorm]
    simp only [vecEuclideanNorm_sq]
  exact h₁.trans_le (hb.trans_eq (congrArg (K * ·) h₂.symm))

private theorem integral_vecDot_constant_right {Q : Set (Vec d)} {f : Vec d → Vec d}
    (hf : ∀ i, IntegrableOn (fun x => f x i) Q) (v : Vec d) :
    (∫ x in Q, vecDot (f x) v) = ∑ i, (∫ x in Q, f x i) * v i := by
  simp only [vecDot]
  rw [integral_finsetSum _ (fun i _ => (hf i).mul_const (v i))]
  simp only [integral_mul_const]

private theorem integral_coordinate_eq_volume_mul_setAverage {Q : Set (Vec d)}
    {f : Vec d → Vec d} (hf : IntegrableOn f Q) (hn : volume.real Q ≠ 0) (i : Fin d) :
    (∫ x in Q, f x i) = volume.real Q * (⨍ x in Q, f x) i := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integral_comp_comm hf
  change (∫ x in Q, f x i) = (∫ x in Q, f x) i at h
  rw [setAverage_eq, Pi.smul_apply, smul_eq_mul, ← h]
  field_simp

/-- Mean–oscillation pairing on one cube, the summand in Section 11. -/
theorem abs_setIntegral_vecDot_le_cell_mean_oscillation
    (c : Vec d) {l : ℝ} (hl : 0 < l) {g Y : Vec d → Vec d} {DY : Vec d → Mat d}
    (hg : MemVectorL2On (cube c l) g)
    (hY : MemVectorL2On (cube c l) Y) (hDm : ∀ i, MemVectorL2On (cube c l) (fun x => DY x i))
    (hDw : ∀ i, HasWeakGradientOn (cube c l) (fun x => Y x i) (fun x => DY x i)) :
    let Q := cube c l
    |∫ x in Q, vecDot (g x) (Y x)| ≤
      Real.sqrt (volume.real Q * vecNormSq (⨍ x in Q, g x)) *
        Real.sqrt (∫ x in Q, vecNormSq (Y x)) +
      Real.sqrt (∫ x in Q, vecNormSq (g x)) *
        (((2 : ℝ) ^ d * Real.sqrt d) * l *
          Real.sqrt (∑ i, ∫ x in Q, vecNormSq (DY x i))) := by
  intro Q
  let m := ⨍ x in Q, Y x
  let n := ⨍ x in Q, g x
  let A := (2 : ℝ) ^ d * Real.sqrt d * l
  have hAn : 0 ≤ A := by dsimp only [A]; positivity
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr (PoincareForms.volume_cube_lt_top c hl).ne
  have hv : 0 < volume.real Q := ENNReal.toReal_pos (PoincareForms.volume_cube_pos c hl).ne'
    (PoincareForms.volume_cube_lt_top c hl).ne
  have hgn : IntegrableOn g Q := (memLp_pi_iff.mpr hg).integrable (by norm_num)
  have hYm : IntegrableOn Y Q := (memLp_pi_iff.mpr hY).integrable (by norm_num)
  have hm : MemVectorL2On Q (fun _ => m) := fun _ => memLp_const _
  have hn : MemVectorL2On Q (fun _ => n) := fun _ => memLp_const _
  have ho : MemVectorL2On Q (fun x => Y x - m) := fun i => (hY i).sub (memLp_const _)
  have hw : (∫ x in Q, vecDot (g x) m) = ∫ x in Q, vecDot n (Y x) := by
    rw [show (fun x => vecDot n (Y x)) = (fun x => vecDot (Y x) n) from
      funext fun _ => vecDot_comm _ _]
    rw [integral_vecDot_constant_right (fun i => (hg i).integrable (by norm_num)),
      integral_vecDot_constant_right (fun i => (hY i).integrable (by norm_num))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_coordinate_eq_volume_mul_setAverage hgn hv.ne',
      integral_coordinate_eq_volume_mul_setAverage hYm hv.ne']
    change (volume.real Q * n i) * m i = (volume.real Q * m i) * n i
    ring
  have he : (∫ x in Q, vecDot (g x) (Y x)) =
      (∫ x in Q, vecDot n (Y x)) + ∫ x in Q, vecDot (g x) (Y x - m) := by
    rw [← hw, ← integral_add (integrableOn_vecDot_of_memVectorL2On hg hm)
      (integrableOn_vecDot_of_memVectorL2On hg ho)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
  have hosc : Real.sqrt (∫ x in Q, vecNormSq (Y x - m)) ≤
      A * Real.sqrt (∑ i, ∫ x in Q, vecNormSq (DY x i)) := by
    have hc (i : Fin d) : (∫ x in Q, (Y x i - m i) ^ 2) ≤
        A ^ 2 * ∫ x in Q, vecNormSq (DY x i) := by
      let w : H1Function Q := ⟨fun x => Y x i, fun x => DY x i, hY i, hDm i, hDw i⟩
      have h := sqrt_integral_sub_average_sq_le c hl w
      have ha := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integral_comp_comm hYm
      change (∫ x in Q, Y x i) = (∫ x in Q, Y x) i at ha
      have havg : (⨍ x in Q, Y x i) = m i := by
        dsimp only [m]
        rw [setAverage_eq, setAverage_eq, Pi.smul_apply, ← ha]
      change Real.sqrt (∫ x in Q, (Y x i - ⨍ y in Q, Y y i) ^ 2) ≤
        ((2 : ℝ) ^ d * (Real.sqrt d * l)) * Real.sqrt (∫ x in Q, vecNormSq (DY x i)) at h
      rw [havg, ← mul_assoc] at h
      have he := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hAn (Real.sqrt_nonneg _))).mpr h
      rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), mul_pow,
        Real.sq_sqrt (integral_nonneg fun _ => vecNormSq_nonneg _)] at he
    calc
      _ = Real.sqrt (∑ i, ∫ x in Q, (Y x i - m i) ^ 2) := by
        simp only [vecNormSq_eq_sum_sq, Pi.sub_apply]
        have hi (i : Fin d) : IntegrableOn (fun x => (Y x i - m i) ^ 2) Q := (ho i).integrable_sq
        rw [integral_finsetSum _ (fun i _ => hi i)]
      _ ≤ Real.sqrt (∑ i, A ^ 2 * ∫ x in Q, vecNormSq (DY x i)) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hc i)
      _ = _ := by rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hAn]
  have hfirst := abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul hn hY
  rw [setIntegral_const, smul_eq_mul] at hfirst
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hfirst
    ((abs_setIntegral_vecDot_le_sqrt_setIntegral_vecNormSq_mul hg ho).trans
      (mul_le_mul_of_nonneg_left hosc (Real.sqrt_nonneg _))))

end IsotropicDrift.Foundations.ConstitutiveCore
