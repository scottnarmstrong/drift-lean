/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.AnnularProjection
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.Fill.SobolevClips
import IsotropicDrift.Foundations.PoincareForms.Shells
import PDEFoundation.PDE.DirichletGradientConvergence

/-!
# Higher-exponent annular potentials

The annular gradient projection estimate and shell Poincaré bound
the mean-zero potential, uniformly in the placement and dilation
of the annulus.
-/

public section

open Set Filter MeasureTheory PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

open Foundations.Neumann Foundations.PoincareForms

variable {d : ℕ}

private theorem fill_roundAnnulus_eq (z : Vec d) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Foundations.roundAnnulus z a b = roundAnnulus z a b := by
  ext x
  exact Foundations.mem_roundAnnulus ha hb

private theorem exists_plain_poincare_annulus (hd : 2 ≤ d) {a b p : ℝ}
    (ha : 0 < a) (hab : a < b) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {r : ℝ}, 0 < r →
      let A := roundAnnulus z (r * a) (r * b)
      ∀ u : W1pFunction A (ENNReal.ofReal p),
        eLpNorm (fun x => u x - integralAverage A u) (ENNReal.ofReal p) (volumeOn A) ≤
          ENNReal.ofReal (C * r) * vecLpNorm (ENNReal.ofReal p) A u.grad := by
  have hq : 1 < b / a := (lt_div_iff₀ ha).mpr (by simpa only [one_mul] using hab)
  obtain ⟨K, hK, hKp⟩ := exists_poincare_shell hd hq hp
  refine ⟨K * a, mul_nonneg hK.le ha.le, ?_⟩
  intro z r hr A u
  have hInner : 0 < r * a := mul_pos hr ha
  have hOuter : r * a < r * b := mul_lt_mul_of_pos_left hab hr
  have hEq := fill_roundAnnulus_eq z hInner.le (hInner.trans hOuter)
  have hPos := Foundations.volume_roundAnnulus_pos (d := d) (by omega) z hInner.le hOuter
  have hFin := Foundations.volume_roundAnnulus_lt_top z (r * a) (hInner.trans hOuter).le
  rw [hEq] at hPos hFin
  have hAR : Foundations.roundAnnulus z (r * a) (b / a * (r * a)) = A := by
    rw [show b / a * (r * a) = r * b by field_simp]
    exact hEq
  have h := hKp z (r * a) hInner
  rw [hAR, show K * (r * a) = K * a * r by ring] at h
  have he := h u
  rw [avgLpNorm_eq_mul_eLpNorm _ hFin.ne, avgLpNorm_eq_mul_eLpNorm _ hFin.ne,
    mul_left_comm (ENNReal.ofReal (K * a * r))] at he
  have hi0 : (volume A)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hFin.ne
  have hit : (volume A)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hPos.ne'
  exact (ENNReal.mul_le_mul_iff_right
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hi0) hit).ne'
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hit)).mp he

/-- On square-integrable inputs with higher integrability, the chosen
annular Neumann potential has the (L^p) estimate of Section 8. -/
theorem annularFluxPotential_high_bound (hd : 2 ≤ d) {a b p : ℝ}
    (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) {r : ℝ} (hr : 0 < r),
      ∀ {Y : Vec d → Vec d} (hY : GradMemLpOn (roundAnnulus z (r * a) (r * b)) 2 Y)
        (_hYp : GradMemLpOn (roundAnnulus z (r * a) (r * b)) (ENNReal.ofReal p) Y),
      let A := roundAnnulus z (r * a) (r * b)
      let v := annularFluxPotential hd z (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) hY
      MemLp v.toFun (ENNReal.ofReal p) (volumeOn A) ∧
        eLpNorm v.toFun (ENNReal.ofReal p) (volumeOn A) ≤
          ENNReal.ofReal (C * r) * vecLpNorm (ENNReal.ofReal p) A Y := by
  obtain ⟨P, hP, hPlain⟩ := exists_plain_poincare_annulus hd ha hab
    ((by norm_num : (1 : ℝ) < 2).trans_le hp)
  obtain ⟨K, hK, hProj⟩ := annularFluxPotential_grad_bound hd ha hab hp
  refine ⟨P * K, mul_nonneg hP hK, ?_⟩
  intro z r hr Y hY hYp A v
  have hi := mul_pos hr ha
  have ho := mul_lt_mul_of_pos_left hab hr
  have hf := (Foundations.volume_roundAnnulus_lt_top z (r * a) (hi.trans ho).le).ne
  rw [fill_roundAnnulus_eq z hi.le (hi.trans ho)] at hf
  have hO := isOpen_roundAnnulus z (r * a) (r * b)
  obtain ⟨hG, hGN⟩ := hProj z hr hY hYp
  have hGN' : vecLpNorm (ENNReal.ofReal p) A v.grad ≤
      ENNReal.ofReal K * vecLpNorm (ENNReal.ofReal p) A Y := by
    rw [hG.norm_toHilbertVectorLp_eq_eLpNorm, hYp.norm_toHilbertVectorLp_eq_eLpNorm] at hGN
    exact (ENNReal.toReal_le_toReal hG.memLp_vecEuclideanNorm.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYp.memLp_vecEuclideanNorm.ne)).mp (by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK]
        exact hGN)
  have hm : MemLp v.toFun (ENNReal.ofReal p) (volumeOn A) := by
    apply fillMemLp_of_poincare hO hf v
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.memLp_vecEuclideanNorm.ne :
        ENNReal.ofReal (P * r) * vecLpNorm (ENNReal.ofReal p) A v.grad ≠ ∞)
    intro n
    let w := fillClipW1p hO hf v hG n
    have hh := hPlain z hr w
    refine hh.trans (mul_le_mul_right ?_ _)
    apply eLpNorm_mono w.gradMemLp.memLp_vecEuclideanNorm.aestronglyMeasurable
    intro x
    rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Real.norm_of_nonneg (vecEuclideanNorm_nonneg _)]
    exact fillClipH1_grad_le hO hf v n x
  let w : W1pFunction A (ENNReal.ofReal p) := ⟨v, v.grad, hm, hG, v.hasWeakGradient⟩
  have hW := hPlain z hr w
  have hMean := (annularFluxPotential_spec hd z hi ho hY).1
  change eLpNorm (fun x => v x - integralAverage A v) (ENNReal.ofReal p) (volumeOn A) ≤
    ENNReal.ofReal (P * r) * vecLpNorm (ENNReal.ofReal p) A v.grad at hW
  rw [integralAverage_eq_zero_of_meanZeroOn hMean] at hW
  simp only [sub_zero] at hW
  refine ⟨hm, hW.trans ?_⟩
  rw [show P * K * r = P * r * K by ring, ENNReal.ofReal_mul (mul_nonneg hP hr.le), mul_assoc]
  exact mul_le_mul_right hGN' _

end IsotropicDrift.Construction

end
