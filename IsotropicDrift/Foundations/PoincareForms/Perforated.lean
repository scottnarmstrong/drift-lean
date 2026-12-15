/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.PoincareForms.Domains
public import IsotropicDrift.Foundations.Poincare.PerforationGeometry
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Sobolev.Mean
import IsotropicDrift.Foundations.Poincare.UniformPerforated
import PDEFoundation.Measure.LpPower
import PDEFoundation.Sobolev.W1p.EuclideanGradient

/-! # Poincaré on perforated balls and shells

The `L²` Poincaré inequality on a ball or round shell with separated round holes,
in plain and underlined norms, with a constant depending only on `d` and the
ratios (Section 8).

Wraps `Foundations.Poincare.exists_uniform_poincare_sq_on_perforated_ball` and
`Foundations.Poincare.exists_uniform_poincare_sq_on_perforated_roundAnnulus`.
The critical Sobolev–Poincaré forms on these domains are already stated with
norms in `Foundations.Poincare.PerforatedSobolev`.
-/

public section

namespace IsotropicDrift.Foundations.PoincareForms

open PDE MeasureTheory Set
open scoped ENNReal
open IsotropicDrift.Foundations (roundAnnulus)
open IsotropicDrift.Foundations.Poincare (perforated)

variable {d : ℕ}

/-- A squared mean-centred Poincaré inequality, restated with `L²` norms. -/
theorem eLpNorm_two_sub_average_le_of_sq {U : Set (Vec d)} (hfin : volume U ≠ ∞) {L : ℝ}
    (hL : 0 ≤ L) (u : H1Function U)
    (h : (∫ x in U, (u.toFun x - integralAverage U u.toFun) ^ 2) ≤
      L ^ 2 * ∫ x in U, vecNormSq (u.grad x)) :
    eLpNorm (fun x => u.toFun x - integralAverage U u.toFun) 2 (volume.restrict U) ≤
      ENNReal.ofReal L *
        eLpNorm (fun x => vecEuclideanNorm (u.grad x)) 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hfin
  set f := fun x => u.toFun x - integralAverage U u.toFun
  set g := fun x => vecEuclideanNorm (u.grad x)
  have hf : MemLp f 2 (volume.restrict U) := MemLp.sub u.memL2 (memLp_const _)
  have hg : MemLp g 2 (volume.restrict U) := by
    have hm : ∀ i, MemLp (fun x => u.grad x i) 2 (volume.restrict U) := u.gradMemL2
    let w : W1pFunction U 2 :=
      { toFun := u.toFun, grad := u.grad, memLp := u.memL2, gradMemLp := hm
        hasWeakGradient := u.hasWeakGradient }
    exact w.gradMemLp.memLp_vecEuclideanNorm
  have hgsq : (∫ x in U, g x ^ 2) = ∫ x in U, vecNormSq (u.grad x) :=
    integral_congr_ae (ae_of_all _ fun x => Real.sq_sqrt (vecNormSq_nonneg _))
  rw [← ENNReal.toReal_le_toReal hf.eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hL]
  refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero
    (mul_nonneg hL ENNReal.toReal_nonneg) ?_
  rw [mul_pow, toReal_eLpNorm_two_sq_eq_integral_sq hf,
    toReal_eLpNorm_two_sq_eq_integral_sq hg, hgsq]
  exact h

/-- Poincaré on a ball with separated round holes. -/
theorem exists_poincare_perforated_ball (hd : 2 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (x : Vec d) (R : ℝ), 0 < R →
      ∀ (z : ι → Vec d) (r : ι → ℝ), (∀ i, 0 < r i) →
      (∀ i, euclideanClosedBall (z i) (q * r i) ⊆ euclideanBall x R) →
      (Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (q * r i))
        (euclideanClosedBall (z j) (q * r j))) →
      ∀ u : H1Function (perforated (euclideanBall x R) z r),
        avgLpNorm 2 (perforated (euclideanBall x R) z r)
            (fun y => u.toFun y -
              integralAverage (perforated (euclideanBall x R) z r) u.toFun) ≤
          ENNReal.ofReal (C * R) *
            avgLpNorm 2 (perforated (euclideanBall x R) z r)
              (fun y => vecEuclideanNorm (u.grad y)) := by
  obtain ⟨C, hC, h⟩ := Poincare.exists_uniform_poincare_sq_on_perforated_ball hd hq
  refine ⟨Real.sqrt C + 1, by positivity, fun x R hR z r hr hsub hdisj u => ?_⟩
  have hfin : volume (perforated (euclideanBall x R) z r) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono sdiff_subset) (volume_euclideanBall_lt_top' x hR)).ne
  refine avgLpNorm_le_mul_of_eLpNorm_le hfin
    (eLpNorm_two_sub_average_le_of_sq hfin (by positivity) u ?_)
  refine (h x R hR z r hr hsub hdisj u).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => vecNormSq_nonneg _))
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)
  calc C = Real.sqrt C ^ 2 := (Real.sq_sqrt hC).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2

/-- Poincaré on a round shell with separated round holes. -/
theorem exists_poincare_perforated_shell (hd : 2 ≤ d) {Q q : ℝ} (hQ : 1 < Q) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (x : Vec d) (R : ℝ), 0 < R →
      ∀ (z : ι → Vec d) (r : ι → ℝ), (∀ i, 0 < r i) →
      (∀ i, euclideanClosedBall (z i) (q * r i) ⊆ roundAnnulus x R (Q * R)) →
      (Pairwise fun i j => Disjoint (euclideanClosedBall (z i) (q * r i))
        (euclideanClosedBall (z j) (q * r j))) →
      ∀ u : H1Function (perforated (roundAnnulus x R (Q * R)) z r),
        avgLpNorm 2 (perforated (roundAnnulus x R (Q * R)) z r)
            (fun y => u.toFun y -
              integralAverage (perforated (roundAnnulus x R (Q * R)) z r) u.toFun) ≤
          ENNReal.ofReal (C * R) *
            avgLpNorm 2 (perforated (roundAnnulus x R (Q * R)) z r)
              (fun y => vecEuclideanNorm (u.grad y)) := by
  obtain ⟨C, hC, h⟩ := Poincare.exists_uniform_poincare_sq_on_perforated_roundAnnulus hd hQ hq
  refine ⟨Real.sqrt C + 1, by positivity, fun x R hR z r hr hsub hdisj u => ?_⟩
  have hQR : 0 ≤ Q * R := mul_nonneg (zero_le_one.trans hQ.le) hR.le
  have hfin : volume (perforated (roundAnnulus x R (Q * R)) z r) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono sdiff_subset)
      (Foundations.volume_roundAnnulus_lt_top x R hQR)).ne
  refine avgLpNorm_le_mul_of_eLpNorm_le hfin
    (eLpNorm_two_sub_average_le_of_sq hfin (by positivity) u ?_)
  refine (h x R hR z r hr hsub hdisj u).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => vecNormSq_nonneg _))
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)
  calc C = Real.sqrt C ^ 2 := (Real.sq_sqrt hC).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2

end IsotropicDrift.Foundations.PoincareForms

end
