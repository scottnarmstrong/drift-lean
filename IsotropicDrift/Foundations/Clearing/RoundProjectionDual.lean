/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Neumann.Energy
import IsotropicDrift.Foundations.PoincareForms.ZeroPoincare
import PDEFoundation.Measure.LpConjugateBoundFromTests
import PDEFoundation.Analysis.Newtonian.WeakType.EnergyWeak
import PDEFoundation.PDE.DirichletGradientConvergence
import Mathlib.MeasureTheory.Function.Holder

/-! # The dual estimate for the round Neumann projection below exponent two -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Foundations.Clearing

open PDE Neumann

variable {d : ℕ}

private theorem abs_integral_vecDot_le_conj {U : Set (Vec d)} {p q : ℝ}
    (hpq : p.HolderConjugate q) {F Z : Vec d → Vec d}
    (hF : GradMemLpOn U (ENNReal.ofReal p) F) (hZ : GradMemLpOn U (ENNReal.ofReal q) Z) :
    |∫ x in U, vecDot (F x) (Z x)| ≤
      (euclideanFieldELpNormOn U (ENNReal.ofReal p) F).toReal *
        (euclideanFieldELpNormOn U (ENNReal.ofReal q) Z).toReal := by
  let f x := vecEuclideanNorm (F x)
  let g x := vecEuclideanNorm (Z x)
  have hf := hF.memLp_vecEuclideanNorm
  have hg := hZ.memLp_vecEuclideanNorm
  let _ := hpq.ennrealOfReal
  have hH := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) (r := 1)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  have h := enorm_integral_le_lintegral_enorm (μ := volumeOn U) (fun x => vecDot (F x) (Z x))
  have hM : (∫⁻ x, ‖vecDot (F x) (Z x)‖ₑ ∂volumeOn U) ≤
      ∫⁻ x, ‖f x * g x‖ₑ ∂volumeOn U := by
    apply lintegral_mono
    intro x
    change ‖vecDot (F x) (Z x)‖ₑ ≤ ‖f x * g x‖ₑ
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal (mul_nonneg
      (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (abs_vecDot_le_vecEuclideanNorm_mul _ _)
  have hProduct : eLpNorm (fun x => f x * g x) 1 (volumeOn U) ≤
      euclideanFieldELpNormOn U (ENNReal.ofReal p) F * euclideanFieldELpNormOn U (ENNReal.ofReal q) Z :=
    hH
  have hm : AEStronglyMeasurable (fun x => f x * g x) (volumeOn U) :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [← eLpNorm_one_eq_lintegral_enorm hm] at hM
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
    (h.trans (hM.trans hProduct))
  rwa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul] at he

/-- Section 8. On the dense energy class of data, the
projection bound at a conjugate exponent above two gives the bound below
two by symmetry of the energy pairing. This lemma uses only the weak
Neumann identities and the estimate at the conjugate exponent. -/
theorem neumann_gradient_bound_of_conjugate {U : Set (Vec d)} (hU : volume U < ∞)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) (C : ℝ) (hC : 0 ≤ C)
    (hProj : ∀ Z : Vec d → Vec d,
      GradMemLpOn U (ENNReal.ofReal (Real.conjExponent p)) Z →
      ∃ v : H1Function U, IsWeakSolution v 0 Z ∧
        GradMemLpOn U (ENNReal.ofReal (Real.conjExponent p)) v.grad ∧
        euclideanFieldELpNormOn U (ENNReal.ofReal (Real.conjExponent p)) v.grad ≤
          ENNReal.ofReal C * euclideanFieldELpNormOn U (ENNReal.ofReal (Real.conjExponent p)) Z)
    {Y : Vec d → Vec d} {u : H1Function U} (hu : IsWeakSolution u 0 Y) :
    GradMemLpOn U (ENNReal.ofReal p) u.grad ∧
      euclideanFieldELpNormOn U (ENNReal.ofReal p) u.grad ≤
        (d : ℝ≥0∞) * ENNReal.ofReal C * euclideanFieldELpNormOn U (ENNReal.ofReal p) Y := by
  let _ : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hU.ne
  let q := Real.conjExponent p
  let E := ENNReal.ofReal p
  let F := ENNReal.ofReal q
  have hpq := Real.HolderConjugate.conjExponent hp
  have hpE : E ≤ (2 : ℝ≥0∞) := by
    simpa only [E, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp₂
  have hY (i : Fin d) : MemLpOn U E (fun x => Y x i) := (hu.2.1 i).mono_exponent hpE
  have hG (i : Fin d) : MemLpOn U E (fun x => u.grad x i) := (u.gradMemL2 i).mono_exponent hpE
  let N := euclideanFieldELpNormOn U E Y
  have hN : N ≠ ∞ := (GradMemLpOn.memLp_vecEuclideanNorm hY).eLpNorm_ne_top
  have hN₀ : 0 ≤ N.toReal := ENNReal.toReal_nonneg
  have hPair (v : H1Function U) :
      (∫ x in U, vecDot (u.grad x) (v.grad x)) = ∫ x in U, vecDot (Y x) (v.grad x) := by
    simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_add] using hu.2.2 v
  have hcoord (i : Fin d) : eLpNormOn U E (fun x => u.grad x i) ≤ ENNReal.ofReal C * N := by
    let gi (x : Vec d) := u.grad x i
    have hMeas := (u.gradMemL2 i).aemeasurable
    let gi' := hMeas.mk gi
    have he : gi =ᵐ[volumeOn U] gi' := hMeas.ae_eq_mk
    have hgi : MemLp gi' 2 (volumeOn U) := (u.gradMemL2 i).ae_eq he
    have ht (a : Vec d → ℝ) (ha : Measurable a) (haB : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |a x| ≤ M) :
        |∫ x, a x * gi' x ∂volumeOn U| ≤ (C * N.toReal) * (eLpNorm a F (volumeOn U)).toReal := by
      obtain ⟨M, _, hM⟩ := haB
      have hA : MemLp a F (volumeOn U) := MemLp.of_bound ha.aestronglyMeasurable M
        (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hM x)
      let Z (x : Vec d) := a x • basisVec i
      have hZ : GradMemLpOn U F Z := fun l => by
        change MemLp (fun x => a x * basisVec i l) F (volumeOn U)
        exact hA.mul_const _
      have hZnorm : euclideanFieldELpNormOn U F Z = eLpNorm a F (volumeOn U) := by
        change eLpNorm (fun x => vecEuclideanNorm (Z x)) F (volumeOn U) = _
        have hz (x : Vec d) : vecEuclideanNorm (Z x) = |a x| := by
          rw [show Z x = a x • basisVec i from rfl, vecEuclideanNorm_smul, vecEuclideanNorm_basisVec, mul_one]
        simp_rw [hz]
        exact eLpNorm_norm _ hA.aestronglyMeasurable
      obtain ⟨v, hv, hvq, hNorm⟩ := hProj Z hZ
      have hPair' : (∫ x in U, vecDot (v.grad x) (u.grad x)) =
          ∫ x in U, vecDot (Z x) (u.grad x) := by
        simpa only [Pi.zero_apply, zero_mul, integral_zero, zero_add] using hv.2.2 u
      have heq : (∫ x, a x * gi' x ∂volumeOn U) = ∫ x in U, vecDot (Y x) (v.grad x) := by
        calc
          _ = ∫ x in U, vecDot (Z x) (u.grad x) := by
            apply integral_congr_ae
            filter_upwards [he] with x hx
            rw [← hx]
            rw [vecDot_comm]
            exact (NewtonWeakType.vecDot_smul_basisVec (a x) i (u.grad x)).symm
          _ = ∫ x in U, vecDot (v.grad x) (u.grad x) := hPair'.symm
          _ = ∫ x in U, vecDot (u.grad x) (v.grad x) :=
            integral_congr_ae (ae_of_all _ fun _ => vecDot_comm _ _)
          _ = _ := hPair v
      rw [heq]
      have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.eLpNorm_ne_top)
        (hNorm.trans_eq (congrArg (ENNReal.ofReal C * ·) hZnorm))
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hReal
      refine (abs_integral_vecDot_le_conj hpq hY hvq).trans
        ((mul_le_mul_of_nonneg_left hReal hN₀).trans_eq (by ring))
    obtain ⟨hgi', hB⟩ := memLp_and_eLpNorm_le_of_bounded_conjugate_tests hp (mul_nonneg hC hN₀)
      hMeas.measurable_mk (hgi.integrable (by norm_num)) ht
    have hBd := ENNReal.ofReal_le_ofReal hB
    rw [ENNReal.ofReal_toReal hgi'.eLpNorm_ne_top, ENNReal.ofReal_mul hC,
      ENNReal.ofReal_toReal hN, eLpNorm_congr_ae he.symm] at hBd
    exact hBd
  refine ⟨hG, ?_⟩
  have h := PoincareForms.eLpNorm_vecEuclideanNorm_le_sum (ENNReal.one_le_ofReal.mpr hp.le)
    (fun j => (hG j).aestronglyMeasurable)
  refine h.trans ((Finset.sum_le_sum fun i _ => hcoord i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end IsotropicDrift.Foundations.Clearing
