/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Cover.Residual
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.Params.Exponents
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The fourth bound of `t.structure`(ii)

The weighted residual `𝐝_N = 𝐞_N + ρ_N (b - b_{m_N})` on `□_m ∖ B_*`
(Section 15).
-/

@[expose] public section

open Finset MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Cover

open IsotropicDrift.Construction IsotropicDrift.DriftLimit

variable {d : ℕ}

/-- The constant of the fourth bound. -/
noncomputable def residualConst (τ : ℝ) : ℝ := 1 + 336 * (3 / (τ * Real.log 3)) ^ 3

/-- The numerical step of Section 15. -/
private theorem residual_numeric {K : DimensionalConstants d} {α : ℝ} (hd : 3 ≤ d)
    {S : ScaleParameters K α} {E : ExtraConstants d} (hS : LargeBase E S) {D : ℝ} {m : ℕ}
    (hR : AtRadius S D m) {η : ℝ} (hη : η ≤ 1) :
    (3 : ℝ) ^ m * ((((3 : ℝ) ^ m) ^ (K.delta α / 2)) *
      (S.eps (S.stage m) * S.bigL (S.stage m) ^ (-(5 / 4 : ℝ)) / S.r (S.stage m) +
        42 * ((S.m (S.stage m) : ℝ) + 1) * (Real.log D) ^ 2 * η *
          (3 : ℝ) ^ (-(α * S.m (S.stage m))))) ≤
      residualConst (K.tau α) * (3 : ℝ) ^ (-(K.tau α * m / 5)) := by
  have hα : 1 < α := S.one_lt_alpha
  have hτ : 0 < K.tau α := K.tau_pos hα
  have hτmax : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  have hτα : 16 * K.tau α ≤ α - 1 := K.tau_bounds.2
  set τ := K.tau α with hτdef
  set δ := K.delta α with hδdef
  set N := S.stage m with hN
  set R : ℝ := (3 : ℝ) ^ m with hRdef
  set r := S.r N with hrdef
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hr1 : 1 ≤ r := one_le_r S N
  have hr0 : 0 < r := r_pos S N
  have hδ0 : 0 ≤ δ := by
    rw [hδdef, K.delta_eq]
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hδτ : δ ≤ τ / 100 := by
    rw [hδdef, K.delta_eq, ← hτdef]
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : τ ^ 2 / (32000 * d) ≤ τ ^ 2 / 1 :=
      div_le_div_of_nonneg_left (sq_nonneg _) one_pos (by linarith only [hd'])
    have h2 := mul_le_mul_of_nonneg_left hτmax hτ.le
    rw [div_one] at h1
    nlinarith only [h1, h2, hτ]
  have htarget : (3 : ℝ) ^ (-(τ * m / 5)) = R ^ (-(τ / 5)) := by
    rw [hRdef, ← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  -- the term of the residual
  have hfirst : R * (R ^ (δ / 2) * (S.eps N * S.bigL N ^ (-(5 / 4 : ℝ)) / r)) ≤
      R ^ (-(τ / 5)) := by
    have hL : r ^ (τ / 2) ≤ S.bigL N := hS.ratio N
    have hLpow : S.bigL N ^ (-(5 / 4 : ℝ)) ≤ r ^ (-(5 * τ / 8)) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 _) hL
        (show -(5 / 4 : ℝ) ≤ 0 by norm_num)
      rw [← Real.rpow_mul hr0.le] at h
      exact h.trans_eq (by congr 1; ring)
    have heps : S.eps N ≤ r ^ (-τ) :=
      div_le_self (Real.rpow_nonneg hr0.le _) (by norm_num)
    have heps0 : 0 ≤ S.eps N :=
      div_nonneg (Real.rpow_nonneg hr0.le _) (by norm_num)
    have hRr : R / r ≤ r ^ τ := by
      rw [div_le_iff₀ hr0]
      have h := hR.le_r_pow
      rwa [add_comm, Real.rpow_add hr0, Real.rpow_one] at h
    have h1 : R / r * (S.eps N * S.bigL N ^ (-(5 / 4 : ℝ))) ≤
        r ^ τ * (r ^ (-τ) * r ^ (-(5 * τ / 8))) :=
      mul_le_mul hRr (mul_le_mul heps hLpow (Real.rpow_nonneg
        ((Real.rpow_nonneg hr0.le _).trans hL) _) (Real.rpow_nonneg hr0.le _))
        (mul_nonneg heps0 (Real.rpow_nonneg ((Real.rpow_nonneg hr0.le _).trans hL) _))
        (Real.rpow_nonneg hr0.le _)
    have h2 : r ^ τ * (r ^ (-τ) * r ^ (-(5 * τ / 8))) = r ^ (-(5 * τ / 8)) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1
      ring
    have h3 : r ^ (-(5 * τ / 8)) ≤ R ^ (-(5 * τ / 8) * (1 - τ)) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR0 _) hR.pow_le_r
        (show -(5 * τ / 8) ≤ 0 by linarith only [hτ])
      rw [← Real.rpow_mul hR0.le] at h
      exact h.trans_eq (by congr 1; ring)
    calc
      _ = R ^ (δ / 2) * (R / r * (S.eps N * S.bigL N ^ (-(5 / 4 : ℝ)))) := by ring
      _ ≤ R ^ (δ / 2) * R ^ (-(5 * τ / 8) * (1 - τ)) :=
        mul_le_mul_of_nonneg_left ((h1.trans_eq h2).trans h3) (Real.rpow_nonneg hR0.le _)
      _ = R ^ (δ / 2 + -(5 * τ / 8) * (1 - τ)) := (Real.rpow_add hR0 _ _).symm
      _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
        have h := mul_le_mul_of_nonneg_left hτmax hτ.le
        nlinarith only [h, hτ, hδτ]
  -- the term of the drift
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hR.one_le
  have hmN : ((S.m N : ℝ) + 1) ≤ 2 * m := by
    have h : (S.m N : ℝ) ≤ m := by exact_mod_cast hR.m_le
    linarith only [h, hm1]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hD1 : 1 ≤ D := hR1.trans hR.upper
  have hlogD0 : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hlogD : Real.log D ≤ 2 * m := by
    have h1 : D ≤ 2 * R := by linarith only [hR.lower]
    have h2 := Real.log_le_log (zero_lt_one.trans_le hD1) h1
    rw [Real.log_mul (by norm_num) hR0.ne', hRdef, Real.log_pow] at h2
    have h3 : Real.log 2 ≤ 0.7 := Real.log_two_lt_d9.le.trans (by norm_num)
    have h4 : Real.log 3 ≤ 1.2 := by
      have h9 : Real.log (3 ^ (2 : ℕ)) ≤ Real.log (2 ^ (3 : ℕ) * (9 / 8)) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h9
      have h10 : Real.log (9 / 8) ≤ 9 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      push_cast at h9
      linarith only [h9, h10, Real.log_two_lt_d9]
    have h5 := mul_le_mul_of_nonneg_left h4 (zero_le_one.trans hm1)
    linarith only [h2, h3, h5, hm1]
  have hrα : (3 : ℝ) ^ (-(α * S.m N)) = r ^ (-α) := by
    rw [hrdef, ScaleParameters.r, ← Real.rpow_natCast (3 : ℝ) (S.m N),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hdecay : R * (R ^ (δ / 2) * r ^ (-α)) ≤ R ^ (-(13 * τ)) := by
    have h1 : r ^ (-α) ≤ R ^ (-α * (1 - τ)) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR0 _) hR.pow_le_r
        (show -α ≤ 0 by linarith only [hα])
      rw [← Real.rpow_mul hR0.le] at h
      exact h.trans_eq (by congr 1; ring)
    calc
      _ ≤ R * (R ^ (δ / 2) * R ^ (-α * (1 - τ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR0.le _)) hR0.le
      _ = R ^ (1 + (δ / 2 + -α * (1 - τ))) := by
        rw [Real.rpow_add hR0 1, Real.rpow_add hR0 (δ / 2), Real.rpow_one]
      _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
        have h1 : 14 * τ ≤ α * (1 - τ) - 1 := by
          have h2 := mul_le_mul_of_nonneg_right hτα
            (show 0 ≤ 1 - τ by linarith only [hτmax])
          have h3 := mul_le_mul_of_nonneg_left hτmax hτ.le
          nlinarith only [h2, h3, hτ]
        linarith only [h1, hδτ, hτ]
  set Kc : ℝ := (3 / (τ * Real.log 3)) ^ 3 with hKc
  have hcube : (m : ℝ) ^ 3 * R ^ (-(13 * τ)) ≤ Kc * R ^ (-(τ / 5)) := by
    set x : ℝ := τ * m * Real.log 3 / 3 with hx
    have hx0 : 0 ≤ x := by positivity
    have hxe : x ≤ Real.exp x := le_trans (le_add_of_nonneg_right zero_le_one)
      (Real.add_one_le_exp x)
    have h3 := pow_le_pow_left₀ hx0 hxe 3
    have hexp : Real.exp x ^ 3 = R ^ τ := by
      rw [← Real.exp_nat_mul, hRdef, Real.rpow_def_of_pos (by positivity), Real.log_pow, hx]
      congr 1
      push_cast
      ring
    have hm3 : (m : ℝ) ^ 3 ≤ Kc * R ^ τ := by
      have heq : (m : ℝ) ^ 3 = Kc * x ^ 3 := by
        rw [hKc, hx, ← mul_pow]
        congr 1
        field_simp
      rw [heq, ← hexp]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    calc
      _ ≤ (Kc * R ^ τ) * R ^ (-(13 * τ)) :=
        mul_le_mul_of_nonneg_right hm3 (Real.rpow_nonneg hR0.le _)
      _ = Kc * R ^ (τ + -(13 * τ)) := by rw [Real.rpow_add hR0, mul_assoc]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 ?_)
          (by positivity)
        linarith only [hτ]
  have hsecond : R * (R ^ (δ / 2) * (42 * ((S.m N : ℝ) + 1) * (Real.log D) ^ 2 * η *
      (3 : ℝ) ^ (-(α * S.m N)))) ≤ 336 * Kc * R ^ (-(τ / 5)) := by
    rw [hrα]
    have h1 : 42 * ((S.m N : ℝ) + 1) * (Real.log D) ^ 2 * η ≤ 336 * (m : ℝ) ^ 3 := by
      have h2 := pow_le_pow_left₀ hlogD0 hlogD 2
      have h3 : 42 * ((S.m N : ℝ) + 1) * (Real.log D) ^ 2 ≤
          42 * (2 * m) * (2 * (m : ℝ)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmN (by norm_num)) h2 (sq_nonneg _)
          (by positivity)
      have h4 : 0 ≤ 42 * ((S.m N : ℝ) + 1) * (Real.log D) ^ 2 := by positivity
      refine (mul_le_of_le_one_right h4 hη).trans (h3.trans_eq ?_)
      ring
    have h0 : 0 ≤ R * (R ^ (δ / 2) * r ^ (-α)) :=
      mul_nonneg hR0.le (mul_nonneg (Real.rpow_nonneg hR0.le _) (Real.rpow_nonneg hr0.le _))
    calc
      _ = (42 * ((S.m N : ℝ) + 1) * (Real.log D) ^ 2 * η) *
          (R * (R ^ (δ / 2) * r ^ (-α))) := by ring
      _ ≤ (336 * (m : ℝ) ^ 3) * R ^ (-(13 * τ)) :=
        mul_le_mul h1 hdecay h0 (by positivity)
      _ = 336 * ((m : ℝ) ^ 3 * R ^ (-(13 * τ))) := by ring
      _ ≤ 336 * (Kc * R ^ (-(τ / 5))) :=
        mul_le_mul_of_nonneg_left hcube (by norm_num)
      _ = _ := by ring
  rw [htarget]
  unfold residualConst
  rw [← hKc, mul_add, mul_add, add_mul, one_mul]
  exact add_le_add hfirst hsecond

/-- `v · S⁻¹ v ≤ |v|² / r` if `ξ · S ξ ≥ r |ξ|²`. -/
private theorem vecDot_inv_le {S : PDE.Mat d} {r : ℝ} (hr : 0 < r)
    (hS : ∀ ξ : PDE.Vec d, r * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul S ξ))
    (v : PDE.Vec d) :
    PDE.vecDot v (PDE.matVecMul S⁻¹ v) ≤ PDE.vecEuclideanNorm v ^ 2 / r := by
  have hsq (ξ : PDE.Vec d) : PDE.vecEuclideanNorm ξ ^ 2 = PDE.vecNormSq ξ :=
    Real.sq_sqrt (PDE.vecNormSq_nonneg ξ)
  have hinj : Function.Injective S.mulVec := by
    intro x y hxy
    have h := hS (x - y)
    have h0 : PDE.matVecMul S (x - y) = 0 := by
      change S.mulVec (x - y) = 0
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hz : PDE.vecDot (x - y) (0 : PDE.Vec d) = 0 := by
      simp only [PDE.vecDot, Pi.zero_apply, mul_zero, sum_const_zero]
    rw [h0, hz, ← hsq] at h
    have h1 : PDE.vecEuclideanNorm (x - y) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h hr
    have h2 : PDE.vecEuclideanNorm (x - y) = 0 :=
      pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))
    have h3 : ‖x - y‖ ≤ 0 := h2 ▸ PDE.norm_le_vecEuclideanNorm (x - y)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h3)
  have hunit : IsUnit S.det :=
    (S.isUnit_iff_isUnit_det).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  set w := PDE.matVecMul S⁻¹ v with hw
  have hSw : PDE.matVecMul S w = v := by
    change S.mulVec (S⁻¹.mulVec v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hunit, Matrix.one_mulVec]
  have hlow := hS w
  rw [hSw, ← hsq] at hlow
  have hcomm : PDE.vecDot w v = PDE.vecDot v w := by
    simp only [PDE.vecDot, mul_comm]
  rw [hcomm] at hlow
  have hcs : PDE.vecDot v w ≤ PDE.vecEuclideanNorm v * PDE.vecEuclideanNorm w :=
    (le_abs_self _).trans (PDE.abs_vecDot_le_vecEuclideanNorm_mul v w)
  have hv0 : 0 ≤ PDE.vecEuclideanNorm v := Real.sqrt_nonneg _
  have hw0 : 0 ≤ PDE.vecEuclideanNorm w := Real.sqrt_nonneg _
  have hwv : r * PDE.vecEuclideanNorm w ≤ PDE.vecEuclideanNorm v := by
    rcases hw0.eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact hv0
    · refine le_of_mul_le_mul_right ?_ h
      calc
        _ = r * PDE.vecEuclideanNorm w ^ 2 := by ring
        _ ≤ _ := hlow.trans hcs
  rw [le_div_iff₀ hr]
  calc
    PDE.vecDot v w * r ≤ (PDE.vecEuclideanNorm v * PDE.vecEuclideanNorm w) * r :=
      mul_le_mul_of_nonneg_right hcs hr.le
    _ = PDE.vecEuclideanNorm v * (r * PDE.vecEuclideanNorm w) := by ring
    _ ≤ PDE.vecEuclideanNorm v * PDE.vecEuclideanNorm v :=
      mul_le_mul_of_nonneg_left hwv hv0
    _ = _ := by ring

private theorem measurable_matrixInv :
    Measurable fun A : Fin d → Fin d → ℝ => fun i j => ((Matrix.of A)⁻¹) i j := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have ho : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → PDE.Mat d) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have heq : (fun A : Fin d → Fin d → ℝ => ((Matrix.of A)⁻¹) i j) =
      fun A => (Matrix.of A).det⁻¹ * (Matrix.of A).adjugate i j := by
    funext A
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [heq]
  exact (ho.matrix_det.measurable.inv).mul
    ((ho.matrix_adjugate.matrix_elem i j).measurable)

variable {Ω : Type*} [MeasurableSpace Ω]
variable {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
variable {p : ConstructionParams d} {kit : Kit d} {P : Measure Ω} {run : Run d} {bad : Set Ω}

/-- The weighted residual of the stage data, as in `StructureBounds`. -/
noncomputable def weightedResidual (A : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d)
    (st : State d) (x : PDE.Vec d) : ℝ :=
  Real.sqrt (PDE.vecDot
    (gaugedDrift A b st.fields.rho st.fields.drho st.fields.dh x)
    (PDE.matVecMul
      (PDE.symmPart (gaugedCoeff A st.fields.rho st.fields.h x))⁻¹
      (gaugedDrift A b st.fields.rho st.fields.drho st.fields.dh x)))

private theorem aemeasurable_weightedResidual (Dat : IsCoverData p kit P run a bs bad)
    {ω : Ω} (n : ℕ) {b : PDE.Vec d → PDE.Vec d}
    (hb : AEStronglyMeasurable b volume) {U : Set (PDE.Vec d)}
    (hU : Bornology.IsBounded U) :
    AEMeasurable (weightedResidual (a ω) b (run.state n (realize a bs ω)))
      (volume.restrict U) := by
  set st := run.state n (realize a bs ω) with hst
  set μ := volume.restrict U with hμ
  have hrep := (Dat.run_spec.representative n (realize a bs ω)).1
  have hρ : AEMeasurable st.fields.rho μ := hrep.1.measurable.aemeasurable
  have ha (i j : Fin d) : AEMeasurable (fun x => a ω x i j) μ :=
    ((Dat.env.1.eval_matrix (i := i) (j := j)).comp measurable_prodMk_left).aemeasurable
  have hh (i j : Fin d) : AEMeasurable (fun x => st.fields.h x i j) μ :=
    ((continuous_apply j).comp ((continuous_apply i).comp hrep.2.1)).measurable.aemeasurable
  have hbm (j : Fin d) : AEMeasurable (fun x => b x j) μ :=
    ((continuous_apply j).comp_aestronglyMeasurable hb).aemeasurable.mono_measure
      Measure.restrict_le_self
  have hDρ (i : Fin d) : AEMeasurable (fun x => st.fields.drho x i) μ :=
    ((hrep.2.2.2.2 U hU).1 i).aestronglyMeasurable.aemeasurable
  have hDh (i j k : Fin d) : AEMeasurable (fun x => st.fields.dh i j x k) μ :=
    ((hrep.2.2.2.2 U hU).2 i j k).aestronglyMeasurable.aemeasurable
  have hv (j : Fin d) : AEMeasurable (fun x =>
      gaugedDrift (a ω) b st.fields.rho st.fields.drho st.fields.dh x j) μ := by
    unfold gaugedDrift
    refine (AEMeasurable.add ?_ (hρ.mul (hbm j))).sub
      (Finset.aemeasurable_fun_sum _ fun i _ => hDh i j i)
    change AEMeasurable (fun x => ∑ i, (a ω x).transpose j i * st.fields.drho x i) μ
    exact Finset.aemeasurable_fun_sum _ fun i _ => (ha i j).mul (hDρ i)
  have hS : AEMeasurable (fun x => fun i j : Fin d =>
      PDE.symmPart (gaugedCoeff (a ω) st.fields.rho st.fields.h x) i j) μ := by
    refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
    have hg (i j : Fin d) : AEMeasurable (fun x =>
        gaugedCoeff (a ω) st.fields.rho st.fields.h x i j) μ :=
      (hρ.mul (ha i j)).sub (hh i j)
    have heq : (fun x => PDE.symmPart (gaugedCoeff (a ω) st.fields.rho st.fields.h x) i j) =
        fun x => (1 / 2 : ℝ) * (gaugedCoeff (a ω) st.fields.rho st.fields.h x i j +
          gaugedCoeff (a ω) st.fields.rho st.fields.h x j i) := by
      funext x
      change (gaugedCoeff (a ω) st.fields.rho st.fields.h x i j +
        gaugedCoeff (a ω) st.fields.rho st.fields.h x j i) / 2 = _
      ring
    rw [heq]
    exact aemeasurable_const.mul ((hg i j).add (hg j i))
  have hI := measurable_matrixInv.comp_aemeasurable hS
  have hI' (i j : Fin d) : AEMeasurable (fun x =>
      (PDE.symmPart (gaugedCoeff (a ω) st.fields.rho st.fields.h x))⁻¹ i j) μ := by
    have h := (measurable_pi_apply j).comp_aemeasurable
      ((measurable_pi_apply i).comp_aemeasurable hI)
    exact h
  unfold weightedResidual
  refine AEMeasurable.sqrt ?_
  unfold PDE.vecDot
  refine Finset.aemeasurable_fun_sum _ fun i _ => (hv i).mul ?_
  change AEMeasurable (fun x => ∑ j,
    (PDE.symmPart (gaugedCoeff (a ω) st.fields.rho st.fields.h x))⁻¹ i j *
      gaugedDrift (a ω) b st.fields.rho st.fields.drho st.fields.dh x j) μ
  exact Finset.aemeasurable_fun_sum _ fun j _ => (hI' i j).mul (hv j)

/-- The pointwise bound `|s^{-1/2} 𝐝_N| ≤ R^{δ/2} (|𝐞_N| + |b - b_{m_N}|)`
(Section 15). -/
private theorem weightedResidual_le {A : PDE.Mat d} {st : State d}
    {B : PDE.Vec d → PDE.Vec d} {bm : PDE.Vec d → PDE.Vec d} {x : PDE.Vec d} {t : ℝ}
    (hρ : 0 < st.fields.rho x) (hup : st.fields.rho x ≤ t)
    (hinv : (st.fields.rho x)⁻¹ ≤ t)
    (hell : ∀ ξ : PDE.Vec d, PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul A ξ))
    (hskew : (st.fields.h x).transpose = -st.fields.h x)
    (Af : PDE.Vec d → PDE.Mat d) (hA : Af x = A) :
    weightedResidual Af B st x ≤ Real.sqrt t *
      (PDE.vecEuclideanNorm
          (gaugedDrift Af bm st.fields.rho st.fields.drho st.fields.dh x) +
        PDE.vecEuclideanNorm (B x - bm x)) := by
  set ρ := st.fields.rho x with hρdef
  set v := gaugedDrift Af B st.fields.rho st.fields.drho st.fields.dh x with hvdef
  set e := gaugedDrift Af bm st.fields.rho st.fields.drho st.fields.dh x with hedef
  have hve : v = e + ρ • (B x - bm x) := by
    funext j
    simp only [hvdef, hedef, gaugedDrift, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, ← hρdef]
    ring
  have hquad (ξ : PDE.Vec d) : ρ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ
      (PDE.matVecMul (PDE.symmPart (gaugedCoeff Af st.fields.rho st.fields.h x)) ξ) := by
    have h1 : PDE.vecDot ξ (PDE.matVecMul
        (PDE.symmPart (gaugedCoeff Af st.fields.rho st.fields.h x)) ξ) =
        PDE.vecDot ξ (PDE.matVecMul (gaugedCoeff Af st.fields.rho st.fields.h x) ξ) :=
      Homogenization.vecDot_matVecMul_symmPart _ ξ
    have h0 : PDE.vecDot ξ (PDE.matVecMul (st.fields.h x) ξ) = 0 := by
      have h2 : dotProduct ξ ((st.fields.h x).mulVec ξ) =
          dotProduct ξ ((st.fields.h x).transpose.mulVec ξ) := by
        rw [Matrix.mulVec_transpose, dotProduct_comm ξ (Matrix.vecMul ξ _),
          Matrix.dotProduct_mulVec]
      rw [hskew, Matrix.neg_mulVec, dotProduct_neg] at h2
      change dotProduct ξ ((st.fields.h x).mulVec ξ) = 0
      linarith only [h2]
    have h3 : PDE.vecDot ξ (PDE.matVecMul (gaugedCoeff Af st.fields.rho st.fields.h x) ξ) =
        ρ * PDE.vecDot ξ (PDE.matVecMul A ξ) -
          PDE.vecDot ξ (PDE.matVecMul (st.fields.h x) ξ) := by
      change dotProduct ξ ((ρ • Af x - st.fields.h x).mulVec ξ) =
        ρ * dotProduct ξ (A.mulVec ξ) - dotProduct ξ ((st.fields.h x).mulVec ξ)
      rw [hA, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    rw [h1, h3, h0, sub_zero]
    exact mul_le_mul_of_nonneg_left (hell ξ) hρ.le
  have hmain := vecDot_inv_le hρ hquad v
  have hv0 : 0 ≤ PDE.vecEuclideanNorm v := Real.sqrt_nonneg _
  have he0 : 0 ≤ PDE.vecEuclideanNorm e := Real.sqrt_nonneg _
  have hw0 : 0 ≤ PDE.vecEuclideanNorm (B x - bm x) := Real.sqrt_nonneg _
  have h1 : weightedResidual Af B st x ≤ PDE.vecEuclideanNorm v / Real.sqrt ρ := by
    unfold weightedResidual
    refine (Real.sqrt_le_sqrt hmain).trans_eq ?_
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hv0]
  have h2 : PDE.vecEuclideanNorm v ≤
      PDE.vecEuclideanNorm e + ρ * PDE.vecEuclideanNorm (B x - bm x) := by
    rw [hve]
    refine (PDE.vecEuclideanNorm_add_le _ _).trans_eq ?_
    rw [PDE.vecEuclideanNorm_smul, abs_of_pos hρ]
  have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have h3 : (Real.sqrt ρ)⁻¹ ≤ Real.sqrt t := by
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt hinv
  have h4 : Real.sqrt ρ ≤ Real.sqrt t := Real.sqrt_le_sqrt hup
  refine h1.trans ((div_le_div_of_nonneg_right h2 hs.le).trans ?_)
  have h5 : (PDE.vecEuclideanNorm e + ρ * PDE.vecEuclideanNorm (B x - bm x)) / Real.sqrt ρ =
      (Real.sqrt ρ)⁻¹ * PDE.vecEuclideanNorm e +
        Real.sqrt ρ * PDE.vecEuclideanNorm (B x - bm x) := by
    have h6 : ρ / Real.sqrt ρ = Real.sqrt ρ := Real.div_sqrt
    rw [add_div, mul_div_right_comm, h6, div_eq_inv_mul]
  rw [h5, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h3 he0) (mul_le_mul_of_nonneg_right h4 hw0)

/-- The fourth bound of `t.structure`(ii) on `□_m ∖ B_*` (Section 15). -/
theorem residual_bound (Dat : IsCoverData p kit P run a bs bad) (hd : 3 ≤ d)
    (hS : LargeBase p.E p.S) (hη0 : 0 < p.η) (hη : p.η ≤ 1) {D : ℝ} {m : ℕ}
    (hR : AtRadius p.S D m) {centers : Finset (PDE.Vec d)} {ω : Ω} (hω : ω ∉ bad)
    (hgood : ∀ n ∈ Finset.Icc (stageOf p.S (D / 2) - 8) (stageOf p.S D), ∀ z ∈ points d D,
      good p kit run n z (realize a bs ω))
    (hinc : ∀ l, p.S.m (stageOf p.S (D / 2)) ≤ l → ∀ k ∈ levelIdx d D l,
      driftCubeNorm (levelPoint l k) l (increment bs (l + 1) ω) ≤
        ENNReal.ofReal (incLevel p.η p.α D l))
    {b : PDE.Vec d → PDE.Vec d} (hb : AEStronglyMeasurable b volume)
    (hlim : Tendsto (fun M => eLpNorm (fun x => PDE.vecEuclideanNorm (bs M ω x - b x))
      (2 * d : ℕ) (volume.restrict (cube 0 ((3 : ℝ) ^ m)))) atTop (𝓝 0))
    (hpend : ∀ x ∈ cube 0 (2 * (3 : ℝ) ^ m),
      x ∈ pendingMaterial
          (holes p (run.state (p.S.stage m) (realize a bs ω)).labels)
          (run.state (p.S.stage m) (realize a bs ω)).pending →
        x ∈ exceptional (p.K.tau p.α) m centers)
    (hdens : ∀ x ∈ cube 0 (2 * (3 : ℝ) ^ m), x ∉ exceptional (p.K.tau p.α) m centers →
      (run.state (p.S.stage m) (realize a bs ω)).fields.rho x +
        ((run.state (p.S.stage m) (realize a bs ω)).fields.rho x)⁻¹ ≤
          (3 : ℝ) ^ (p.K.delta p.α * m)) :
    ENNReal.ofReal ((3 : ℝ) ^ m) *
        avgLpNorm (2 * d : ℕ) (triadicCube d m)
          ((triadicCube d m \ exceptional (p.K.tau p.α) m centers).indicator
            (weightedResidual (a ω) b (run.state (p.S.stage m) (realize a bs ω)))) ≤
      ENNReal.ofReal (residualConst (p.K.tau p.α) *
        (3 : ℝ) ^ (-(p.K.tau p.α * m / 5))) := by
  have hd0 : 0 < d := by omega
  set N := p.S.stage m with hN
  set R : ℝ := (3 : ℝ) ^ m with hRdef
  set st := run.state N (realize a bs ω) with hst
  set Bs := exceptional (p.K.tau p.α) m centers with hBs
  set mN := p.S.m N with hmN
  have hR0 : 0 < R := by positivity
  have hsp := Dat.good_space ω hω
  have hrep := (Dat.run_spec.representative N (realize a bs ω)).1
  have hU : triadicCube d m = cube (0 : PDE.Vec d) R := rfl
  rw [hU]
  set U := cube (0 : PDE.Vec d) R with hUdef
  have hUo : IsOpen U := Foundations.PoincareForms.isOpen_cube _ _
  have hUb : Bornology.IsBounded U := by
    rw [hUdef, Foundations.PoincareForms.cube_eq_metric_ball _ hR0]
    exact Metric.isBounded_ball
  have hUV : U ⊆ cube 0 (2 * R) := cube_subset_cube 0 (by linarith only [hR0])
  set e := fun x => st.residual (realize a bs ω) mN x with he
  set G := (pendingMaterial (holes p st.labels) st.pending)ᶜ.indicator
    (fun y => PDE.vecEuclideanNorm (e y)) with hG
  set W := fun x => PDE.vecEuclideanNorm (b x - bs mN ω x) with hW
  set t : ℝ := R ^ p.K.delta p.α with ht
  have ht3 : (3 : ℝ) ^ (p.K.delta p.α * m) = t := by
    rw [ht, hRdef, ← Real.rpow_natCast (3 : ℝ) m,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
  have hsqrt : Real.sqrt t = R ^ (p.K.delta p.α / 2) := by
    rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_mul hR0.le]
    congr 1
    ring
  set μ := volume.restrict U with hμ
  set ν := (volume U)⁻¹ • μ with hν
  have hνac : ν ≪ μ := Measure.smul_absolutelyContinuous
  -- measurability
  have hWR : AEMeasurable (weightedResidual (a ω) b st) μ :=
    aemeasurable_weightedResidual Dat N hb hUb
  have hbmm : AEStronglyMeasurable (bs mN ω) volume :=
    ((Dat.env.2 mN).comp measurable_prodMk_left).aestronglyMeasurable
  have hWm : AEStronglyMeasurable W μ :=
    (PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable (hb.sub hbmm)).mono_measure
      Measure.restrict_le_self
  have hem : AEMeasurable (fun x => PDE.vecEuclideanNorm (e x)) μ := by
    have hρ : AEMeasurable st.fields.rho μ := hrep.1.measurable.aemeasurable
    have hv : AEMeasurable e μ := by
      refine AEMeasurable.of_eval fun j => ?_
      change AEMeasurable (fun x => (∑ i, (a ω x).transpose j i * st.fields.drho x i) +
        st.fields.rho x * bs mN ω x j - ∑ i, st.fields.dh i j x i) μ
      refine (AEMeasurable.add ?_ (hρ.mul ?_)).sub
        (Finset.aemeasurable_fun_sum _ fun i _ =>
          ((hrep.2.2.2.2 U hUb).2 i j i).aestronglyMeasurable.aemeasurable)
      · refine Finset.aemeasurable_fun_sum _ fun i _ => AEMeasurable.mul ?_ ?_
        · exact ((Dat.env.1.eval_matrix (i := i) (j := j)).comp
            measurable_prodMk_left).aemeasurable
        · exact ((hrep.2.2.2.2 U hUb).1 i).aestronglyMeasurable.aemeasurable
      · exact ((measurable_pi_apply j).comp
          ((Dat.env.2 mN).comp measurable_prodMk_left)).aemeasurable
    exact (PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      hv.aestronglyMeasurable).aemeasurable
  have hPmeas : NullMeasurableSet (pendingMaterial (holes p st.labels) st.pending) μ := by
    -- the pending material is open
    have hopen : IsOpen (pendingMaterial (holes p st.labels) st.pending) := by
      have hball (z : PDE.Vec d) (s : ℝ) : IsOpen (eBall z s) :=
        isOpen_lt (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
          continuous_const
      refine isOpen_biUnion fun entry _ => IsOpen.union (hball _ _)
        (isOpen_biUnion fun h hh => isOpen_iUnion fun _ => ?_)
      have hc : h.carrier ∈ components (ballsUnion
          (obstacleBalls 2.50 (holeList st.labels))) := hh.1
      have hW : IsOpen (ballsUnion (obstacleBalls 2.50 (holeList st.labels))) :=
        isOpen_biUnion fun B _ => hball _ _
      obtain ⟨x, hx, heq⟩ := hc
      rw [← heq]
      exact hW.connectedComponentIn
    exact hopen.measurableSet.nullMeasurableSet
  have hGm : AEStronglyMeasurable G μ :=
    (hem.indicator₀ hPmeas.compl).aestronglyMeasurable
  -- the pointwise bound
  have hpt : ∀ᵐ x ∂ν, ‖(U \ Bs).indicator (weightedResidual (a ω) b st) x‖ ≤
      Real.sqrt t * (G x + W x) := by
    refine hνac.ae_le ?_
    filter_upwards [ae_restrict_of_ae hsp.2.1, ae_restrict_mem hUo.measurableSet]
      with x hell hxU
    have hG0 : 0 ≤ G x := indicator_nonneg (fun y _ => Real.sqrt_nonneg _) x
    have hW0 : 0 ≤ W x := Real.sqrt_nonneg _
    by_cases hx : x ∈ U \ Bs
    swap
    · rw [indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hG0 hW0)
    rw [indicator_of_mem hx, Real.norm_of_nonneg (by
      unfold weightedResidual; exact Real.sqrt_nonneg _)]
    have hρpos : 0 < st.fields.rho x := ((Dat.induction_spec N).h3 _ hsp).2.2.1 x
    have hsum := hdens x (hUV hx.1) hx.2
    rw [ht3] at hsum
    have hinv0 : 0 ≤ (st.fields.rho x)⁻¹ := inv_nonneg.mpr hρpos.le
    have hGx : G x = PDE.vecEuclideanNorm (e x) := by
      rw [hG]
      have hnm : x ∈ (pendingMaterial (holes p st.labels) st.pending)ᶜ :=
        fun hm => hx.2 (hpend x (hUV hx.1) hm)
      exact indicator_of_mem hnm _
    rw [hGx]
    exact weightedResidual_le (A := a ω x) (st := st) (B := b) (bm := bs mN ω) hρpos
      (by linarith only [hsum, hinv0]) (by linarith only [hsum, hρpos])
      (fun ξ => (hell ξ).1) (((Dat.induction_spec N).h3 _ hsp).2.2.2.1 x) (a ω) rfl
  -- the norm of the residual on the tiles
  set c1 : ℝ := p.S.eps N * p.S.bigL N ^ (-(5 / 4 : ℝ)) / p.S.r N with hc1
  have hr0 : 0 < p.S.r N := r_pos p.S N
  have htile : avgLpNorm (2 * d : ℕ) U G ≤ ENNReal.ofReal c1 := by
    have hlm : mN ≤ m := hR.m_le
    obtain ⟨q, hq⟩ : Odd (3 ^ (m - mN)) := (show Odd (3 : ℕ) from ⟨1, by decide⟩).pow
    have hside : (((2 * q + 1 : ℕ) : ℝ) * 3 ^ mN) = R := by
      rw [← hq, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hlm]
    have hlat0 : latticePoint (0 : Fin d → ℤ) = (0 : PDE.Vec d) := by
      funext i
      simp only [latticePoint, Pi.zero_apply, Int.cast_zero]
    have h := avgLpNorm_le_of_tiles (d := d) hd0 0 mN q (g := G)
      (by rw [hside, hlat0]; exact hGm) (M := ENNReal.ofReal c1) (fun j => by
        set z := tileCenter 0 mN q j with hz
        have hr : (3 : ℝ) ^ mN = p.S.r N := rfl
        have hzpts : z ∈ points d D := by
          refine mem_points fun i _ => ?_
          have h3 : (0 : ℝ) < (3 : ℝ) ^ mN := by positivity
          have hj : ((j i : ℕ) : ℝ) ≤ 2 * q := by
            have : (j i : ℕ) ≤ 2 * q := Nat.le_of_lt_succ (j i).isLt
            exact_mod_cast this
          have hj0 : (0 : ℝ) ≤ ((j i : ℕ) : ℝ) := Nat.cast_nonneg _
          have hval : latticePoint z i = (3 : ℝ) ^ mN * (((j i : ℕ) : ℝ) - q) := by
            simp only [latticePoint, hz, tileCenter, Pi.zero_apply, zero_add, Int.cast_mul,
              Int.cast_pow, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast]
            ring
          have hm' : (3 : ℝ) ^ mN * (2 * q + 1) = R := by
            rw [← hside]
            push_cast
            ring
          have h4 : |(3 : ℝ) ^ mN * (((j i : ℕ) : ℝ) - q)| ≤ (3 : ℝ) ^ mN * q := by
            rw [abs_mul, abs_of_pos h3]
            exact mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith only [hj0], by linarith only [hj]⟩) h3.le
          have h5 : (3 : ℝ) ^ mN * q < D := by
            linarith only [hm', hR.upper, h3, hR0, hRdef]
          have h6 := abs_lt.mp (h4.trans_lt h5)
          have hD0 : 0 < D := hR0.trans_le hR.upper
          simp only [Pi.zero_apply, zero_sub, zero_add, Set.mem_Ioo, hval]
          exact ⟨by linarith only [h6.1, hD0], by linarith only [h6.2, hD0]⟩
        have hNm : N ∈ Finset.Icc (stageOf p.S (D / 2) - 8) (stageOf p.S D) :=
          Finset.mem_Icc.mpr ⟨(Nat.sub_le _ _).trans hR.from_stage, hR.to_stage⟩
        have h4 := (Dat.induction_spec N).h4 _ hsp z (hgood N hNm z hzpts)
        have hcube := h4.2.2 (latticePoint z)
          (cube_subset_cube _ (by linarith only [hr0]))
        rw [← hst] at hcube
        change ENNReal.ofReal (p.S.r N) *
          avgLpNorm (2 * d : ℕ) (cube (latticePoint z) (p.S.r N)) G ≤
            ENNReal.ofReal (p.S.eps N * p.S.bigL N ^ (-(5 / 4 : ℝ))) at hcube
        rw [hr]
        have hpos : ENNReal.ofReal (p.S.r N) ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
        refine (ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top).mp
          (hcube.trans_eq ?_)
        rw [← ENNReal.ofReal_mul hr0.le, hc1, mul_div_cancel₀ _ hr0.ne'])
    rwa [hside, hlat0] at h
  set c2 : ℝ := 42 * ((mN : ℝ) + 1) * (Real.log D) ^ 2 * p.η *
    (3 : ℝ) ^ (-(p.α * mN)) with hc2
  have htail : avgLpNorm (2 * d : ℕ) U W ≤ ENNReal.ofReal c2 :=
    avg_drift_tail_le Dat hd0 hη0 hR hb hlim hinc
  have hc10 : 0 ≤ c1 := by
    have hL : 0 ≤ p.S.bigL N := div_nonneg (r_pos p.S _).le hr0.le
    refine div_nonneg (mul_nonneg ?_ (Real.rpow_nonneg hL _)) hr0.le
    exact div_nonneg (Real.rpow_nonneg hr0.le _) (by norm_num)
  have hc20 : 0 ≤ c2 := by
    have : 0 ≤ (3 : ℝ) ^ (-(p.α * mN)) := Real.rpow_nonneg (by norm_num) _
    positivity
  have hnorm : avgLpNorm (2 * d : ℕ) U
      ((U \ Bs).indicator (weightedResidual (a ω) b st)) ≤
        ENNReal.ofReal (Real.sqrt t * (c1 + c2)) := by
    have hp : (1 : ℝ≥0∞) ≤ (2 * d : ℕ) := exponent_one_le hd0
    have hBo : IsOpen (⋃ x ∈ centers, eBall x (ballRadius d (p.K.tau p.α) m)) :=
      isOpen_biUnion fun z _ => isOpen_lt
        (PDE.continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const
    have hBm : MeasurableSet Bs := hBo.measurableSet
    have hFm : AEStronglyMeasurable
        ((U \ Bs).indicator (weightedResidual (a ω) b st)) ν :=
      ((hWR.indicator (hUo.measurableSet.diff hBm)).aestronglyMeasurable).mono_ac hνac
    unfold avgLpNorm
    rw [← hμ, ← hν]
    refine (eLpNorm_mono_ae_real hFm hpt).trans ?_
    have heq : (fun x => Real.sqrt t * (G x + W x)) = Real.sqrt t • (G + W) := by
      funext x
      rfl
    rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_add hc10 hc20]
    refine mul_le_mul_right ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_)) _
    · exact htile
    · exact htail
  refine (mul_le_mul_right hnorm _).trans ?_
  rw [← ENNReal.ofReal_mul hR0.le, hsqrt]
  refine ENNReal.ofReal_le_ofReal ?_
  exact residual_numeric hd hS hR hη

end IsotropicDrift.Cover

end
