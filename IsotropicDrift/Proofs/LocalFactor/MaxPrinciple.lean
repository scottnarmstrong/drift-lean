/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.RoughDrift.AdjointSolve
public import PDEFoundation.Sobolev.H1.ZeroBoundary
import IsotropicDrift.Proofs.LocalFactor.Tools
import IsotropicDrift.Foundations.RoughDrift.ZeroTrace
import IsotropicDrift.Foundations.RoughDrift.EnergyBounds
import IsotropicDrift.Foundations.SolutionOperators.Duality
import PDEFoundation.Sobolev.Ch4.H10Algebra
import PDEFoundation.Sobolev.Ch4.H10Truncation

/-!
# A maximum principle for the adjoint equation

A weak solution of `∇·(aᵗ∇u + u b) = 0` in a bounded open set with `(u - ε)₊ ∈ H¹₀` for every
`ε > 0` is nonpositive. The test function is `min((u - δ)₊, δ)`: its gradient is supported on
`{δ < u ≤ 2δ}`, where `|u| ≤ 2δ`, so coercivity gives
`‖∇ψ‖ ≤ C δ ‖1_{δ < u ≤ 2δ} b‖`, and the Sobolev inequality gives
`|{u ≥ 2δ}|^{1/2} ≤ C ‖1_{δ < u ≤ 2δ} b‖ → 0`.

This replaces the product rule for `ρ / h_z` in the proof of the boundary bound
(Section 15).
-/

public section

open PDE PDE.Ch4Infra MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.LocalFactor

open Foundations Foundations.RoughDrift

variable {d : ℕ} {U : Set (Vec d)} {a : CoeffField d} {b : Vec d → Vec d} {κ M : ℝ}

/-- The truncation `min((u - δ)₊, δ)` as an `H¹₀` function, with its gradient. -/
private theorem exists_band_test (hU : IsOpen U) (hfin : volume U ≠ ⊤) (u : H1Function U)
    {δ : ℝ} (hδ : 0 < δ) (htr : MemH10 U (fun x => max (u x - δ) 0)) :
    ∃ ψ : H10Function U,
      (∀ x, ψ.toH1Function.toFun x = min (max (u x - δ) 0) δ) ∧
      ∀ᵐ x ∂volume.restrict U, ψ.toH1Function.grad x =
        {y | δ < u y ∧ u y ≤ 2 * δ}.indicator u.grad x := by
  have : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  let p : H1Function U := positivePartOpen hU u δ (memL2On_positivePart_of_finite u hfin δ)
  let z : H10Function U := ofMemH10 hU p htr
  let ψ : H10Function U := h10Sub z (positivePartH10 hU hfin z hδ.le)
  have hval (x : Vec d) : ψ.toH1Function.toFun x = min (max (u x - δ) 0) δ := by
    change max (u x - δ) 0 - max (max (u x - δ) 0 - δ) 0 = min (max (u x - δ) 0) δ
    rcases le_total (max (u x - δ) 0) δ with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]
  refine ⟨ψ, hval, ?_⟩
  let q : H1Function U := positivePartOpen hU z.toH1Function δ
    (memL2On_positivePart_of_finite z.toH1Function hfin δ)
  have hgrad := grad_ae_eq_of_ae_eq hU (z.toH1Function - q) ψ.toH1Function
    (Eventually.of_forall fun x => by
      rw [hval x]
      change max (u x - δ) 0 - max (max (u x - δ) 0 - δ) 0 = min (max (u x - δ) 0) δ
      rcases le_total (max (u x - δ) 0) δ with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
      · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel])
  filter_upwards [hgrad] with x hx
  rw [← hx]
  change posPartGrad u δ x - posPartGrad z.toH1Function δ x = _
  have hz : posPartGrad z.toH1Function δ x =
      {y | δ < max (u y - δ) 0}.indicator (posPartGrad u δ) x := rfl
  rw [hz]
  by_cases h1 : δ < u x
  · have hp : posPartGrad u δ x = u.grad x :=
      indicator_of_mem (show x ∈ {y | δ < u y} from h1) u.grad
    by_cases h2 : u x ≤ 2 * δ
    · have hn : x ∉ {y | δ < max (u y - δ) 0} :=
        not_lt.mpr (max_le (by linarith only [h2]) hδ.le)
      rw [indicator_of_notMem hn, sub_zero, hp,
        indicator_of_mem (show x ∈ {y | δ < u y ∧ u y ≤ 2 * δ} from ⟨h1, h2⟩)]
    · have hm : x ∈ {y | δ < max (u y - δ) 0} := by
        change δ < max (u x - δ) 0
        exact lt_max_of_lt_left (by linarith only [not_le.mp h2])
      rw [indicator_of_mem hm, sub_self,
        indicator_of_notMem (show x ∉ {y | δ < u y ∧ u y ≤ 2 * δ} from fun h => h2 h.2)]
  · have hp : posPartGrad u δ x = 0 :=
      indicator_of_notMem (show x ∉ {y | δ < u y} from h1) u.grad
    have hn : x ∉ {y | δ < max (u y - δ) 0} :=
      not_lt.mpr (max_le (by linarith only [not_lt.mp h1, hδ]) hδ.le)
    rw [indicator_of_notMem hn, sub_zero, hp,
      indicator_of_notMem (show x ∉ {y | δ < u y ∧ u y ≤ 2 * δ} from fun h => h1 h.1)]

/-- **Maximum principle for the adjoint equation.** -/
theorem localFactor_adjoint_nonpos (hd : 3 ≤ d) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hκ : 0 < κ) (ha : IsBoundedCoercive a U κ M) (hb : MemDriftLpOn U b)
    (u : H1Function U) (hu : IsWeakAdjointSol a b U u)
    (htr : ∀ ε : ℝ, 0 < ε → MemH10 U (fun x => max (u x - ε) 0)) :
    ∀ᵐ x ∂volume.restrict U, u x ≤ 0 := by
  have hfin : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_restrict.mpr hfin
  -- a measurable representative of `u`
  have hum : AEStronglyMeasurable u.toFun (volume.restrict U) := u.memL2.aestronglyMeasurable
  set w := hum.mk u.toFun with hw
  have hwm : Measurable w := hum.stronglyMeasurable_mk.measurable
  have huw : u.toFun =ᵐ[volume.restrict U] w := hum.ae_eq_mk
  have hbmag : MemLp (fun x => vecEuclideanNorm (b x)) 2 (volume.restrict U) := by
    refine hb.2.mono_exponent ?_
    rw [driftExponent, ← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    linarith only [this]
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := Nat.one_div_pos_of_nat
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A : ℕ → Set (Vec d) := fun n => {y | δ n < w y ∧ w y ≤ 2 * δ n}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_lt measurable_const hwm).inter (measurableSet_le hwm measurable_const)
  let s : ℕ → Set (Vec d) := fun n => {y | 2 * δ n ≤ w y}
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_le measurable_const hwm
  -- the Sobolev constant of `U`
  let C : ℝ≥0∞ := (zeroBoundarySobolevConstantTwo d : ℝ≥0∞) *
    (volume.restrict U) univ ^
      (1 / (2 : ℝ≥0∞).toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal)
  have h2star : (2 : ℝ≥0∞) ≤ sobolevTwoStar d := by
    have hd2 : (0 : NNReal) < (d : NNReal) - 2 :=
      tsub_pos_of_lt (by exact_mod_cast (show 2 < d by omega))
    have h : (2 : NNReal) ≤ sobolevTwoStar d := by
      unfold sobolevTwoStar
      rw [le_div_iff₀ hd2]
      exact mul_le_mul_of_nonneg_left tsub_le_self zero_le_two
    exact_mod_cast h
  have hrpos : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / (sobolevTwoStar d : ℝ≥0∞).toReal := by
    have h := ENNReal.toReal_mono ENNReal.coe_ne_top h2star
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by norm_num) h
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hrpos (measure_ne_top _ _))
  let Q : ℕ → ℝ := fun n => (eLpNorm ((A n).indicator fun x => vecEuclideanNorm (b x)) 2
    (volume.restrict U)).toReal
  have hkey (n : ℕ) : δ n * ((volume.restrict U) (s n) ^ (1 / 2 : ℝ)).toReal ≤
      C.toReal * (2 * δ n / κ * Q n) := by
    obtain ⟨ψ, hψ, hψg⟩ := exists_band_test hU hfin u (hδ n) (htr _ (hδ n))
    set G := ψ.toH1Function.grad with hG
    have hGA : ∀ᵐ x ∂volume.restrict U, G x = (A n).indicator u.grad x := by
      filter_upwards [hψg, huw] with x hx hux
      rw [hx]
      by_cases h : δ n < u x ∧ u x ≤ 2 * δ n
      · have h' : x ∈ A n := by
          change δ n < w x ∧ w x ≤ 2 * δ n
          rwa [← hux]
        rw [indicator_of_mem (show x ∈ {y | δ n < u y ∧ u y ≤ 2 * δ n} from h),
          indicator_of_mem h']
      · have h' : x ∉ A n := by
          change ¬ (δ n < w x ∧ w x ≤ 2 * δ n)
          rwa [← hux]
        rw [indicator_of_notMem (show x ∉ {y | δ n < u y ∧ u y ≤ 2 * δ n} from h),
          indicator_of_notMem h']
    have hg : MemLp (fun x => vecEuclideanNorm (G x)) 2 (volume.restrict U) :=
      ψ.toH1Function.gradMemL2.memLp_vecEuclideanNorm
    have hf : MemLp ((A n).indicator fun x => vecEuclideanNorm (b x)) 2 (volume.restrict U) :=
      hbmag.indicator (hA n)
    set N := (eLpNorm (fun x => vecEuclideanNorm (G x)) 2 (volume.restrict U)).toReal with hN
    have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
    obtain ⟨i₁, i₂, heq⟩ := hu ψ
    have hcoer : κ * N ^ 2 ≤
        ∫ x in U, vecDot (matVecMul (a x).transpose (u.grad x)) (G x) := by
      rw [hN, localFactor_sq_eLpNorm_two hg, ← integral_const_mul]
      have hint : Integrable (fun x => vecEuclideanNorm (G x) * vecEuclideanNorm (G x))
          (volume.restrict U) := hg.integrable_mul hg
      refine integral_mono_ae (hint.const_mul κ) i₁ ?_
      filter_upwards [hGA, ha.coercive] with x hx hco
      have hsq : vecEuclideanNorm (G x) * vecEuclideanNorm (G x) = vecNormSq (G x) := by
        rw [← pow_two, vecEuclideanNorm_sq]
      rw [hsq]
      by_cases h : x ∈ A n
      · rw [indicator_of_mem h] at hx
        refine (hco (G x)).trans_eq ?_
        rw [← hx, vecDot_comm (matVecMul (a x).transpose (G x))]
        exact (Matrix.dotProduct_transpose_mulVec (a x) (G x) (G x)).symm
      · rw [indicator_of_notMem h] at hx
        rw [hx]
        simp [vecNormSq, vecDot]
    have hdrift : -(∫ x in U, vecDot (b x) (G x) * u x) ≤ 2 * δ n * (Q n * N) := by
      have hint : Integrable (fun x => (A n).indicator (fun y => vecEuclideanNorm (b y)) x *
          vecEuclideanNorm (G x)) (volume.restrict U) := hf.integrable_mul hg
      refine (neg_le_abs _).trans ?_
      refine (abs_integral_le_integral_abs).trans ?_
      refine le_trans (integral_mono_ae i₂.abs (hint.const_mul (2 * δ n)) ?_) ?_
      · filter_upwards [hGA, huw] with x hx hux
        by_cases h : x ∈ A n
        · have h' : δ n < w x ∧ w x ≤ 2 * δ n := h
          rw [indicator_of_mem h, abs_mul, mul_comm]
          have hua : |u x| ≤ 2 * δ n := by
            rw [hux, abs_of_pos ((hδ n).trans h'.1)]
            exact h'.2
          exact mul_le_mul hua (abs_vecDot_le_vecEuclideanNorm_mul _ _) (abs_nonneg _)
            (mul_nonneg zero_le_two (hδ n).le)
        · rw [indicator_of_notMem h] at hx
          rw [indicator_of_notMem h, hx]
          simp [vecDot]
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (localFactor_integral_mul_le hf hg)
          (mul_nonneg zero_le_two (hδ n).le)
    have henergy : κ * N ^ 2 ≤ 2 * δ n * (Q n * N) := by
      refine hcoer.trans (le_trans ?_ hdrift)
      linarith only [heq]
    have hQ0 : 0 ≤ Q n := ENNReal.toReal_nonneg
    have hNle : N ≤ 2 * δ n / κ * Q n := by
      rcases hN0.eq_or_lt with h0 | h0
      · rw [← h0]
        exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two (hδ n).le) hκ.le) hQ0
      · have h : κ * N ≤ 2 * δ n * Q n := by
          refine le_of_mul_le_mul_right ?_ h0
          calc κ * N * N = κ * N ^ 2 := by ring
            _ ≤ 2 * δ n * (Q n * N) := henergy
            _ = 2 * δ n * Q n * N := by ring
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm]
        exact h
    -- Sobolev inequality
    have hsob : eLpNorm ψ.toH1Function.toFun 2 (volume.restrict U) ≤
        C * eLpNorm (fun x => vecEuclideanNorm (G x)) 2 (volume.restrict U) := by
      have h := eLpNorm_indicator_h10_le hd h2star ψ (MeasurableSet.univ)
      rw [indicator_univ] at h
      exact h.trans_eq (mul_right_comm _ _ _)
    have hlow : ‖δ n‖ₑ * (volume.restrict U) (s n) ^ (1 / 2 : ℝ) ≤
        eLpNorm ψ.toH1Function.toFun 2 (volume.restrict U) := by
      have hc := eLpNorm_indicator_const (μ := volume.restrict U) (c := δ n)
        (p := 2) (hs n).nullMeasurableSet (by norm_num) ENNReal.ofNat_ne_top
      rw [ENNReal.toReal_ofNat] at hc
      rw [← hc]
      refine eLpNorm_mono_ae
        ((aestronglyMeasurable_const.indicator (hs n))) ?_
      filter_upwards [huw] with x hux
      by_cases h : x ∈ s n
      · have h' : 2 * δ n ≤ u x := by
          rw [hux]
          exact h
        have hψx : ψ.toH1Function.toFun x = δ n := by
          rw [hψ x, max_eq_left (by linarith only [h', hδ n]),
            min_eq_right (by linarith only [h'])]
        rw [indicator_of_mem h, hψx]
      · rw [indicator_of_notMem h, norm_zero]
        exact norm_nonneg _
    have htot := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hg.eLpNorm_ne_top) (hlow.trans hsob)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg (hδ n).le]
      at htot
    exact htot.trans (mul_le_mul_of_nonneg_left hNle ENNReal.toReal_nonneg)
  have hQ : Tendsto Q atTop (𝓝 0) := by
    have h := localFactor_tendsto_eLpNorm_indicator (μ := volume.restrict U) (p := 2)
      (by norm_num) ENNReal.ofNat_ne_top hbmag hA (Eventually.of_forall fun x => by
        by_cases hx : 0 < w x
        · have h2 : Tendsto (fun n => 2 * δ n) atTop (𝓝 0) := by
            simpa only [mul_zero] using hδlim.const_mul 2
          filter_upwards [h2.eventually_lt_const hx] with n hn h
          exact absurd h.2 (not_le.mpr hn)
        · exact Eventually.of_forall fun n h => hx ((hδ n).trans h.1))
    exact (ENNReal.tendsto_toReal (by norm_num)).comp h
  have hbound (n : ℕ) : ((volume.restrict U) (s n) ^ (1 / 2 : ℝ)).toReal ≤
      C.toReal * (2 / κ * Q n) := by
    refine le_of_mul_le_mul_left ((hkey n).trans_eq ?_) (hδ n)
    ring
  have hzero : Tendsto (fun n => ((volume.restrict U) (s n) ^ (1 / 2 : ℝ)).toReal)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) hbound ?_
    simpa only [mul_zero] using (hQ.const_mul (2 / κ)).const_mul C.toReal
  have hmono : Monotone s := by
    intro m n hmn x hx
    have hle : δ n ≤ δ m :=
      one_div_le_one_div_of_le (Nat.cast_add_one_pos m)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact le_trans (mul_le_mul_of_nonneg_left hle zero_le_two) hx
  have hsn (n : ℕ) : (volume.restrict U) (s n) = 0 := by
    have hle : ((volume.restrict U) (s n) ^ (1 / 2 : ℝ)).toReal ≤ 0 := by
      refine ge_of_tendsto hzero ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      exact ENNReal.toReal_mono
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
        (ENNReal.rpow_le_rpow (measure_mono (hmono hm)) (by norm_num))
    have h0 := (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle ENNReal.toReal_nonneg)
    rcases h0 with h0 | h0
    · exact (ENNReal.rpow_eq_zero_iff.mp h0).elim (fun h => h.1)
        (fun h => absurd h.2 (by norm_num))
    · exact absurd h0 (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  have hall : ∀ᵐ x ∂volume.restrict U, ∀ n, x ∉ s n :=
    ae_all_iff.mpr fun n => (measure_eq_zero_iff_ae_notMem.mp (hsn n))
  filter_upwards [hall, huw] with x hx hux
  rw [hux]
  by_contra hpos
  have h2 : Tendsto (fun n => 2 * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδlim.const_mul 2
  obtain ⟨n, hn⟩ := (h2.eventually_lt_const (not_le.mp hpos)).exists
  exact hx n hn.le

end IsotropicDrift.LocalFactor
