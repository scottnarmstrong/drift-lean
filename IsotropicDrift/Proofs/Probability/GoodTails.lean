/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Foundations.DriftLimit.IncrementBounds
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Basic
import IsotropicDrift.Proofs.Hierarchy.Scales
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.Interval

/-! # The stage-test and drift tails at the next date (Section 14) -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem scale_m_mono (p : ConstructionParams d) : Monotone p.S.m := by
  intro i j hij
  simp only [ScaleParameters.m, mShifted_eq_exponent]
  exact (Scales.exponent_strictMono (p.K.tau_pos p.S.one_lt_alpha)
    p.S.one_le_mBase).monotone (Nat.add_le_add_right hij 2)

theorem scale_base_le_m (p : ConstructionParams d) (n : ℕ) : p.S.mBase ≤ p.S.m n := by
  simp only [ScaleParameters.m, mShifted_eq_exponent]
  exact (Nat.le_add_right _ _).trans
    (Scales.base_add_le_exponent (p.K.tau_pos p.S.one_lt_alpha) p.S.one_le_mBase _)

private theorem next_tail_scalar {m d : ℝ} (hm : 40 ≤ m) (hd : 3 ≤ d) :
    m ^ 2 + d * (m + 4) * Real.log 3 + 2 ≤ 3 * d * m ^ 3 := by
  have hm0 : 0 ≤ m := by linarith only [hm]
  have hd0 : 0 ≤ d := by linarith only [hd]
  have hlog : Real.log 3 ≤ 2 := by
    simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have h0 : m ^ 2 ≤ d * m ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hd])
  have hdm : d * (m + 4) * Real.log 3 ≤ d * m ^ 2 := by
    calc
      _ ≤ d * (m + 4) * 2 :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hd0 (by linarith only [hm]))
      _ ≤ d * (4 * m) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith only [hm]) hd0
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hd0
        rw [pow_two, mul_comm 4]
        exact mul_le_mul_of_nonneg_left (by linarith only [hm]) hm0
  have h2 : (2 : ℝ) ≤ d * m ^ 2 := by
    refine le_trans ?_ h0
    rw [pow_two]
    exact (by norm_num : (2 : ℝ) ≤ 40 * 40).trans
      (mul_le_mul hm hm (by norm_num) hm0)
  have hc : m ^ 2 ≤ m ^ 3 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hm])
  linarith only [h0, hdm, h2, mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 3 * d)]

private theorem next_tail_of_cubic {m d x : ℝ} (hm : 40 ≤ m) (hd : 3 ≤ d)
    (hx : 3 * d * m ^ 3 ≤ x) :
    Real.exp (d * (m + 4) * Real.log 3) * Real.exp (-x) ≤
      (1 / 3) * Real.exp (-m ^ 2) := by
  have h := next_tail_scalar hm hd
  rw [← Real.exp_add]
  calc
    _ ≤ Real.exp (-2 - m ^ 2) := Real.exp_le_exp.mpr (by linarith only [h, hx])
    _ = Real.exp (-2) * Real.exp (-m ^ 2) := by rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 2)]
      have h := Real.add_one_le_exp 2
      linarith only [h]

private theorem radius_power_dominates (p : ConstructionParams d) (n : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    p.S.r n ^ p.K.delta1 p.α ≤ p.S.r n ^ (c * p.K.delta1 p.α) := by
  apply Real.rpow_le_rpow_of_exponent_le
  · unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  · apply le_mul_of_one_le_left _ hc
    rw [p.K.delta1_eq]
    exact div_nonneg (p.K.tau_pos p.S.one_lt_alpha).le (by norm_num)

/-- The `p.update`(d) tail, once available, pays one third of the next Gaussian bound. -/
theorem next_stage_tail (p : ConstructionParams d) (n : ℕ) (hd : 3 ≤ d)
    (hbase : 40 ≤ p.S.mBase)
    (hc : 3 * (d : ℝ) * (p.S.m (n + 1) : ℝ) ^ 3 ≤ p.S.r n ^ p.K.delta1 p.α) :
    Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α))) ≤
      (1 / 3) * Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2)) := by
  have hm : (40 : ℝ) ≤ p.S.m (n + 1) := by exact_mod_cast hbase.trans (scale_base_le_m p _)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hx := hc.trans (radius_power_dominates p n (show (1 : ℝ) ≤ 1.8 by norm_num))
  refine le_trans ?_ (next_tail_of_cubic hm hd' hx)
  apply le_mul_of_one_le_left (Real.exp_nonneg _)
  exact Real.one_le_exp_iff.mpr (mul_nonneg (by positivity)
    (Real.log_nonneg (by norm_num)))

private theorem increment_index_window (p : ConstructionParams d) (n : ℕ) (z : Fin d → ℤ) :
    ∃ B : Finset (Fin d → ℤ), (B.card : ℝ) ≤ Real.exp (d * ((p.S.m (n + 1) : ℝ) + 4) * Real.log 3) ∧
      ∀ k : Fin d → ℤ,
        (cube (latticePoint z + p.S.r n • latticePoint k) (p.S.r n) ∩
          cube (latticePoint z) (59.5 * p.S.r (n + 1))).Nonempty → k ∈ B := by
  classical
  let R : ℕ := 3 ^ p.S.m (n + 1)
  let r := p.S.r n
  let B := Fintype.piFinset fun _ : Fin d => Finset.Icc (-(31 * (R : ℤ))) (31 * (R : ℤ))
  have hcast : (R : ℝ) = p.S.r (n + 1) := by simp only [R, ScaleParameters.r, Nat.cast_pow, Nat.cast_ofNat]
  have hR : 1 ≤ R := Nat.one_le_of_lt (by dsimp [R]; positivity)
  have hr : 1 ≤ r := by unfold r ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hrR : r ≤ R := by
    rw [hcast]
    unfold r ScaleParameters.r
    exact pow_le_pow_right₀ (by norm_num) (scale_m_mono p (Nat.le_add_right _ _))
  refine ⟨B, ?_, ?_⟩
  · have hcard : B.card ≤ (81 * R) ^ d := by
      rw [Fintype.card_piFinset]
      calc
        _ ≤ ∏ _ : Fin d, 81 * R := by
          apply Finset.prod_le_prod
          intro _ _
          rw [Int.card_Icc]
          omega
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hreal : (B.card : ℝ) ≤ ((81 : ℝ) * R) ^ d := by exact_mod_cast hcard
    refine hreal.trans_eq ?_
    dsimp only [R]
    rw [Nat.cast_pow, Nat.cast_ofNat, show (81 : ℝ) = 3 ^ (4 : ℕ) by norm_num, ← pow_add,
      ← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    push_cast
    congr 1
    ring
  · rintro k ⟨x, hx, hx'⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := hx i (mem_univ i)
    have hi' := hx' i (mem_univ i)
    change (z i : ℝ) + r * (k i : ℝ) - r / 2 < x i ∧
      x i < (z i : ℝ) + r * (k i : ℝ) + r / 2 at hi
    change (z i : ℝ) - 59.5 * p.S.r (n + 1) / 2 < x i ∧
      x i < (z i : ℝ) + 59.5 * p.S.r (n + 1) / 2 at hi'
    rw [← hcast] at hi'
    have hmul : |r * (k i : ℝ)| ≤ 31 * (R : ℝ) := by
      rw [abs_le]
      constructor <;> linarith only [hrR, hi.1, hi.2, hi'.1, hi'.2]
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hr)] at hmul
    have hk : |(k i : ℝ)| ≤ 31 * (R : ℝ) :=
      (le_mul_of_one_le_left (abs_nonneg _) hr).trans hmul
    exact Finset.mem_Icc.mpr
      ⟨by exact_mod_cast (abs_le.mp hk).1, by exact_mod_cast (abs_le.mp hk).2⟩

/-- The increment part of the good-event estimate, from the drift lemma and the cubic threshold. -/
theorem next_increment_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : Ω → PDE.Vec d → PDE.Mat d}
    {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d} (p : ConstructionParams d) (n : ℕ)
    (hd : 3 ≤ d) (hbase : 40 ≤ p.S.mBase) (hη : 0 < p.η)
    (hc : 3 * (d : ℝ) * (p.S.m (n + 1) : ℝ) ^ 3 ≤ p.S.r n ^ p.K.delta1 p.α)
    (Cb : ℝ) (hC : Cb ≤ p.E.cDrift)
    (hDrift : ∀ z : Fin d → ℤ, IsBigOGammaOne P
        (fun ω => DriftLimit.driftCubeNorm z (p.S.m n)
          (fun x => bs (p.S.m (n + 1)) ω x - bs (p.S.m n) ω x))
        (Cb * (p.η * 1) * (3 : ℝ) ^ (-(p.α * p.S.m n)))) (z : Fin d → ℤ) :
    P {ω | ¬ incrementEvent p n z (realize a bs ω)} ≤
      ENNReal.ofReal ((1 / 3) * Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2))) := by
  let r := p.S.r n
  let R : ℕ := 3 ^ p.S.m n
  let δ := p.K.delta1 p.α
  let x := r ^ (2 * δ)
  let m := (p.S.m (n + 1) : ℝ)
  have hm : (40 : ℝ) ≤ m := by
    dsimp [m]
    exact_mod_cast hbase.trans (scale_base_le_m p (n + 1))
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hx := hc.trans (radius_power_dominates p n (show (1 : ℝ) ≤ 2 by norm_num))
  have hx1 : 1 ≤ x := by
    have hr : 1 ≤ r := by unfold r ScaleParameters.r; exact one_le_pow₀ (by norm_num)
    refine Real.one_le_rpow hr (mul_nonneg (by norm_num) ?_)
    dsimp [δ]
    rw [p.K.delta1_eq]
    exact div_nonneg (p.K.tau_pos p.S.one_lt_alpha).le (by norm_num)
  have hr : 0 < r := by unfold r ScaleParameters.r; positivity
  have hscale : (3 : ℝ) ^ (-(p.α * p.S.m n)) = r ^ (-p.α) := by
    unfold r ScaleParameters.r
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hlev : x * (Cb * (p.η * 1) * (3 : ℝ) ^ (-(p.α * p.S.m n))) ≤
      p.E.cDrift * p.η * r ^ (-p.α + 2 * δ) := by
    rw [hscale, mul_one, Real.rpow_add hr]
    calc
      _ = Cb * p.η * r ^ (-p.α) * x := by ring
      _ ≤ p.E.cDrift * p.η * r ^ (-p.α) * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC hη.le)
          (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hr.le _)
      _ = _ := mul_assoc _ _ _
  obtain ⟨B, hB, hcover⟩ := increment_index_window p n z
  let E (k : Fin d → ℤ) : Set Ω := {ω |
    ENNReal.ofReal (x * (Cb * (p.η * 1) * (3 : ℝ) ^ (-(p.α * p.S.m n)))) <
      DriftLimit.driftCubeNorm (z + (R : ℤ) • k) (p.S.m n)
        (fun y => bs (p.S.m (n + 1)) ω y - bs (p.S.m n) ω y)}
  have hsub : {ω | ¬ incrementEvent p n z (realize a bs ω)} ⊆ ⋃ k ∈ B, E k := by
    intro ω hω
    change ¬ incrementEvent p n z (realize a bs ω) at hω
    unfold incrementEvent at hω
    push Not at hω
    obtain ⟨k, hk, hlt⟩ := hω
    refine mem_iUnion₂.mpr ⟨k, hcover k hk, ?_⟩
    have hcenter : latticePoint (z + (R : ℤ) • k) = latticePoint z + r • latticePoint k := by
      funext i
      change ((z i + (R : ℤ) * k i : ℤ) : ℝ) = (z i : ℝ) + r * (k i : ℝ)
      push_cast
      simp only [R, Nat.cast_pow, Nat.cast_ofNat, r, ScaleParameters.r]
    change ENNReal.ofReal _ < DriftLimit.driftCubeNorm _ _ _
    rw [DriftLimit.driftCubeNorm, hcenter]
    exact (ENNReal.ofReal_le_ofReal hlev).trans_lt hlt
  calc
    _ ≤ ∑ k ∈ B, P (E k) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _ ∈ B, ENNReal.ofReal (Real.exp (-x)) :=
      Finset.sum_le_sum fun k _ => hDrift (z + (R : ℤ) • k) x hx1
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _), Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hB
        (Real.exp_nonneg _)).trans (next_tail_of_cubic hm hd' hx))

end IsotropicDrift.Construction
