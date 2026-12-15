/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
import IsotropicDrift.Frozen.Defs.ScaleParametersMShifted
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# Scale inequalities of Steps 2 and 3 of `p.moments`

The inequalities "at the base scale" used at Section 14 hold for every
sufficiently large base exponent, uniformly in the stage.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

/-- `τ ≤ 1/128` (Appendix A). -/
theorem mom_tau_le (K : DimensionalConstants d) (α : ℝ) : K.tau α ≤ 1 / 128 := by
  have h := K.gammaA_le
  have h' : K.tau α ≤ K.gammaA / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  linarith only [h, h']

theorem mom_tau_pos (K : DimensionalConstants d) (hα : 1 < α) : 0 < K.tau α := by
  have h := K.gammaA_pos
  exact lt_min (by norm_num) (lt_min (by linarith only [hα]) (by linarith only [h]))

private theorem mom_m_eq (S : ScaleParameters K α) (n : ℕ) :
    S.m n = Scales.exponent (K.tau α) S.mBase (n + 2) :=
  mShifted_eq_exponent S (n + 2)

/-- The radius as a real power of `3`. -/
theorem mom_r_rpow (S : ScaleParameters K α) (n : ℕ) : S.r n = (3 : ℝ) ^ (S.m n : ℝ) := by
  rw [ScaleParameters.r, Real.rpow_natCast]

private theorem mom_four_power {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 128) :
    (1 - 2 * t) * (1 + t / 2) ^ 4 ≤ 1 ∧ (1 + t / 2) ^ 3 ≤ 105 / 100 := by
  have h4 : (1 + t / 2) ^ 4 ≤ 1 + 2 * t + 2 * t ^ 2 := by
    nlinarith only [ht, ht', mul_nonneg (mul_nonneg ht ht) (sub_nonneg.mpr ht'),
      mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) (sub_nonneg.mpr ht'), pow_nonneg ht 2]
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ 1 - 2 * t := by linarith only [ht']
    refine (mul_le_mul_of_nonneg_left h4 hnn).trans ?_
    nlinarith only [ht, pow_nonneg ht 3, sq_nonneg t]
  · refine (pow_le_pow_left₀ (by positivity) (by linarith only [ht'] :
      1 + t / 2 ≤ 1 + 1 / 256) 3).trans (by norm_num)

private theorem mom_three_power {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 128) :
    (1 - 3 / 2 * t) * (1 + t / 2) ^ 3 ≤ 1 ∧ (1 + t / 2) ^ 2 ≤ 101 / 100 := by
  refine ⟨?_, ?_⟩
  · nlinarith only [ht, ht', sq_nonneg t, pow_nonneg ht 3, pow_nonneg ht 4,
      mul_nonneg (pow_nonneg ht 2) (sub_nonneg.mpr ht')]
  · refine (pow_le_pow_left₀ (by positivity) (by linarith only [ht'] :
      1 + t / 2 ≤ 1 + 1 / 256) 2).trans (by norm_num)

/-- The first inequality of Section 14, `10⁶√d r_{b-5} ≤ r_{b-1}^{2.1τ} r_{b-9}` with `b = n + 1`,
for any constant `C` in place of `10⁶√d`, at a large base exponent. -/
theorem mom_scale_root (S : ScaleParameters K α) (hα : 1 < α) {C : ℝ} (hC : 0 < C)
    (hm : 10 * (5 + Real.logb 3 C) ≤ K.tau α * S.mBase) (n : ℕ) (hn : 8 ≤ n) :
    C * S.r (n - 4) ≤ S.r n ^ (2.1 * K.tau α) * S.r (n - 8) := by
  set t := K.tau α with htdef
  have ht : 0 < t := mom_tau_pos K hα
  have ht' : t ≤ 1 / 128 := mom_tau_le K α
  have hbase : 0 < S.mBase := S.one_le_mBase
  have e1 : S.m (n - 4) = Scales.exponent t S.mBase (n - 6 + 4) := by
    rw [mom_m_eq, ← htdef]; congr 1; omega
  have e0 : S.m (n - 8) = Scales.exponent t S.mBase (n - 6) := by
    rw [mom_m_eq, ← htdef]; congr 1; omega
  have e2 : S.m n = Scales.exponent t S.mBase (n + 2) := by rw [mom_m_eq, ← htdef]
  have hit := (Scales.exponent_iterate (m₀ := S.mBase) ht.le (n - 6) 4 (by norm_num)).2
  have hmono : S.m (n - 4) ≤ S.m n := by
    rw [e1, e2]
    exact (Scales.exponent_strictMono ht hbase).monotone (by omega)
  have hlow : S.mBase ≤ S.m (n - 4) := by
    rw [e1]
    exact (Nat.le_add_right _ _).trans (Scales.base_add_le_exponent ht hbase _)
  rw [← e1, ← e0] at hit
  norm_num only [show (4 : ℕ) - 1 = 3 from rfl] at hit
  obtain ⟨h4, h3⟩ := mom_four_power ht.le ht'
  set x : ℝ := (S.m (n - 4) : ℝ) with hx
  set y : ℝ := (S.m (n - 8) : ℝ) with hy
  set z : ℝ := (S.m n : ℝ) with hz
  have hxz : x ≤ z := by rw [hx, hz]; exact_mod_cast hmono
  have hbx : (S.mBase : ℝ) ≤ x := by rw [hx]; exact_mod_cast hlow
  have hy0 : 0 ≤ y := by positivity
  have hmain : (1 - 2 * t) * x ≤ y + 21 / 5 := by
    have hnn : 0 ≤ 1 - 2 * t := by linarith only [ht']
    have h := mul_le_mul_of_nonneg_left hit.le hnn
    have h1 := mul_le_mul_of_nonneg_right h4 hy0
    have h2 : (1 - 2 * t) * (4 * (1 + t / 2) ^ 3) ≤ 21 / 5 := by
      calc _ ≤ (1 : ℝ) * (4 * (105 / 100)) :=
            mul_le_mul (by linarith only [ht]) (by linarith only [h3]) (by positivity)
              zero_le_one
        _ = _ := by norm_num
    calc (1 - 2 * t) * x ≤ (1 - 2 * t) * ((1 + t / 2) ^ 4 * y + 4 * (1 + t / 2) ^ 3) := h
      _ = (1 - 2 * t) * (1 + t / 2) ^ 4 * y + (1 - 2 * t) * (4 * (1 + t / 2) ^ 3) := by ring
      _ ≤ 1 * y + 21 / 5 := add_le_add h1 h2
      _ = y + 21 / 5 := by ring
  have hbig : 10 * (5 + Real.logb 3 C) ≤ t * x :=
    hm.trans (mul_le_mul_of_nonneg_left hbx ht.le)
  have htz : t * x ≤ t * z := mul_le_mul_of_nonneg_left hxz ht.le
  have hexp : Real.logb 3 C + x ≤ z * (2.1 * t) + y := by
    linarith only [hmain, hbig, htz]
  have hCe : C = (3 : ℝ) ^ Real.logb 3 C :=
    (Real.rpow_logb three_pos (by norm_num) hC).symm
  rw [mom_r_rpow S (n - 4), mom_r_rpow S n, mom_r_rpow S (n - 8), ← hx, ← hy, ← hz,
    ← Real.rpow_mul three_pos.le, ← Real.rpow_add three_pos]
  conv_lhs => rw [hCe, ← Real.rpow_add three_pos]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- The second inequality of Section 14, `r_{b-1}^{-2.25τ} r_b ≤ r_{b-4}` with `b = n + 1`. -/
theorem mom_scale_label (S : ScaleParameters K α) (hα : 1 < α)
    (hm : 20 ≤ K.tau α * S.mBase) (n : ℕ) (hn : 8 ≤ n) :
    S.r n ^ (-(2.25 * K.tau α)) * S.r (n + 1) ≤ S.r (n - 3) := by
  set t := K.tau α with htdef
  have ht : 0 < t := mom_tau_pos K hα
  have ht' : t ≤ 1 / 128 := mom_tau_le K α
  have hbase : 0 < S.mBase := S.one_le_mBase
  have e0 : S.m (n - 3) = Scales.exponent t S.mBase (n - 1) := by
    rw [mom_m_eq, ← htdef]; congr 1; omega
  have e2 : S.m n = Scales.exponent t S.mBase (n - 1 + 3) := by
    rw [mom_m_eq, ← htdef]; congr 1; omega
  have e3 : S.m (n + 1) = Scales.exponent t S.mBase (n - 1 + 3 + 1) := by
    rw [mom_m_eq, ← htdef]; congr 1; omega
  have hit := (Scales.exponent_iterate (m₀ := S.mBase) ht.le (n - 1) 3 (by norm_num)).2
  have hstep := (Scales.exponent_step_bounds (m₀ := S.mBase) ht.le (n - 1 + 3)).2
  rw [← e2, ← e0] at hit
  rw [← e3, ← e2] at hstep
  norm_num only [show (3 : ℕ) - 1 = 2 from rfl] at hit
  have hlow : S.mBase ≤ S.m n := by
    rw [e2]
    exact (Nat.le_add_right _ _).trans (Scales.base_add_le_exponent ht hbase _)
  obtain ⟨h3, h2⟩ := mom_three_power ht.le ht'
  set x : ℝ := (S.m n : ℝ) with hx
  set y : ℝ := (S.m (n - 3) : ℝ) with hy
  set z : ℝ := (S.m (n + 1) : ℝ) with hz
  have hbx : (S.mBase : ℝ) ≤ x := by rw [hx]; exact_mod_cast hlow
  have hy0 : 0 ≤ y := by positivity
  have hmain : (1 - 3 / 2 * t) * x ≤ y + 31 / 10 := by
    have hnn : 0 ≤ 1 - 3 / 2 * t := by linarith only [ht']
    have h := mul_le_mul_of_nonneg_left hit.le hnn
    have h1 := mul_le_mul_of_nonneg_right h3 hy0
    have h4 : (1 - 3 / 2 * t) * (3 * (1 + t / 2) ^ 2) ≤ 31 / 10 := by
      calc _ ≤ (1 : ℝ) * (3 * (101 / 100)) :=
            mul_le_mul (by linarith only [ht]) (by linarith only [h2]) (by positivity)
              zero_le_one
        _ ≤ _ := by norm_num
    calc (1 - 3 / 2 * t) * x
        ≤ (1 - 3 / 2 * t) * ((1 + t / 2) ^ 3 * y + 3 * (1 + t / 2) ^ 2) := h
      _ = (1 - 3 / 2 * t) * (1 + t / 2) ^ 3 * y +
            (1 - 3 / 2 * t) * (3 * (1 + t / 2) ^ 2) := by ring
      _ ≤ 1 * y + 31 / 10 := add_le_add h1 h4
      _ = y + 31 / 10 := by ring
  have hbig : 20 ≤ t * x := hm.trans (mul_le_mul_of_nonneg_left hbx ht.le)
  have hexp : x * -(2.25 * t) + z ≤ y := by
    have hzx : z ≤ x + t * x / 2 + 1 := by
      have : (1 + t / 2) * x + 1 = x + t * x / 2 + 1 := by ring
      exact hstep.le.trans_eq this
    linarith only [hmain, hbig, hzx]
  rw [mom_r_rpow S (n - 3), mom_r_rpow S n, mom_r_rpow S (n + 1), ← hx, ← hy, ← hz,
    ← Real.rpow_mul three_pos.le, ← Real.rpow_add three_pos]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- `r_n^{τ/2} ≤ L_n` (`l.entrance`(a), Appendix A). -/
theorem mom_ratio_lower (S : ScaleParameters K α) (hα : 1 < α) (n : ℕ) :
    S.r n ^ (K.tau α / 2) ≤ S.bigL n := by
  have ht : 0 < K.tau α := mom_tau_pos K hα
  have hr : 0 < S.r n := hierarchy_radius_pos S n
  rw [ScaleParameters.bigL, le_div_iff₀ hr]
  nth_rewrite 2 [← Real.rpow_one (S.r n)]
  rw [← Real.rpow_add hr, mom_r_rpow S n, mom_r_rpow S (n + 1), ← Real.rpow_mul three_pos.le]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h := (Scales.exponent_step_bounds (m₀ := S.mBase) ht.le (n + 2)).1
  rw [← mom_m_eq, ← mom_m_eq S (n + 1)] at h
  linarith only [h]

/-- `L_n ≤ 3 r_n^{τ/2}` (`l.entrance`(a), Appendix A). -/
theorem mom_ratio_upper (S : ScaleParameters K α) (hα : 1 < α) (n : ℕ) :
    S.bigL n ≤ 3 * S.r n ^ (K.tau α / 2) := by
  have ht : 0 < K.tau α := mom_tau_pos K hα
  have hr : 0 < S.r n := hierarchy_radius_pos S n
  rw [ScaleParameters.bigL, div_le_iff₀ hr, mul_assoc]
  nth_rewrite 2 [← Real.rpow_one (S.r n)]
  rw [← Real.rpow_add hr, add_comm (K.tau α / 2)]
  have h := Scales.radius_growth (m₀ := S.mBase) ht.le (n + 2)
  have e (j : ℕ) : Scales.radius (K.tau α) S.mBase (j + 2) = S.r j := by
    rw [Scales.radius, ← mom_m_eq]; rfl
  rw [show n + 2 + 1 = n + 1 + 2 by omega, e, e] at h
  exact h

/-- `r_{b-1}^{-2.25τ} < L_{b-1}^{-1/4}` (Section 14), given `10 ≤ r_n^τ`. -/
theorem mom_scale_candidate (S : ScaleParameters K α) (hα : 1 < α) (n : ℕ)
    (h10 : 10 ≤ S.r n ^ K.tau α) :
    S.r n ^ (-(2.25 * K.tau α)) < S.bigL n ^ (-(1 / 4 : ℝ)) := by
  have ht : 0 < K.tau α := mom_tau_pos K hα
  have hr : 0 < S.r n := hierarchy_radius_pos S n
  have hr1 : 1 ≤ S.r n := hierarchy_radius_one_le S n
  have hL : 0 < S.bigL n := (Real.rpow_pos_of_pos hr _).trans_le (mom_ratio_lower S hα n)
  rw [Real.rpow_neg hr.le, Real.rpow_neg hL.le]
  refine inv_strictAnti₀ (Real.rpow_pos_of_pos hL _) ?_
  have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) < S.r n ^ K.tau α := by
    refine lt_of_lt_of_le ?_ h10
    refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)) ?_
    rw [Real.rpow_one]; norm_num
  calc
    S.bigL n ^ (1 / 4 : ℝ) ≤ (3 * S.r n ^ (K.tau α / 2)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hL.le (mom_ratio_upper S hα n) (by norm_num)
    _ = (3 : ℝ) ^ (1 / 4 : ℝ) * S.r n ^ (K.tau α / 8) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
      ring_nf
    _ < S.r n ^ K.tau α * S.r n ^ (K.tau α / 8) :=
      mul_lt_mul_of_pos_right h3 (Real.rpow_pos_of_pos hr _)
    _ = S.r n ^ (K.tau α + K.tau α / 8) := (Real.rpow_add hr _ _).symm
    _ ≤ S.r n ^ (2.25 * K.tau α) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [ht])

/-- Every scale inequality used by Steps 2 and 3, at a large base exponent
(Section 14). -/
theorem mom_scale_thresholds (K : DimensionalConstants d) (hd : 3 ≤ d) (hα : 1 < α) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      (∀ n, 8 ≤ n → 10 ^ 6 * Real.sqrt d * S.r (n - 4) ≤
        S.r n ^ (2.1 * K.tau α) * S.r (n - 8)) ∧
      (∀ n, 8 ≤ n → S.r n ^ (-(2.25 * K.tau α)) * S.r (n + 1) ≤ S.r (n - 3)) ∧
      (∀ n, (10 : ℝ) ^ 4 ≤ S.r n ^ (0.20 * K.tau α)) ∧
      (∀ n, S.r n ^ (-(2.25 * K.tau α)) < S.bigL n ^ (-(1 / 4 : ℝ))) ∧
      (∀ n, 100 * Real.sqrt d ≤ S.bigL n) ∧
      ∀ n, 100 * Real.sqrt d ≤ S.r n := by
  have ht : 0 < K.tau α := mom_tau_pos K hα
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by
    have : 0 < d := by omega
    exact_mod_cast this)
  have hC : (0 : ℝ) < 10 ^ 6 * Real.sqrt d := mul_pos (by norm_num) hsd
  have hC' : (0 : ℝ) < 100 * Real.sqrt d := mul_pos (by norm_num) hsd
  obtain ⟨N₁, h₁⟩ := hierarchy_scale_threshold (K := K) hα (10 ^ 4) (by norm_num)
    (0.20 * K.tau α) (mul_pos (by norm_num) ht)
  obtain ⟨N₂, h₂⟩ := hierarchy_scale_threshold (K := K) hα 10 (by norm_num) (K.tau α) ht
  obtain ⟨N₃, h₃⟩ := hierarchy_scale_threshold (K := K) hα (100 * Real.sqrt d) hC'
    (K.tau α / 2) (half_pos ht)
  obtain ⟨N₄, h₄⟩ := hierarchy_scale_threshold (K := K) hα (100 * Real.sqrt d) hC' 1 one_pos
  set A := 10 * (5 + Real.logb 3 (10 ^ 6 * Real.sqrt d)) + 20 with hA
  refine ⟨max (max N₁ N₂) (max (max N₃ N₄) ⌈A / K.tau α⌉₊), fun S hS => ?_⟩
  simp only [max_le_iff] at hS
  obtain ⟨⟨hS₁, hS₂⟩, ⟨hS₃, hS₄⟩, hS₅⟩ := hS
  have hbig : A ≤ K.tau α * S.mBase := by
    have h : A / K.tau α ≤ S.mBase := Nat.ceil_le.mp hS₅
    rw [div_le_iff₀ ht] at h
    linarith only [h]
  have hlog : 0 ≤ Real.logb 3 (10 ^ 6 * Real.sqrt d) := by
    refine Real.logb_nonneg (by norm_num) ?_
    have : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by
      have : 1 ≤ d := by omega
      exact_mod_cast this)
    nlinarith only [this]
  refine ⟨fun n hn => mom_scale_root S hα hC (by linarith only [hbig, hA]) n hn,
    fun n hn => mom_scale_label S hα (by linarith only [hbig, hA, hlog]) n hn,
    h₁ S hS₁, fun n => mom_scale_candidate S hα n (h₂ S hS₂ n),
    fun n => (h₃ S hS₃ n).trans (mom_ratio_lower S hα n), fun n => ?_⟩
  simpa only [Real.rpow_one] using h₄ S hS₄ n

end IsotropicDrift.Construction

end
