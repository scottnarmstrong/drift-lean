/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
public import IsotropicDrift.Proofs.UpdateConcentration.TiledHoeffding
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Analysis.SpecialFunctions.Exp
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.BaseRows
import IsotropicDrift.Foundations.Params.Caps
import IsotropicDrift.Foundations.Params.Exponents

/-!
# The numeric step of the substep tests (Section 11)

The weights live on `C (S/D_ν)^d` tiles, so the denominator in `e.upd.hoeff` is at most
`C (D_ν/s)^d l^{2-d} d_ν²`. As `d ≥ 3`, `D_ν/s ≤ C N_{n+8}`, `N_{n+8}^d ≤ r^{0.06 δ₁}` and there
are at most `T^{3d}` weight families, the probability that one of the tests fails is at most
`2 · 3^d T^{3d} exp(-c r^{1.92 δ₁}) ≤ exp(-c₁ r^{1.9 δ₁})` at a large base scale.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace IsotropicDrift.UpdateConcentration

open IsotropicDrift.Construction

variable {d : ℕ}

/-- The elementary facts on the stage exponents used here. -/
private theorem stage_facts (K : DimensionalConstants d) {α : ℝ} (hd : 3 ≤ d)
    (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (n : ℕ) :
    (1 : ℝ) ≤ S.m n ∧ (S.m (n + 1) : ℝ) ≤ 2 * S.m n ∧
      (S.capN (n + 8) : ℝ) ≤ 3 * S.m n ∧
      (1 + K.tau α / 2) * (S.m n : ℝ) ≤ S.m (n + 1) := by
  have hτ := K.tau_pos S.one_lt_alpha
  have hstep (j : ℕ) : S.mShifted j ≤ S.mShifted (j + 1) := by
    have h : (S.mShifted j : ℝ) ≤ (1 + K.tau α / 2) * S.mShifted j :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hτ])
    rw [ScaleParameters.mShifted]
    exact_mod_cast h.trans (Nat.le_ceil _)
  have hmono : Monotone S.m := fun a b hab =>
    monotone_nat_of_le_succ hstep (Nat.add_le_add_right hab 2)
  have hone (j : ℕ) : 1 ≤ S.mShifted j := by
    induction j with
    | zero => exact S.one_le_mBase
    | succ j ih => exact ih.trans (hstep j)
  have hm1 : (1 : ℝ) ≤ S.m n := by exact_mod_cast hone (n + 2)
  have h5 (j : ℕ) : (S.m (j + 5) : ℝ) < 1.33 * S.m j :=
    (ScaleParameters.capN_lt S hm j).1
  have h1 : (S.m (n + 1) : ℝ) ≤ 2 * S.m n := by
    have h : (S.m (n + 1) : ℝ) ≤ S.m (n + 5) := Nat.cast_le.mpr (hmono (by omega))
    linarith only [h, h5 n, hm1]
  have hc0 : 0 < K.cSharp α := by
    have hr : 0 ≤ K.rSep := le_trans (by rw [cRad]; positivity) K.rSep_ge
    have hlog : 0 < Real.logb 3 (30 * (2 * K.cShell + 4 * K.rSep + 4)) :=
      Real.logb_pos (by norm_num) (by linarith only [K.two_le_cShell, hr])
    unfold DimensionalConstants.cSharp
    positivity
  have hc1 : K.cSharp α ≤ 1 := by
    have h := (ScaleParameters.cSharp_log_bounds (K := K) hd S.one_lt_alpha).2
    have hl : 1 ≤ Real.logb 3 (2 * K.cShell) := by
      rw [← Real.logb_self_eq_one (show 1 < (3 : ℝ) by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        (by linarith only [K.two_le_cShell])
    have h' := (le_mul_of_one_le_right hc0.le hl).trans h
    have ht := (K.tau_bounds (α := α)).1
    linarith only [h', ht]
  refine ⟨hm1, h1, ?_, ?_⟩
  · have h8 : (S.capN (n + 8) : ℝ) <
        1.33 * K.cSharp α * Real.logb 3 (S.r (n + 4)) + 1 :=
      (ScaleParameters.capN_lt S hm (n + 4)).2
    have hlog : Real.logb 3 (S.r (n + 4)) = S.m (n + 4) := by
      rw [ScaleParameters.r, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have h4 : (S.m (n + 4) : ℝ) ≤ 1.33 * S.m n :=
      (Nat.cast_le.mpr (hmono (by omega : n + 4 ≤ n + 5))).trans (h5 n).le
    have hc : 1.33 * K.cSharp α * (S.m (n + 4) : ℝ) ≤ 1.33 * 1 * (1.33 * S.m n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc1 (by norm_num)) h4 (Nat.cast_nonneg _)
        (by norm_num)
    rw [hlog] at h8
    linarith only [h8, hc, hm1]
  · change (1 + K.tau α / 2) * (S.mShifted (n + 2) : ℝ) ≤ S.mShifted (n + 3)
    rw [show n + 3 = (n + 2) + 1 from rfl, ScaleParameters.mShifted]
    exact Nat.le_ceil _

private theorem delta1_pos (K : DimensionalConstants d) {α : ℝ} (hd : 3 ≤ d) (hα : 1 < α) :
    0 < K.delta1 α := by
  have hτ := K.tau_pos hα
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [K.delta1_eq]
  positivity

/-- `N_{n+8}^d ≤ r_n^{0.06 δ₁}` at a large base scale (Section 11). -/
theorem eventually_capN_pow_le (K : DimensionalConstants d) {α : ℝ} (hd : 3 ≤ d)
    (hα : 1 < α) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      (S.capN (n + 8) : ℝ) ^ d ≤ S.r n ^ (0.06 * K.delta1 α) := by
  have hδ := delta1_pos K hd hα
  have hs : 0 < 0.03 * K.delta1 α := mul_pos (by norm_num) hδ
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_const_le_r_rpow K hα ((3 : ℝ) ^ d) hs
  obtain ⟨N, hN⟩ := ScaleParameters.eventually_m_rpow_le_r_rpow K hα (d : ℝ) hs
  refine ⟨max 40 (max M N), fun S hS n => ?_⟩
  have h40 : 40 ≤ S.mBase := (le_max_left _ _).trans hS
  have hMS := hM S ((le_max_left _ _).trans ((le_max_right _ _).trans hS)) n
  have hNS := hN S ((le_max_right _ _).trans ((le_max_right _ _).trans hS)) n
  rw [Real.rpow_natCast] at hNS
  have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (stage_facts K hd S h40 n).2.2.1 d).trans ?_
  rw [mul_pow, show 0.06 * K.delta1 α = 0.03 * K.delta1 α + 0.03 * K.delta1 α by ring,
    Real.rpow_add hr]
  exact mul_le_mul hMS hNS (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hr.le _)

/-- The range side is below the next substep scale, `D_ν ≤ s_{ν+1}`, at a large base scale. -/
theorem eventually_updateRange_le (K : DimensionalConstants d) {α : ℝ} (hd : 3 ≤ d)
    (hα : 1 < α) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ mbar : ℕ, ∀ p : ConstructionParams d, p.K = K → p.α = α → mbar ≤ p.S.mBase →
      ∀ n ν : ℕ, updateRange p C₁ n ν ≤ substepScale p n (ν + 1) := by
  have hτ := K.tau_pos hα
  have hsub : (0 : ℝ) < (nSub d : ℕ) := by
    exact_mod_cast (show 0 < nSub d by unfold nSub; omega)
  have he : 0 < K.tau α / (4 * (nSub d : ℕ)) := div_pos hτ (mul_pos four_pos hsub)
  let Cr := max 65 (6 * C₁ + 3)
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_const_le_r_rpow K hα (9 * Cr) he
  obtain ⟨N, hN⟩ := ScaleParameters.eventually_m_rpow_le_r_rpow K hα 1 he
  obtain ⟨Q, hQ⟩ := ScaleParameters.eventually_substep_scales K hd hα
  refine ⟨max 40 (max M (max N Q)), fun p hK hpα hS n ν => ?_⟩
  subst hK hpα
  have h40 : 40 ≤ p.S.mBase := (le_max_left _ _).trans hS
  have hrest := (le_max_right _ _).trans hS
  have hMS := hM p.S ((le_max_left _ _).trans hrest) n
  have hrest' := (le_max_right _ _).trans hrest
  have hNS := hN p.S ((le_max_left _ _).trans hrest') n
  have hratio : 1000 ≤ substepScale p n (ν + 1) / substepScale p n ν :=
    ((hQ p.S ((le_max_right _ _).trans hrest') n).2 ν).1
  have hs := substepScale_pos p n ν
  rw [le_div_iff₀ hs] at hratio
  by_cases hν : ν = 0
  swap
  · unfold updateRange
    rw [ite_eq_right hν]
    linarith only [hratio, hs]
  subst hν
  obtain ⟨hm1, _, hcap, hstep⟩ := stage_facts p.K hd p.S h40 n
  have hr := radius_pos p n
  have hdiv := updateRange_div_le p hd hC₁ n 0
  rw [substepScale_zero, div_le_iff₀ hr] at hdiv
  refine hdiv.trans ?_
  change _ ≤ p.S.r n * (3 : ℝ) ^
    ((0 + 1) * (p.S.m (n + 1) - p.S.m n) / nSub d)
  rw [zero_add, one_mul, mul_comm (p.S.r n)]
  refine mul_le_mul_of_nonneg_right ?_ hr.le
  let q := (p.S.m (n + 1) - p.S.m n) / nSub d
  have hmono : p.S.m n ≤ p.S.m (n + 1) := by
    have h : (p.S.m n : ℝ) ≤ p.S.m (n + 1) :=
      le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hτ])) hstep
    exact_mod_cast h
  have hq : p.K.tau p.α / (2 * (nSub d : ℕ)) * p.S.m n ≤ (q : ℝ) + 1 := by
    have h₁ : p.S.m (n + 1) - p.S.m n < (q + 1) * nSub d := by
      have hn : 0 < nSub d := by unfold nSub; omega
      have h := Nat.lt_div_mul_add (a := p.S.m (n + 1) - p.S.m n) hn
      rw [Nat.add_mul, Nat.one_mul]
      exact h
    have h₂ : ((p.S.m (n + 1) : ℝ) - p.S.m n) ≤ ((q : ℝ) + 1) * (nSub d : ℕ) := by
      rw [← Nat.cast_sub hmono]
      exact_mod_cast h₁.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos two_pos hsub)]
    have h₃ : (0 : ℝ) ≤ ((q : ℝ) + 1) * (nSub d : ℕ) :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hsub.le
    linarith only [h₂, h₃, hstep]
  have hpow : p.S.r n ^ (p.K.tau p.α / (2 * (nSub d : ℕ))) ≤ 3 * (3 : ℝ) ^ q := by
    have h3 : 3 * (3 : ℝ) ^ q = (3 : ℝ) ^ ((q : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one, mul_comm]
    rw [h3, ScaleParameters.r, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq
  have hprod : 9 * Cr * (p.S.m n : ℝ) ≤
      p.S.r n ^ (p.K.tau p.α / (2 * (nSub d : ℕ))) := by
    rw [Real.rpow_one] at hNS
    rw [show p.K.tau p.α / (2 * (nSub d : ℕ)) =
        p.K.tau p.α / (4 * (nSub d : ℕ)) + p.K.tau p.α / (4 * (nSub d : ℕ)) by ring,
      Real.rpow_add hr]
    exact mul_le_mul hMS hNS (Nat.cast_nonneg _) (Real.rpow_nonneg hr.le _)
  have hCr : 0 ≤ Cr := le_trans (by norm_num) (le_max_left _ _)
  have hcm := mul_le_mul_of_nonneg_left hcap hCr
  change Cr * (p.S.capN (n + 8) : ℝ) ≤ (3 : ℝ) ^ q
  linarith only [hcm, hprod, hpow]

/-- **The denominator of `e.upd.hoeff`** (Section 11): for weights bounded by `C_a S^{1-d}`
on cells within `ρ S` of a point, with tiles of side `D ≤ S`, the denominator is at most
`C (D/s)^d l^{2-d} d_ν²`, `l = S/s`. -/
theorem weight_denominator_le {κ : Type*} {D s S ρ Ca dν : ℝ} (hD : 0 < D) (hs : 0 < s)
    (hDS : D ≤ S) (hρ : 0 ≤ ρ) (o c : PDE.Vec d) (cells : Finset κ) (x : κ → PDE.Vec d)
    (hx : ∀ k ∈ cells, ∀ i, |x k i - c i| ≤ ρ * S) :
    (D ^ d * dν / s) ^ 2 *
        ∑ _Q ∈ cells.image (fun k => tileIndex o D (x k)), (Ca * S / S ^ d) ^ 2 ≤
      ((2 * ρ + 2) ^ d * Ca ^ 2) * (D / s) ^ d * ((S / s) ^ 2 / (S / s) ^ d) * dν ^ 2 := by
  have hS : 0 < S := hD.trans_le hDS
  have hcard : ((cells.image (fun k => tileIndex o D (x k))).card : ℝ) ≤
      (2 * ρ + 2) ^ d * (S / D) ^ d := by
    refine (card_image_tileIndex_le (R := ρ * S) hD (mul_nonneg hρ hS.le) o c cells x
      hx).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (add_nonneg (div_nonneg (mul_nonneg two_pos.le
      (mul_nonneg hρ hS.le)) hD.le) two_pos.le) ?_ d
    have h1 : 1 ≤ S / D := (one_le_div hD).mpr hDS
    have h2 : 2 * (ρ * S) / D = 2 * ρ * (S / D) := by ring
    have h3 : (2 * ρ + 2) * (S / D) = 2 * ρ * (S / D) + 2 * (S / D) := by ring
    linarith only [h1, h2, h3]
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  have h1 : S ^ d ≠ 0 := pow_ne_zero _ hS.ne'
  have h2 : s ^ d ≠ 0 := pow_ne_zero _ hs.ne'
  have h3 : D ^ d ≠ 0 := pow_ne_zero _ hD.ne'
  simp only [div_pow]
  field_simp

/-- One weight family: the exponent in `e.upd.hoeff` at the level of the substep test is at
least a constant times `r^{1.92 δ₁}` (Section 11). -/
private theorem exponent_le {c Cden Cr r δ l dν N den X : ℝ} (hc : 0 < c)
    (hCden : 0 < Cden) (hCr : 0 < Cr) (hr : 0 < r) (hl : 1 ≤ l) {m : ℕ} (hm : 3 ≤ m)
    (hX0 : 0 ≤ X) (hX : X ≤ Cr * N) (hN : N ^ m ≤ r ^ (0.06 * δ))
    (hden : 0 < den) (hdenle : den ≤ Cden * X ^ m * (l ^ 2 / l ^ m) * dν ^ 2) :
    -(c * (r ^ (0.99 * δ) * l ^ (-(1 / 2 : ℝ)) * dν) ^ 2) / den ≤
      -(c / (Cden * Cr ^ m) * r ^ (1.92 * δ)) := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  let u := r ^ (0.99 * δ) * l ^ (-(1 / 2 : ℝ)) * dν
  have hu : u ^ 2 = r ^ (1.92 * δ) * r ^ (0.06 * δ) * l⁻¹ * dν ^ 2 := by
    have h₁ : (r ^ (0.99 * δ)) ^ 2 = r ^ (1.92 * δ) * r ^ (0.06 * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 1
      push_cast
      ring
    have h₂ : (l ^ (-(1 / 2 : ℝ))) ^ 2 = l⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le,
        show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    simp only [u, mul_pow, h₁, h₂]
  have hlm : l ^ 2 / l ^ m ≤ l⁻¹ := by
    rw [div_le_iff₀ (pow_pos hl0 m), inv_mul_eq_div, le_div_iff₀ hl0, ← pow_succ]
    exact pow_le_pow_right₀ hl hm
  have hXm : X ^ m ≤ Cr ^ m * r ^ (0.06 * δ) := by
    refine (pow_le_pow_left₀ hX0 hX m).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hN (pow_nonneg hCr.le _)
  have hden' : den ≤ Cden * (Cr ^ m * r ^ (0.06 * δ)) * l⁻¹ * dν ^ 2 := by
    refine hdenle.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hXm hCden.le) hlm
      (div_nonneg (sq_nonneg _) (pow_nonneg hl0.le _))
      (mul_nonneg hCden.le (mul_nonneg (pow_nonneg hCr.le _) (Real.rpow_nonneg hr.le _)))
  have hK : 0 < Cden * Cr ^ m := mul_pos hCden (pow_pos hCr m)
  have hkey : c / (Cden * Cr ^ m) * r ^ (1.92 * δ) * den ≤ c * u ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hden'
      (mul_nonneg (div_nonneg hc.le hK.le) (Real.rpow_nonneg hr.le _))).trans_eq ?_
    rw [hu]
    have h1 : Cden ≠ 0 := hCden.ne'
    have h2 : Cr ^ m ≠ 0 := pow_ne_zero _ hCr.ne'
    field_simp
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden]
  exact hkey

/-- The union over `T^{3d}` families (Section 11). -/
private theorem eventually_union_arith (K : DimensionalConstants d) {α : ℝ} (hd : 3 ≤ d)
    (hα : 1 < α) {c : ℝ} (hc : 0 < c) :
    ∃ mbar : ℕ, ∀ S : ScaleParameters K α, mbar ≤ S.mBase → ∀ n : ℕ,
      S.r (n + 1) ^ (3 * d) *
          (2 * 3 ^ d * Real.exp (-(c * S.r n ^ (1.92 * K.delta1 α)))) ≤
        Real.exp (-(c / 2 * S.r n ^ (1.9 * K.delta1 α))) := by
  have hδ := delta1_pos K hd hα
  let B := Real.log (2 * 3 ^ d) + 6 * d / K.delta1 α
  obtain ⟨M, hM⟩ := ScaleParameters.eventually_const_le_r_rpow K hα (2 * B / c)
    (show 0 < 0.92 * K.delta1 α from mul_pos (by norm_num) hδ)
  refine ⟨max 40 M, fun S hS n => ?_⟩
  have h40 : 40 ≤ S.mBase := (le_max_left _ _).trans hS
  have hMS := hM S ((le_max_right _ _).trans hS) n
  have hr : 0 < S.r n := by unfold ScaleParameters.r; positivity
  have hr1 : 1 ≤ S.r n := by
    unfold ScaleParameters.r
    exact one_le_pow₀ (by norm_num)
  have hT : 0 < S.r (n + 1) := by unfold ScaleParameters.r; positivity
  have hTr : S.r (n + 1) ≤ S.r n ^ 2 := by
    unfold ScaleParameters.r
    rw [← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have h := (stage_facts K hd S h40 n).2.1
    rw [mul_comm]
    exact_mod_cast h
  have hlogT : Real.log (S.r (n + 1)) ≤
      2 * (S.r n ^ K.delta1 α / K.delta1 α) := by
    have h := Real.log_le_log hT hTr
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hr.le hδ) two_pos.le)
  have hrδ : 1 ≤ S.r n ^ K.delta1 α := Real.one_le_rpow hr1 hδ.le
  have hB1 : 0 ≤ Real.log (2 * 3 ^ d) := by
    refine Real.log_nonneg ?_
    have h : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    linarith only [h]
  have hlogs : Real.log (2 * 3 ^ d) + (3 * d : ℕ) * Real.log (S.r (n + 1)) ≤
      c / 2 * S.r n ^ (1.92 * K.delta1 α) := by
    have h₁ : ((3 * d : ℕ) : ℝ) * Real.log (S.r (n + 1)) ≤
        6 * d / K.delta1 α * S.r n ^ K.delta1 α := by
      refine (mul_le_mul_of_nonneg_left hlogT (Nat.cast_nonneg _)).trans_eq ?_
      push_cast
      ring
    have h₂ : Real.log (2 * 3 ^ d) ≤
        Real.log (2 * 3 ^ d) * S.r n ^ K.delta1 α := le_mul_of_one_le_right hB1 hrδ
    have h₃ : B * S.r n ^ K.delta1 α ≤
        c / 2 * S.r n ^ (0.92 * K.delta1 α) * S.r n ^ K.delta1 α := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
      rw [div_le_iff₀ hc] at hMS
      linarith only [hMS]
    have h₄ : S.r n ^ (0.92 * K.delta1 α) * S.r n ^ K.delta1 α =
        S.r n ^ (1.92 * K.delta1 α) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    have h₅ : B * S.r n ^ K.delta1 α =
        Real.log (2 * 3 ^ d) * S.r n ^ K.delta1 α +
          6 * d / K.delta1 α * S.r n ^ K.delta1 α := add_mul _ _ _
    rw [mul_assoc, h₄] at h₃
    linarith only [h₁, h₂, h₃, h₅]
  have hpow : S.r n ^ (1.9 * K.delta1 α) ≤ S.r n ^ (1.92 * K.delta1 α) :=
    Real.rpow_le_rpow_of_exponent_le hr1
      (mul_le_mul_of_nonneg_right (by norm_num) hδ.le)
  have h23 : (0 : ℝ) < 2 * 3 ^ d := by positivity
  have he : S.r (n + 1) ^ (3 * d) *
        (2 * 3 ^ d * Real.exp (-(c * S.r n ^ (1.92 * K.delta1 α)))) =
      Real.exp (Real.log (2 * 3 ^ d) + (3 * d : ℕ) * Real.log (S.r (n + 1)) +
        -(c * S.r n ^ (1.92 * K.delta1 α))) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log h23, Real.exp_nat_mul, Real.exp_log hT]
    ring
  rw [he]
  refine Real.exp_le_exp.mpr ?_
  have h := mul_le_mul_of_nonneg_left hpow (half_pos hc).le
  linarith only [hlogs, h]

/-- **The numeric step Section 11.** For at most `T^{3d}` quantities `Z w`, each identically
zero or with a Gaussian tail whose denominator is at most
`C (D_ν/s)^d l^{2-d} d_ν²`, the probability that some `|Z w|` exceeds
`r^{0.99 δ₁} l^{-1/2} d_ν` is at most `exp(-c₁ r^{1.9 δ₁})` at a large base scale. -/
theorem substep_union_tail (hd : 3 ≤ d) (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α)
    {c Cden C₁ : ℝ} (hc : 0 < c) (hCden : 0 < Cden) (hC₁ : 0 ≤ C₁) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ mbar : ℕ, ∀ p : ConstructionParams d, p.K = K → p.α = α →
      mbar ≤ p.S.mBase → ∀ (n ν : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        {ι : Type*} (F : Finset ι), (F.card : ℝ) ≤ p.S.r (n + 1) ^ (3 * d) →
      ∀ (Z : ι → Ω → ℝ) (den : ι → ℝ),
        (∀ w ∈ F, (∀ ω, Z w ω = 0) ∨
          (0 < den w ∧
            den w ≤ Cden * (updateRange p C₁ n ν / substepScale p n ν) ^ d *
              (substepRatio p n ν ^ 2 / substepRatio p n ν ^ d) *
              substepD p n ν ^ 2 ∧
            P {ω | p.S.r n ^ (0.99 * p.K.delta1 p.α) *
                  substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν < |Z w ω|} ≤
              ENNReal.ofReal (2 * 3 ^ d * Real.exp
                (-(c * (p.S.r n ^ (0.99 * p.K.delta1 p.α) *
                  substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν) ^ 2) /
                    den w)))) →
        P (⋃ w ∈ F, {ω | p.S.r n ^ (0.99 * p.K.delta1 p.α) *
              substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν < |Z w ω|}) ≤
          ENNReal.ofReal (Real.exp (-(c₁ * p.S.r n ^ (1.9 * p.K.delta1 p.α)))) := by
  let Cr := max 65 (6 * C₁ + 3)
  have hCr : 0 < Cr := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc' : 0 < c / (Cden * Cr ^ d) := div_pos hc (mul_pos hCden (pow_pos hCr d))
  refine ⟨c / (Cden * Cr ^ d) / 2, half_pos hc', ?_⟩
  obtain ⟨M, hM⟩ := eventually_capN_pow_le K hd hα
  obtain ⟨N, hN⟩ := eventually_union_arith K hd hα hc'
  obtain ⟨Q, hQ⟩ := ScaleParameters.eventually_substep_scales K hd hα
  refine ⟨max M (max N Q), fun p hK hpα hS n ν Ω _ P ι F hF Z den hZ => ?_⟩
  subst hK hpα
  have hMS := hM p.S ((le_max_left _ _).trans hS) n
  have hrest := (le_max_right _ _).trans hS
  have hNS := hN p.S ((le_max_left _ _).trans hrest) n
  have hl : 1 ≤ substepRatio p n ν := by
    have h : 1000 ≤ substepScale p n (ν + 1) / substepScale p n ν :=
      ((hQ p.S ((le_max_right _ _).trans hrest) n).2 ν).1
    exact le_trans (by norm_num) h
  have hr := radius_pos p n
  let E := Real.exp
    (-(c / (Cden * Cr ^ d) * p.S.r n ^ (1.92 * p.K.delta1 p.α)))
  have hone : ∀ w ∈ F, P {ω | p.S.r n ^ (0.99 * p.K.delta1 p.α) *
        substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν < |Z w ω|} ≤
      ENNReal.ofReal (2 * 3 ^ d * E) := by
    intro w hw
    rcases hZ w hw with h0 | ⟨hden, hdenle, htail⟩
    · have hu : 0 ≤ p.S.r n ^ (0.99 * p.K.delta1 p.α) *
          substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
          (Real.rpow_nonneg (substepRatio_pos p n ν).le _)) (substepD_pos p n ν).le
      have h : {ω | p.S.r n ^ (0.99 * p.K.delta1 p.α) *
          substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν < |Z w ω|} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        rw [Set.mem_ofPred_eq, h0 ω, abs_zero] at hω
        exact not_lt_of_ge hu hω
      rw [h, measure_empty]
      exact zero_le
    · refine htail.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)))
      exact exponent_le hc hCden hCr hr hl hd
        (div_nonneg (le_trans (substepScale_pos p n ν).le
          (substepScale_le_updateRange p C₁ n ν)) (substepScale_pos p n ν).le)
        (updateRange_div_le p hd hC₁ n ν) hMS hden hdenle
  refine (measure_biUnion_finset_le F _).trans ((sum_le_sum hone).trans ?_)
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (mul_le_mul_of_nonneg_right hF
    (mul_nonneg (by positivity) (Real.exp_pos _).le)).trans hNS

end IsotropicDrift.UpdateConcentration

end
