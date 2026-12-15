/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Foundations.Scales.Basic
import IsotropicDrift.Foundations.Scales.Entrance
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Params.Absorption
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The scales used in the cover

The stage `N(R)` of `e.end.stage` (Section 15), and the scale inequalities of
Section 15 for a large base exponent and a large radius.
-/

@[expose] public section

open Real

namespace IsotropicDrift.Cover

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem cSharp_nonneg (K : DimensionalConstants d) {α : ℝ} (hα : 1 < α) :
    0 ≤ K.cSharp α := by
  have hτ := K.tau_pos hα
  have hRad : 0 ≤ cRad d := by
    unfold cRad
    positivity
  have h1 : (1 : ℝ) ≤ 30 * (2 * K.cShell + 4 * K.rSep + 4) := by
    linarith only [K.two_le_cShell, K.rSep_ge, hRad]
  unfold DimensionalConstants.cSharp
  exact div_nonneg (div_nonneg hτ.le (by positivity))
    (mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) h1))

theorem mShifted_eq_exponent (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]

theorem m_mono (S : ScaleParameters K α) : Monotone S.m := by
  intro i j hij
  simp only [ScaleParameters.m, mShifted_eq_exponent]
  exact (Scales.exponent_strictMono (K.tau_pos S.one_lt_alpha) S.one_le_mBase).monotone
    (Nat.add_le_add_right hij 2)

theorem base_le_m (S : ScaleParameters K α) (n : ℕ) : S.mBase + n ≤ S.m n := by
  rw [ScaleParameters.m, mShifted_eq_exponent]
  have h := Scales.base_add_le_exponent (K.tau_pos S.one_lt_alpha) S.one_le_mBase (n + 2)
  omega

theorem one_le_r (S : ScaleParameters K α) (n : ℕ) : 1 ≤ S.r n :=
  one_le_pow₀ (by norm_num)

theorem r_pos (S : ScaleParameters K α) (n : ℕ) : 0 < S.r n :=
  zero_lt_one.trans_le (one_le_r S n)

theorem r_mono (S : ScaleParameters K α) : Monotone S.r :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num) (m_mono S h)

private theorem natCast_le_r (S : ScaleParameters K α) (n : ℕ) : (n : ℝ) ≤ S.r n := by
  have h1 : n ≤ S.m n := le_trans (Nat.le_add_left _ _) (base_le_m S n)
  have h2 : n ≤ 3 ^ S.m n := h1.trans (Nat.lt_pow_self (by norm_num)).le
  unfold ScaleParameters.r
  exact_mod_cast h2

/-- `N(R) = max{n : r_n ≤ R^{1-τ/4}}`, zero if the set is empty (`e.end.stage`,
Section 15). -/
noncomputable def stageOf (S : ScaleParameters K α) (R : ℝ) : ℕ :=
  sSup {n : ℕ | S.r n ≤ R ^ (1 - K.tau α / 4)}

private theorem bddAbove_stageSet (S : ScaleParameters K α) (x : ℝ) :
    BddAbove {n : ℕ | S.r n ≤ x} := by
  refine ⟨⌈x⌉₊, fun n hn => ?_⟩
  have h : (n : ℝ) ≤ ⌈x⌉₊ := (natCast_le_r S n).trans (hn.trans (Nat.le_ceil x))
  exact_mod_cast h

theorem le_stageOf (S : ScaleParameters K α) {R : ℝ} {n : ℕ}
    (h : S.r n ≤ R ^ (1 - K.tau α / 4)) : n ≤ stageOf S R :=
  le_csSup (bddAbove_stageSet S _) h

theorem r_stageOf_le (S : ScaleParameters K α) {R : ℝ} {n : ℕ}
    (h : S.r n ≤ R ^ (1 - K.tau α / 4)) : S.r (stageOf S R) ≤ R ^ (1 - K.tau α / 4) :=
  Nat.sSup_mem (s := {n : ℕ | S.r n ≤ R ^ (1 - K.tau α / 4)}) ⟨n, h⟩ (bddAbove_stageSet S _)

theorem lt_r_succ_stageOf (S : ScaleParameters K α) (R : ℝ) :
    R ^ (1 - K.tau α / 4) < S.r (stageOf S R + 1) := by
  by_contra! h
  have := le_stageOf S h
  omega

theorem stageOf_three_pow (S : ScaleParameters K α) (m : ℕ) :
    stageOf S ((3 : ℝ) ^ m) = S.stage m := by
  unfold stageOf ScaleParameters.stage
  congr 1
  ext n
  have h : ((3 : ℝ) ^ m) ^ (1 - K.tau α / 4) = (3 : ℝ) ^ ((1 - K.tau α / 4) * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
  have h' : S.r n = (3 : ℝ) ^ (S.m n : ℝ) := by
    rw [Real.rpow_natCast]
    rfl
  change S.r n ≤ ((3 : ℝ) ^ m) ^ (1 - K.tau α / 4) ↔
    (S.m n : ℝ) ≤ (1 - K.tau α / 4) * m
  rw [h, h', Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)]

/-- The inequalities between the scales that hold for a large base exponent
(Section 15; `l.entrance`(a), Appendix A). -/
structure LargeBase (E : Construction.ExtraConstants d) (S : ScaleParameters K α) : Prop where
  forty : 40 ≤ S.mBase
  sixty : ∀ n, 60 ≤ S.r n ^ (K.tau α / 2)
  three : ∀ n, 3 ≤ S.r n ^ (K.tau α / 8)
  ratio : ∀ n, S.r n ^ (K.tau α / 2) ≤ S.bigL n
  growth_lower : ∀ n, S.r n ^ (1 + K.tau α / 2) ≤ S.r (n + 1)
  growth_upper : ∀ n, S.r (n + 1) ≤ 3 * S.r n ^ (1 + K.tau α / 2)
  exponent : ∀ n j, j ≤ n → n ≤ j + 8 → (S.m (n + 1) : ℝ) < 1.33 * S.m j
  depth : ∀ n, E.cDepth ^ (n + 1) ≤ S.r n ^ (K.delta1 α / 10)
  cluster : ∀ h, 262 * Real.sqrt d * (S.capN (h + 8) : ℝ) * S.r h ≤ S.r (h + 1)

theorem exists_largeBase (hd : 3 ≤ d) (K : DimensionalConstants d)
    (E : Construction.ExtraConstants d) (α : ℝ) (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase → LargeBase E S := by
  have hτ : 0 < K.tau α := K.tau_pos hα
  have hτmax : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  have hδ : 0 < K.delta1 α := by
    rw [K.delta1_eq]
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    exact div_pos hτ (mul_pos (by norm_num) hd')
  set C₀ : ℝ := 262 * Real.sqrt d * (1.33 * K.cSharp α + 1) with hC₀
  obtain ⟨M1, H1⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 60 (half_pos hτ)
  obtain ⟨M2, H2⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 3
    (div_pos hτ (by norm_num : (0 : ℝ) < 8))
  obtain ⟨M3, H3⟩ := ScaleParameters.eventually_stage_pow_le_r_rpow K hα E.cDepth
    (div_pos hδ (by norm_num : (0 : ℝ) < 10))
  obtain ⟨M4, H4⟩ := ScaleParameters.eventually_const_le_r_rpow K hα C₀
    (div_pos hτ (by norm_num : (0 : ℝ) < 4))
  obtain ⟨M5, H5⟩ := ScaleParameters.eventually_m_rpow_le_r_rpow K hα 1
    (div_pos hτ (by norm_num : (0 : ℝ) < 4))
  refine ⟨max 40 (max M1 (max M2 (max M3 (max M4 M5)))), fun S hS => ?_⟩
  simp only [max_le_iff] at hS
  obtain ⟨h40, h1, h2, h3, h4, h5⟩ := hS
  have heq (n : ℕ) : S.r n = Scales.radius (K.tau α) S.mBase (n + 2) := by
    rw [ScaleParameters.r, ScaleParameters.m, Scales.radius, mShifted_eq_exponent]
  have hm (n : ℕ) : S.m n = Scales.exponent (K.tau α) S.mBase (n + 2) := by
    rw [ScaleParameters.m, mShifted_eq_exponent]
  have hent := Scales.entrance_a (τ := K.tau α) (m₀ := S.mBase) hτ hτmax h40
  have hratio (n : ℕ) : S.r n ^ (K.tau α / 2) ≤ S.bigL n := by
    have h := (hent.1 (n + 2)).1
    have hL : S.bigL n = Scales.scaleRatio (K.tau α) S.mBase (n + 2) := by
      have hle : Scales.exponent (K.tau α) S.mBase (n + 2) ≤
          Scales.exponent (K.tau α) S.mBase (n + 2 + 1) :=
        (Scales.exponent_strictMono hτ S.one_le_mBase).monotone (Nat.le_succ _)
      rw [ScaleParameters.bigL, heq, heq, Scales.radius, Scales.radius, Scales.scaleRatio,
        show n + 1 + 2 = n + 2 + 1 by omega, div_eq_mul_inv]
      exact (pow_sub₀ (3 : ℝ) (by norm_num) hle).symm
    rwa [hL, heq]
  have hexp (n j : ℕ) (hj : j ≤ n) (hn : n ≤ j + 8) :
      (S.m (n + 1) : ℝ) < 1.33 * S.m j := by
    have h := hent.2.2 (n + 2) (j + 2) (by omega) (by omega)
    rwa [hm, hm, show n + 1 + 2 = n + 2 + 1 by omega]
  refine ⟨h40, H1 S h1, H2 S h2, hratio, fun n => ?_, fun n => ?_, hexp, H3 S h3, fun h => ?_⟩
  · have hr := r_pos S n
    have h := mul_le_mul_of_nonneg_right (hratio n) hr.le
    rw [ScaleParameters.bigL, div_mul_cancel₀ _ hr.ne'] at h
    rwa [add_comm, Real.rpow_add hr, Real.rpow_one]
  · have h := Scales.radius_growth (m₀ := S.mBase) hτ.le (n + 2)
    rw [heq, heq, show n + 1 + 2 = n + 2 + 1 by omega]
    exact h
  · have hr := r_pos S h
    have hcs : 0 ≤ K.cSharp α := cSharp_nonneg K hα
    have hmh : (1 : ℝ) ≤ S.m h := by
      have : 1 ≤ S.m h := by
        have := base_le_m S h
        have := S.one_le_mBase
        omega
      exact_mod_cast this
    have hcap : (S.capN (h + 8) : ℝ) ≤ (1.33 * K.cSharp α + 1) * S.m h := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ K.cSharp α * (S.m (h + 8 + 1) : ℝ) from
        mul_nonneg hcs (Nat.cast_nonneg _))
      have he := (hexp (h + 8) h (by omega) le_rfl).le
      have h2 := mul_le_mul_of_nonneg_left he hcs
      unfold ScaleParameters.capN
      calc
        _ ≤ K.cSharp α * (S.m (h + 8 + 1) : ℝ) + 1 := hc.le
        _ ≤ K.cSharp α * (1.33 * S.m h) + S.m h := add_le_add h2 hmh
        _ = _ := by ring
    have hmr : (S.m h : ℝ) ≤ S.r h ^ (K.tau α / 4) := by
      have h := H5 S h5 h
      rwa [Real.rpow_one] at h
    have hmain : 262 * Real.sqrt d * (S.capN (h + 8) : ℝ) ≤ S.r h ^ (K.tau α / 2) := by
      calc
        _ ≤ 262 * Real.sqrt d * ((1.33 * K.cSharp α + 1) * S.m h) :=
          mul_le_mul_of_nonneg_left hcap (by positivity)
        _ = C₀ * S.m h := by rw [hC₀]; ring
        _ ≤ S.r h ^ (K.tau α / 4) * S.r h ^ (K.tau α / 4) :=
          mul_le_mul (H4 S h4 h) hmr (Nat.cast_nonneg _) (Real.rpow_nonneg hr.le _)
        _ = _ := by
          rw [← Real.rpow_add hr]
          congr 1
          ring
    have h := mul_le_mul_of_nonneg_right (hmain.trans (hratio h)) hr.le
    rwa [ScaleParameters.bigL, div_mul_cancel₀ _ hr.ne'] at h

/-- The inequalities at a dyadic radius `D` (Section 15). -/
structure LargeRadius (S : ScaleParameters K α) (D : ℝ) : Prop where
  exp_le : Real.exp 1 ≤ D
  nine : 9 ≤ stageOf S (D / 2)
  low : S.r (stageOf S (D / 2)) ≤ (D / 2) ^ (1 - K.tau α / 4)
  high : S.r (stageOf S D) ≤ D ^ (1 - K.tau α / 4)
  mono : stageOf S (D / 2) ≤ stageOf S D
  step : stageOf S D ≤ stageOf S (D / 2) + 1
  levels : ∀ n, stageOf S (D / 2) - 8 ≤ n → Real.log D / (2 * Real.log 3) ≤ (S.m n : ℝ)
  gap : 10 ≤ D ^ (K.tau α / 8)

theorem exists_largeRadius {E : Construction.ExtraConstants d} {S : ScaleParameters K α}
    (hS : LargeBase E S) : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → LargeRadius S D := by
  have hτ : 0 < K.tau α := K.tau_pos S.one_lt_alpha
  have hτmax : K.tau α ≤ 1 / 128 := K.tau_bounds.1
  have hs : 0 ≤ 1 - K.tau α / 4 := by linarith only [hτmax]
  refine ⟨max (max (2 * S.r 9 ^ 2) ((10 : ℝ) ^ (8 / K.tau α))) 16, fun D hD => ?_⟩
  simp only [max_le_iff] at hD
  obtain ⟨⟨h9, h10⟩, h16⟩ := hD
  have h8 : (8 : ℝ) ≤ D := le_trans (by norm_num) h16
  have hD0 : 0 < D := by linarith only [h8]
  have hD1 : 1 ≤ D := by linarith only [h8]
  have hgap : 10 ≤ D ^ (K.tau α / 8) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h10
      (div_nonneg hτ.le (by norm_num : (0 : ℝ) ≤ 8))
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
      show 8 / K.tau α * (K.tau α / 8) = 1 by field_simp, Real.rpow_one] at h
  have hr9 : S.r 9 ≤ (D / 2) ^ (1 - K.tau α / 4) := by
    have h1 := one_le_r S 9
    have h2 : S.r 9 ^ (2 : ℕ) ≤ D / 2 := by linarith only [h9]
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h2 hs)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans h1)]
    refine le_trans (Real.rpow_one _).symm.le (Real.rpow_le_rpow_of_exponent_le h1 ?_)
    push_cast
    linarith only [hτmax]
  have hnine : 9 ≤ stageOf S (D / 2) := le_stageOf S hr9
  have hlow := r_stageOf_le S hr9
  have hhalf : (D / 2) ^ (1 - K.tau α / 4) ≤ D ^ (1 - K.tau α / 4) :=
    Real.rpow_le_rpow (by positivity) (by linarith only [hD0]) hs
  have hhigh := r_stageOf_le S (hr9.trans hhalf)
  have hmono : stageOf S (D / 2) ≤ stageOf S D := le_stageOf S (hlow.trans hhalf)
  have hstep : stageOf S D ≤ stageOf S (D / 2) + 1 := by
    by_contra! hlt
    set n := stageOf S (D / 2) with hn
    have h1 := lt_r_succ_stageOf S (D / 2)
    rw [← hn] at h1
    have h2 : S.r (n + 2) ≤ D ^ (1 - K.tau α / 4) :=
      (r_mono S (show n + 2 ≤ stageOf S D by omega)).trans hhigh
    have h3 := hS.growth_lower (n + 1)
    have h4 : D ≤ (D / 2) ^ (1 + K.tau α / 2) := by
      have h4' : (4 : ℝ) ≤ D ^ (K.tau α / 2) := by
        have h := pow_le_pow_left₀ (by norm_num) hgap 4
        rw [← Real.rpow_natCast (D ^ (K.tau α / 8)), ← Real.rpow_mul hD0.le] at h
        have heq : K.tau α / 8 * ((4 : ℕ) : ℝ) = K.tau α / 2 := by push_cast; ring
        rw [heq] at h
        exact le_trans (by norm_num) h
      have h2' : (2 : ℝ) ^ (1 + K.tau α / 2) ≤ 4 := by
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (show 1 + K.tau α / 2 ≤ 2 by linarith only [hτmax])).trans ?_
        rw [Real.rpow_two]
        norm_num
      rw [Real.div_rpow hD0.le (by norm_num), le_div_iff₀ (by positivity),
        Real.rpow_add hD0, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (h2'.trans h4') hD0.le
    have h5 : D ^ (1 - K.tau α / 4) < S.r (n + 2) := by
      calc
        D ^ (1 - K.tau α / 4) ≤ ((D / 2) ^ (1 + K.tau α / 2)) ^ (1 - K.tau α / 4) :=
          Real.rpow_le_rpow hD0.le h4 hs
        _ = ((D / 2) ^ (1 - K.tau α / 4)) ^ (1 + K.tau α / 2) := by
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
        _ < S.r (n + 1) ^ (1 + K.tau α / 2) :=
          Real.rpow_lt_rpow (by positivity) h1 (by positivity)
        _ ≤ _ := h3
    exact absurd h2 (not_le.mpr h5)
  refine ⟨?_, hnine, hlow, hhigh, hmono, hstep, fun n hn => ?_, hgap⟩
  · exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h8
  set N := stageOf S (D / 2) with hN
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 := lt_r_succ_stageOf S (D / 2)
  rw [← hN] at h1
  have h2 := Real.log_lt_log (Real.rpow_pos_of_pos (by positivity) _) h1
  rw [Real.log_rpow (by positivity), Real.log_div hD0.ne' (by norm_num),
    ScaleParameters.r, Real.log_pow] at h2
  have he := hS.exponent N (N - 8) (by omega) (by omega)
  have hmn : (S.m (N - 8) : ℝ) ≤ S.m n := by exact_mod_cast m_mono S hn
  have hlog8 : 4 * Real.log 2 ≤ Real.log D := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) h16
    rwa [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine le_trans ?_ hmn
  rw [div_le_iff₀ (by positivity)]
  have h4 : (0.99 : ℝ) * (Real.log D - Real.log 2) ≤
      (1 - K.tau α / 4) * (Real.log D - Real.log 2) :=
    mul_le_mul_of_nonneg_right (by linarith only [hτmax]) (by linarith only [hlog8, hlog2])
  have h5 := mul_lt_mul_of_pos_right he h3
  have h6 : (1 - K.tau α / 4) * (Real.log D - Real.log 2) <
      1.33 * (S.m (N - 8) : ℝ) * Real.log 3 := lt_trans h2 h5
  linarith only [h4, h6, hlog8, hlog2]

end IsotropicDrift.Cover

end
