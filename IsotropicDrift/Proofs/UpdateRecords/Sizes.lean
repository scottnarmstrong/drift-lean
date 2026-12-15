/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.RepairBasics
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.ContractionStep.Stopping

/-!
# The size comparisons of the records (Section 11)

The protrusion of an omission, the protrusion of the incident holes, and the comparisons of
`A_h`, `b_h` with `T = r_{n+1}` and with the substep scales.
-/

public section

namespace IsotropicDrift.Construction.UpdateRecords

open IsotropicDrift.Construction

variable {d : ℕ}

section Protrusion

variable {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
  (h40 : 40 ≤ S.mBase) (hconst : ∀ n, 2400 * cRad d ≤ S.r n ^ (0.05 * K.tau α))
include h40 hconst

omit hconst in
private theorem radius_succ_le (n : ℕ) : S.r (n + 1) ≤ 3 * S.r n ^ (1 + K.tau α / 2) := by
  have hr := hierarchy_radius_pos S n
  rw [repair_radius_next]
  calc
    _ ≤ (3 * S.r n ^ (K.tau α / 2)) * S.r n :=
      mul_le_mul_of_nonneg_right (repair_entrance_ratio S h40 n).2 hr.le
    _ = _ := by
      rw [Real.rpow_add hr, Real.rpow_one]
      ring

omit h40 in
private theorem const_large (n : ℕ) : 4800 ≤ S.r n ^ (0.05 * K.tau α) :=
  (show (4800 : ℝ) ≤ 2400 * cRad d by linarith only [two_le_cRad d]).trans (hconst n)

omit hconst in
/-- `r_{n+1}^{a τ} ≤ 3 r_n^{b τ}` when `a (1 + τ/2) ≤ b` and `0 ≤ a ≤ 2`. -/
private theorem rpow_succ_le (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 2)
    (hab : a * (1 + K.tau α / 2) ≤ b) :
    S.r (n + 1) ^ (a * K.tau α) ≤ 3 * S.r n ^ (b * K.tau α) := by
  have ht := K.tau_pos S.one_lt_alpha
  have ht' := K.tau_bounds (α := α) |>.1
  have hr := hierarchy_radius_pos S n
  have h3 : (3 : ℝ) ^ (a * K.tau α) ≤ 3 := by
    calc
      _ ≤ (3 : ℝ) ^ (1 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h := mul_le_mul ha2 ht' ht.le (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [h]
      _ = _ := Real.rpow_one _
  calc
    _ ≤ (3 * S.r n ^ (1 + K.tau α / 2)) ^ (a * K.tau α) :=
      Real.rpow_le_rpow (hierarchy_radius_pos S _).le (radius_succ_le S h40 n)
        (mul_nonneg ha ht.le)
    _ = 3 ^ (a * K.tau α) * S.r n ^ ((1 + K.tau α / 2) * (a * K.tau α)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
    _ ≤ _ := by
      refine mul_le_mul h3 (Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S n) ?_)
        (Real.rpow_nonneg hr.le _) (by norm_num)
      have h := mul_le_mul_of_nonneg_right hab ht.le
      linarith only [h]

omit hconst in
/-- `r_{j+3}^{1 - 1.6τ} ≤ 66 r_j`. -/
private theorem three_steps (j : ℕ) :
    S.r (j + 3) ^ (1 - 1.6 * K.tau α) ≤ 66 * S.r j := by
  have ht := K.tau_pos S.one_lt_alpha
  have ht' := K.tau_bounds (α := α) |>.1
  let q : ℝ := 1 + K.tau α / 2
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith only [ht]
  have hq : q ≤ 1.004 := by dsimp only [q]; linarith only [ht']
  have hr := hierarchy_radius_pos S j
  have hlog (n : ℕ) : Real.log (S.r (n + 1)) ≤ Real.log 3 + q * Real.log (S.r n) := by
    have h := Real.log_le_log (hierarchy_radius_pos S (n + 1)) (radius_succ_le S h40 n)
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (hierarchy_radius_pos S n) _).ne',
      Real.log_rpow (hierarchy_radius_pos S n)] at h
  have h3 : Real.log (S.r (j + 3)) ≤
      Real.log 3 * (1 + q + q ^ 2) + q ^ 3 * Real.log (S.r j) := by
    have h₁ := hlog j
    have h₂ := hlog (j + 1)
    have h₃ := hlog (j + 2)
    have h₁' := mul_le_mul_of_nonneg_left h₁ hq0
    have h₂' := mul_le_mul_of_nonneg_left (h₂.trans (add_le_add_right h₁' _)) hq0
    have h := h₃.trans (add_le_add_right h₂' _)
    refine h.trans_eq ?_
    ring
  have hx : 0 ≤ Real.log (S.r j) := Real.log_nonneg (hierarchy_radius_one_le S j)
  have h3pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hfac : 0 ≤ 1 - 1.6 * K.tau α := by linarith only [ht']
  have hfac1 : 1 - 1.6 * K.tau α ≤ 1 := by linarith only [ht]
  have hexp : q ^ 3 * (1 - 1.6 * K.tau α) ≤ 1 := by
    have hq3 : q ^ 3 ≤ 1 + 1.6 * K.tau α := by
      have h2 : K.tau α ^ 2 ≤ K.tau α * (1 / 128) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left ht' ht.le
      have h3 : K.tau α ^ 3 ≤ K.tau α * (1 / 128) ^ 2 := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' 2) ht.le
      have e : q ^ 3 = 1 + 1.5 * K.tau α + 0.75 * K.tau α ^ 2 + 0.125 * K.tau α ^ 3 := by
        dsimp only [q]; ring
      rw [e]
      linarith only [h2, h3, ht]
    calc
      _ ≤ (1 + 1.6 * K.tau α) * (1 - 1.6 * K.tau α) := mul_le_mul_of_nonneg_right hq3 hfac
      _ = 1 - (1.6 * K.tau α) ^ 2 := by ring
      _ ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hconst3 : Real.log 3 * (1 + q + q ^ 2) ≤ Real.log 66 := by
    have hq2 : q ^ 2 ≤ 1.01 := (pow_le_pow_left₀ hq0 hq 2).trans (by norm_num)
    have hs : 1 + q + q ^ 2 ≤ 3.05 := by linarith only [hq, hq2]
    have h : Real.log 3 * 3.05 ≤ Real.log 66 := by
      have h27 : Real.log 27 ≤ Real.log 66 := Real.log_le_log (by norm_num) (by norm_num)
      have e27 : Real.log 27 = 3 * Real.log 3 := by
        rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]
        norm_num
      have h2 : Real.log 2 ≤ Real.log 66 - Real.log 27 := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        exact Real.log_le_log (by norm_num) (by norm_num)
      have h4 : Real.log 3 ≤ 2 * Real.log 2 := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 2 ^ 2)
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      linarith only [h27, e27, h2, h4, h3pos]
    exact (mul_le_mul_of_nonneg_left hs h3pos).trans h
  have hmain : Real.log (S.r (j + 3)) * (1 - 1.6 * K.tau α) ≤
      Real.log 66 + Real.log (S.r j) := by
    have h := mul_le_mul_of_nonneg_right h3 hfac
    have hA : Real.log 3 * (1 + q + q ^ 2) * (1 - 1.6 * K.tau α) ≤ Real.log 66 := by
      refine le_trans (mul_le_of_le_one_right (mul_nonneg h3pos ?_) hfac1) hconst3
      positivity
    have hB : q ^ 3 * (1 - 1.6 * K.tau α) * Real.log (S.r j) ≤ Real.log (S.r j) :=
      mul_le_of_le_one_left hx hexp
    have e : (Real.log 3 * (1 + q + q ^ 2) + q ^ 3 * Real.log (S.r j)) * (1 - 1.6 * K.tau α) =
        Real.log 3 * (1 + q + q ^ 2) * (1 - 1.6 * K.tau α) +
          q ^ 3 * (1 - 1.6 * K.tau α) * Real.log (S.r j) := by ring
    linarith only [h, e, hA, hB]
  have hr3 := hierarchy_radius_pos S (j + 3)
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hr3 _) (by positivity),
    Real.log_rpow hr3, Real.log_mul (by norm_num) hr.ne', mul_comm]
  exact hmain

/-- The omissions protrude by at most `.01 b_{n-4}`:
`12 C_rad r_{n-1}^{1-1.76τ} + 3.7 · 3 r_{n-2}^{-2.25τ} r_{n-1} ≤ .01 b_{n-4}`, `n = j + 4`. -/
theorem omission_protrusion (hd : 1 ≤ d) (j : ℕ) :
    12 * (cRad d * S.r (j + 3) ^ (1 - 1.76 * K.tau α)) +
        3.7 * (3 * (S.r (j + 2) ^ (-(2.25 * K.tau α)) * S.r (j + 3))) ≤
      0.01 * (66 * Real.sqrt d * S.r j) := by
  have ht := K.tau_pos S.one_lt_alpha
  have ht' := K.tau_bounds (α := α) |>.1
  have hr := hierarchy_radius_pos S (j + 3)
  have hr2 := hierarchy_radius_pos S (j + 2)
  let M := S.r (j + 3) ^ (1 - 1.6 * K.tau α)
  have hM : 0 ≤ M := Real.rpow_nonneg hr.le _
  -- the candidate radius term
  have h₁ : 2400 * cRad d * S.r (j + 3) ^ (1 - 1.76 * K.tau α) ≤ M := by
    have hc : 2400 * cRad d ≤ S.r (j + 3) ^ (0.16 * K.tau α) :=
      (hconst _).trans (Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S _)
        (by linarith only [ht]))
    refine (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hr.le _)).trans_eq ?_
    rw [← Real.rpow_add hr]
    dsimp only [M]
    congr 1
    ring
  -- the hole term
  have h₂ : 2220 * (S.r (j + 2) ^ (-(2.25 * K.tau α)) * S.r (j + 3)) ≤ M := by
    have hup : S.r (j + 3) ^ (1.6 * K.tau α) ≤ 3 * S.r (j + 2) ^ (1.65 * K.tau α) :=
      rpow_succ_le S h40 (j + 2) (by norm_num) (by norm_num) (by linarith only [ht'])
    have hlow : 6660 ≤ S.r (j + 2) ^ (0.6 * K.tau α) := by
      have h := const_large S hconst (j + 2)
      have h' : S.r (j + 2) ^ (0.05 * K.tau α) * S.r (j + 2) ^ (0.05 * K.tau α) ≤
          S.r (j + 2) ^ (0.6 * K.tau α) := by
        rw [← Real.rpow_add hr2]
        exact Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S _)
          (by linarith only [ht])
      exact (show (6660 : ℝ) ≤ 4800 * 4800 by norm_num).trans
        ((mul_le_mul h h (by norm_num) (Real.rpow_nonneg hr2.le _)).trans h')
    have hkey : 2220 * S.r (j + 3) ^ (1.6 * K.tau α) ≤ S.r (j + 2) ^ (2.25 * K.tau α) := by
      calc
        _ ≤ 2220 * (3 * S.r (j + 2) ^ (1.65 * K.tau α)) :=
          mul_le_mul_of_nonneg_left hup (by norm_num)
        _ = 6660 * S.r (j + 2) ^ (1.65 * K.tau α) := by ring
        _ ≤ S.r (j + 2) ^ (0.6 * K.tau α) * S.r (j + 2) ^ (1.65 * K.tau α) :=
          mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg hr2.le _)
        _ = _ := by
          rw [← Real.rpow_add hr2]; congr 1; ring
    have hsplit : S.r (j + 3) = S.r (j + 3) ^ (1.6 * K.tau α) * M := by
      dsimp only [M]
      rw [← Real.rpow_add hr, show 1.6 * K.tau α + (1 - 1.6 * K.tau α) = 1 by ring,
        Real.rpow_one]
    have hpos : 0 < S.r (j + 2) ^ (2.25 * K.tau α) := Real.rpow_pos_of_pos hr2 _
    rw [Real.rpow_neg hr2.le]
    calc
      _ = (S.r (j + 2) ^ (2.25 * K.tau α))⁻¹ * (2220 * S.r (j + 3) ^ (1.6 * K.tau α)) * M := by
        conv_lhs => rw [hsplit]
        rw [← hsplit]
        conv_lhs => arg 2; arg 2; rw [hsplit]
        ring
      _ ≤ (S.r (j + 2) ^ (2.25 * K.tau α))⁻¹ * S.r (j + 2) ^ (2.25 * K.tau α) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkey (inv_nonneg.mpr hpos.le)) hM
      _ = M := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
  have h₃ := three_steps S h40 j
  have hsd := sqrt_one_le hd
  have hrj : 0 ≤ S.r j := (hierarchy_radius_pos S j).le
  have h₄ : 66 * S.r j ≤ 66 * Real.sqrt d * S.r j := by
    rw [mul_right_comm]
    exact le_mul_of_one_le_right (mul_nonneg (by norm_num) hrj) hsd
  have hfin : M ≤ 66 * Real.sqrt d * S.r j := h₃.trans h₄
  linarith only [h₁, h₂, hfin, hM]

end Protrusion

/-- Incident holes: `2.86 · 3 r_{n-1}^{-2.25τ} r_n ≤ r_n^{1-τ}`. -/
theorem hole_protrusion_le {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α)
    (h40 : 40 ≤ S.mBase) (hconst : ∀ n, 2400 * cRad d ≤ S.r n ^ (0.05 * K.tau α)) (n : ℕ) :
    2.86 * (3 * (S.r (n - 1) ^ (-(2.25 * K.tau α)) * S.r n)) ≤ S.r n ^ (1 - K.tau α) := by
  have ht := K.tau_pos S.one_lt_alpha
  have ht' := K.tau_bounds (α := α) |>.1
  have hr := hierarchy_radius_pos S n
  have hR := hierarchy_radius_pos S (n - 1)
  have hstep : S.r n ^ (K.tau α) ≤ 3 * S.r (n - 1) ^ (1.01 * K.tau α) := by
    cases n with
    | zero =>
      have h : S.r 0 ^ (K.tau α) ≤ S.r 0 ^ (1.01 * K.tau α) :=
        Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S 0) (by linarith only [ht])
      exact h.trans (le_mul_of_one_le_left (Real.rpow_nonneg hR.le _) (by norm_num))
    | succ m =>
      have h := rpow_succ_le S h40 m (a := 1) (b := 1.01) (by norm_num) (by norm_num)
        (by linarith only [ht'])
      rwa [one_mul] at h
  have hlarge : 26 ≤ S.r (n - 1) ^ (1.24 * K.tau α) := by
    refine le_trans ?_ ((const_large S hconst (n - 1)).trans
      (Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S _) (by linarith only [ht])))
    norm_num
  have hkey : 8.58 * S.r n ^ (K.tau α) ≤ S.r (n - 1) ^ (2.25 * K.tau α) := by
    calc
      _ ≤ 8.58 * (3 * S.r (n - 1) ^ (1.01 * K.tau α)) :=
        mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ ≤ 26 * S.r (n - 1) ^ (1.01 * K.tau α) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hR.le _)
      _ ≤ S.r (n - 1) ^ (1.24 * K.tau α) * S.r (n - 1) ^ (1.01 * K.tau α) :=
        mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hR.le _)
      _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
  have hpos : 0 < S.r (n - 1) ^ (2.25 * K.tau α) := Real.rpow_pos_of_pos hR _
  have hsplit : S.r n = S.r n ^ (K.tau α) * S.r n ^ (1 - K.tau α) := by
    rw [← Real.rpow_add hr, show K.tau α + (1 - K.tau α) = 1 by ring, Real.rpow_one]
  rw [Real.rpow_neg hR.le]
  calc
    _ = (S.r (n - 1) ^ (2.25 * K.tau α))⁻¹ * (8.58 * S.r n ^ (K.tau α)) *
        S.r n ^ (1 - K.tau α) := by
      conv_lhs => arg 2; arg 2; arg 2; rw [hsplit]
      ring
    _ ≤ (S.r (n - 1) ^ (2.25 * K.tau α))⁻¹ * S.r (n - 1) ^ (2.25 * K.tau α) *
        S.r n ^ (1 - K.tau α) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey (inv_nonneg.mpr hpos.le))
        (Real.rpow_nonneg hr.le _)
    _ = _ := by rw [inv_mul_cancel₀ hpos.ne', one_mul]

section Cluster

variable (c : RepairCtx d) (hd : 3 ≤ d)
  (hcap : ∀ n, 2000 * Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) ≤
    c.p.S.r n ^ (c.p.K.tau c.p.α / (20 * d)))
include hd hcap

/-- `A_h + 3 b_h + 1/2 < T/2`, `3.2 A_h ≤ 2T` and `4 r_n ≤ T` for `h ≤ n`, `T = r_{n+1}`. -/
theorem cluster_sizes (h40 : 40 ≤ c.p.S.mBase) {h n : ℕ} (hh : h ≤ n) :
    c.aRad h + 3 * c.bRad h + 1 / 2 < c.p.S.r (n + 1) / 2 ∧
      3.2 * c.aRad h ≤ 2 * c.p.S.r (n + 1) ∧ 4 * c.p.S.r n ≤ c.p.S.r (n + 1) := by
  have hnext := cap_next c.p.S hd hcap h40 n
  have hs := sqrt_one_le (show 1 ≤ d by omega)
  have hr3 := three_le_r c.p.S h
  have hmono : c.p.S.r h ≤ c.p.S.r n := hierarchy_radius_mono c.p.S hh
  have hr3n := three_le_r c.p.S n
  have hN : (1 : ℝ) ≤ c.p.S.capN (n + 8) := by
    exact_mod_cast Nat.succ_le_of_lt (capN_pos hd c.p.S (n + 8))
  have hNh : (c.p.S.capN (h + 8) : ℝ) ≤ c.p.S.capN (n + 8) :=
    Nat.cast_le.mpr (capN_monotone c.p.S (by omega))
  let U := Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n
  have hsd : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have hSN : 1 ≤ Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) :=
    one_le_mul_of_one_le_of_one_le hs hN
  have hU : c.p.S.r n ≤ U := le_mul_of_one_le_left (by linarith only [hr3n]) hSN
  have hA : c.aRad h ≤ 262 * U := by
    unfold RepairCtx.aRad
    dsimp only [U]
    rw [show 262 * (Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n) =
      262 * Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hNh (by positivity)) hmono
      (by linarith only [hr3]) (by positivity)
  have hb : c.bRad h ≤ 66 * U := by
    unfold RepairCtx.bRad
    dsimp only [U]
    rw [show 66 * (Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) * c.p.S.r n) =
      66 * Real.sqrt d * ((c.p.S.capN (n + 8) : ℝ) * c.p.S.r n) by ring]
    exact mul_le_mul_of_nonneg_left (hmono.trans
      (le_mul_of_one_le_left (by linarith only [hr3n]) hN)) (by positivity)
  have hT : 2000 * U ≤ c.p.S.r (n + 1) := by
    refine le_trans (le_of_eq ?_) hnext
    dsimp only [U]
    ring
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hA, hb, hT, hU, hr3n]
  · linarith only [hA, hT, hU, hr3n]
  · linarith only [hT, hU, hr3n]

/-- `2.2 A_n ≤ S`, for every substep scale `S = s_{ν+1}`. -/
theorem base_le_substepScale (h40 : 40 ≤ c.p.S.mBase) (n ν : ℕ) :
    2.2 * c.aRad n ≤ substepScale c.p n (ν + 1) := by
  have hr := hierarchy_radius_pos c.p.S n
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let Δ := c.p.S.m (n + 1) - c.p.S.m n
  let k := Δ / nSub d
  have hsub : 0 < nSub d := by unfold nSub; omega
  have hk : k ≤ (ν + 1) * Δ / nSub d :=
    Nat.div_le_div_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos ν))
  have hΔ : Δ ≤ nSub d * (k + 1) := (Nat.lt_mul_div_succ Δ hsub).le
  have hmm : c.p.S.m n ≤ c.p.S.m (n + 1) := exponent_mono c.p.S (Nat.le_succ n)
  have hL : c.p.S.bigL n = (3 : ℝ) ^ Δ := by
    unfold ScaleParameters.bigL ScaleParameters.r
    rw [div_eq_mul_inv, ← pow_sub₀ (3 : ℝ) (by norm_num) hmm]
  have hlow : c.p.S.r n ^ (c.p.K.tau c.p.α / (20 * d)) ≤ 3 ^ (k + 1) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hr.le _)
      (repair_entrance_ratio c.p.S h40 n).1 (show (0 : ℝ) ≤ 1 / (10 * d) by positivity)
    rw [← Real.rpow_mul hr.le] at h
    have he : c.p.K.tau c.p.α / 2 * (1 / (10 * d)) = c.p.K.tau c.p.α / (20 * d) := by
      ring
    rw [he] at h
    refine h.trans ?_
    rw [hL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h' : (Δ : ℝ) ≤ (10 * d) * (k + 1 : ℕ) := by
      have : Δ ≤ 10 * d * (k + 1) := hΔ
      exact_mod_cast this
    rw [mul_one_div, div_le_iff₀ (by positivity), mul_comm ((k + 1 : ℕ) : ℝ)]
    exact h'
  have h₁ : 2000 * Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) ≤ 3 * 3 ^ k := by
    rw [← pow_succ']
    exact (hcap n).trans hlow
  have h₂ : (3 : ℝ) ^ k ≤ 3 ^ ((ν + 1) * Δ / nSub d) := pow_le_pow_right₀ (by norm_num) hk
  have h₃ : 2.2 * (262 * Real.sqrt d * (c.p.S.capN (n + 8) : ℝ)) ≤ 3 ^ k := by
    have h0 : 0 ≤ Real.sqrt d * (c.p.S.capN (n + 8) : ℝ) := by positivity
    linarith only [h₁, h0]
  have h := mul_le_mul_of_nonneg_left (h₃.trans h₂) hr.le
  unfold RepairCtx.aRad substepScale
  refine le_trans (le_of_eq ?_) h
  ring

end Cluster

end IsotropicDrift.Construction.UpdateRecords
