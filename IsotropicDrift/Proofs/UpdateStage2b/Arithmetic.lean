/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The scale arithmetic of the local errors (Section 11)

The four `L²` bounds of `LocalBounds.lean` in terms of `t = r^{-0.2τ}` and `N = S^{1-d/2}`.
Here `s` stands for `S^{1-d}`, `Sd` for `S^d` (so `s² Sd = N²`), and the scale facts used are
`H/S ≤ t²`, `N_{n+8} H/S ≤ t²`, `diam/H ≤ 24 t`, `b/H ≤ (15/2) t`, `κ' ≤ t ≤ 1`.
-/

@[expose] public section

namespace IsotropicDrift.UpdateStage2b

/-- The constant of the whole-component bound of `∇d + k`. -/
noncomputable def s2bKXw (d : ℕ) (Cπ Cπ1 Cx : ℝ) : ℝ :=
  4 * (4 ^ d * Cπ ^ 2 * (3 / 2 * Real.sqrt d) + Cx ^ 2) * 12 ^ d +
    4 * 4 ^ d * 576 * Cπ1 ^ 2 * 12 ^ d +
    8 * 4 ^ d * (d * Cπ1 ^ 2 * ((7 / 4) ^ d + (3 / 2) ^ d * 576)) * 12 ^ d

/-- The constant of the strip bound of `∇d + k`. -/
noncomputable def s2bKXs (d : ℕ) (Cπ Cπ1 Cx Cv : ℝ) : ℝ :=
  4 * ((1 + 2 ^ d * Cπ) ^ 2 + Cx ^ 2) * Cv + 4 * 4 ^ d * Cπ ^ 2 * Cv +
    8 * 4 ^ d * (d * Cπ1 ^ 2 * ((7 / 4) ^ d + (3 / 2) ^ d * 576)) * Cv

/-- The constant `k₂` with `|k| ≤ k₂ C_F (H/S) S^{1-d}` on whole components. -/
noncomputable def s2bKk (d : ℕ) (Cπ : ℝ) : ℝ :=
  17 * (2 ^ d * Cπ * (d * (Real.sqrt d * (3 / 2)))) + 25.6 * d * (15 / 2)

theorem s2bKXw_nonneg (d : ℕ) (Cπ Cπ1 Cx : ℝ) : 0 ≤ s2bKXw d Cπ Cπ1 Cx := by
  unfold s2bKXw
  positivity

theorem s2bKXs_nonneg (d : ℕ) (Cπ Cπ1 Cx : ℝ) {Cv : ℝ} (h : 0 ≤ Cv) :
    0 ≤ s2bKXs d Cπ Cπ1 Cx Cv := by
  unfold s2bKXs
  positivity

variable {d : ℕ} {CF CE Cπ Cπ1 Cx Cv H S s Sd N t b diam κ' volU volS NN : ℝ}

private theorem s2b_c3_term (hH : 0 < H) (hκ : 0 ≤ κ') (hκt : κ' ≤ t) (hb0 : 0 ≤ b)
    (hb : b ≤ 15 / 2 * t * H) :
    (Real.sqrt d * (Cπ1 / H)) ^ 2 *
        ((7 / 4 : ℝ) ^ d * κ' ^ 2 * H ^ 2 + (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2) ≤
      d * Cπ1 ^ 2 * ((7 / 4) ^ d + (3 / 2) ^ d * 576) * t ^ 2 := by
  have h1 : κ' ^ 2 * H ^ 2 ≤ t ^ 2 * H ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ hκt 2) (sq_nonneg H)
  have h2 : (3.2 * b) ^ 2 ≤ 576 * (t ^ 2 * H ^ 2) := by
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3.2 * b)
      (show 3.2 * b ≤ 24 * (t * H) by linarith only [hb]) 2
    exact h.trans_eq (by ring)
  have h3 : (7 / 4 : ℝ) ^ d * κ' ^ 2 * H ^ 2 + (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2 ≤
      ((7 / 4) ^ d + (3 / 2) ^ d * 576) * (t ^ 2 * H ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (7 / 4) ^ d)
    have a2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (3 / 2) ^ d)
    rw [mul_assoc]
    linarith only [a1, a2]
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  field_simp

/-- **The whole-component bound** of `∇d + k`. -/
theorem s2b_arith_Xw (hCE : 0 ≤ CE) (hCπ1 : 0 ≤ Cπ1) (hH : 0 < H)
    (hHS : H / S ≤ t ^ 2) (hN : s ^ 2 * Sd = N ^ 2)
    (hdiam : 0 ≤ diam) (hdiamt : diam ≤ 24 * t * H) (hb0 : 0 ≤ b) (hb : b ≤ 15 / 2 * t * H)
    (hκ : 0 ≤ κ') (hκt : κ' ≤ t) (hvol : volU ≤ 12 ^ d * Sd) {L : ℝ}
    (hL : L ^ 2 = CF ^ 2 * (s ^ 2 / S)) :
    4 * ((2 ^ d * Cπ * (L * Real.sqrt (Real.sqrt d * (1.5 * H)))) ^ 2 + (Cx * CF * t * s) ^ 2) *
          volU +
        4 * (2 ^ d * (Cπ1 / H * diam) ^ 2 * (CE ^ 2 * (2 ^ d * (CF * s) ^ 2 * volU))) +
        4 * (2 ^ d * (Real.sqrt d * (Cπ1 / H)) ^ 2 *
          (2 * ((7 / 4 : ℝ) ^ d * κ' ^ 2 * H ^ 2 + (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2) *
            (2 ^ d * (CF * s) ^ 2 * volU))) ≤
      s2bKXw d Cπ Cπ1 Cx * (CF * (1 + CE) * t * N) ^ 2 := by
  have h4 : (2 : ℝ) ^ d * 2 ^ d = 4 ^ d := by
    rw [← mul_pow]
    norm_num
  have hP : (CF * s) ^ 2 * volU ≤ 12 ^ d * (CF * N) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hvol (sq_nonneg _)).trans_eq ?_
    rw [mul_pow, mul_pow, ← hN]
    ring
  have hP0 : 0 ≤ 12 ^ d * (CF * N) ^ 2 := by positivity
  set P := (CF * N) ^ 2 with hPdef
  -- first term
  have hsq : (L * Real.sqrt (Real.sqrt d * (1.5 * H))) ^ 2 ≤
      3 / 2 * Real.sqrt d * ((CF * s) ^ 2 * t ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hL]
    have e : CF ^ 2 * (s ^ 2 / S) * (Real.sqrt d * (1.5 * H)) =
        3 / 2 * Real.sqrt d * ((CF * s) ^ 2 * (H / S)) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHS (sq_nonneg _))
      (by positivity)
  have h1 : 4 * ((2 ^ d * Cπ * (L * Real.sqrt (Real.sqrt d * (1.5 * H)))) ^ 2 +
        (Cx * CF * t * s) ^ 2) * volU ≤
      4 * (4 ^ d * Cπ ^ 2 * (3 / 2 * Real.sqrt d) + Cx ^ 2) * 12 ^ d * (t ^ 2 * P) := by
    have e1 : (2 ^ d * Cπ * (L * Real.sqrt (Real.sqrt d * (1.5 * H)))) ^ 2 =
        4 ^ d * Cπ ^ 2 * (L * Real.sqrt (Real.sqrt d * (1.5 * H))) ^ 2 := by
      rw [← h4]
      ring
    have e2 : (Cx * CF * t * s) ^ 2 = Cx ^ 2 * ((CF * s) ^ 2 * t ^ 2) := by ring
    have a := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 ^ d * Cπ ^ 2)
    have hsum : (2 ^ d * Cπ * (L * Real.sqrt (Real.sqrt d * (1.5 * H)))) ^ 2 +
        (Cx * CF * t * s) ^ 2 ≤
        (4 ^ d * Cπ ^ 2 * (3 / 2 * Real.sqrt d) + Cx ^ 2) * ((CF * s) ^ 2 * t ^ 2) := by
      rw [e1, e2]
      exact (add_le_add a le_rfl).trans_eq (by ring)
    have hvolU : (CF * s) ^ 2 * volU ≤ 12 ^ d * P := hP
    have hk : 0 ≤ 4 * (4 ^ d * Cπ ^ 2 * (3 / 2 * Real.sqrt d) + Cx ^ 2) * t ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hvolU hk
    by_cases hv : 0 ≤ volU
    · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) hv).trans
        ?_
      refine le_trans (le_of_eq (by ring)) (hm.trans_eq (by ring))
    · have hneg : 4 * ((2 ^ d * Cπ * (L * Real.sqrt (Real.sqrt d * (1.5 * H)))) ^ 2 +
          (Cx * CF * t * s) ^ 2) * volU ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hv)
      exact hneg.trans (by positivity)
  -- second term
  have hc2 : (Cπ1 / H * diam) ^ 2 ≤ 576 * Cπ1 ^ 2 * t ^ 2 := by
    have h : Cπ1 / H * diam ≤ 24 * Cπ1 * t := by
      have := mul_le_mul_of_nonneg_left hdiamt (div_nonneg hCπ1 hH.le)
      refine this.trans_eq ?_
      field_simp
    exact (pow_le_pow_left₀ (mul_nonneg (div_nonneg hCπ1 hH.le) hdiam) h 2).trans_eq (by ring)
  have h2 : 4 * (2 ^ d * (Cπ1 / H * diam) ^ 2 * (CE ^ 2 * (2 ^ d * (CF * s) ^ 2 * volU))) ≤
      4 * 4 ^ d * 576 * Cπ1 ^ 2 * 12 ^ d * (CE ^ 2 * (t ^ 2 * P)) := by
    have e : 4 * (2 ^ d * (Cπ1 / H * diam) ^ 2 * (CE ^ 2 * (2 ^ d * (CF * s) ^ 2 * volU))) =
        (4 * 4 ^ d * CE ^ 2) * ((Cπ1 / H * diam) ^ 2 * ((CF * s) ^ 2 * volU)) := by
      rw [← h4]
      ring
    rw [e]
    have hm : (Cπ1 / H * diam) ^ 2 * ((CF * s) ^ 2 * volU) ≤
        (576 * Cπ1 ^ 2 * t ^ 2) * (12 ^ d * P) :=
      (mul_le_mul_of_nonneg_left hP (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hc2 hP0)
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)
  -- third term
  have h3 : 4 * (2 ^ d * (Real.sqrt d * (Cπ1 / H)) ^ 2 *
        (2 * ((7 / 4 : ℝ) ^ d * κ' ^ 2 * H ^ 2 + (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2) *
          (2 ^ d * (CF * s) ^ 2 * volU))) ≤
      8 * 4 ^ d * (d * Cπ1 ^ 2 * ((7 / 4) ^ d + (3 / 2) ^ d * 576)) * 12 ^ d * (t ^ 2 * P) := by
    set W := (7 / 4 : ℝ) ^ d * κ' ^ 2 * H ^ 2 + (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2 with hW
    have e : 4 * (2 ^ d * (Real.sqrt d * (Cπ1 / H)) ^ 2 * (2 * W *
        (2 ^ d * (CF * s) ^ 2 * volU))) =
        (8 * 4 ^ d) * (((Real.sqrt d * (Cπ1 / H)) ^ 2 * W) * ((CF * s) ^ 2 * volU)) := by
      rw [← h4]
      ring
    rw [e]
    have hc := s2b_c3_term (d := d) (Cπ1 := Cπ1) hH hκ hκt hb0 hb
    rw [← hW] at hc
    have hm : ((Real.sqrt d * (Cπ1 / H)) ^ 2 * W) * ((CF * s) ^ 2 * volU) ≤
        (d * Cπ1 ^ 2 * ((7 / 4) ^ d + (3 / 2) ^ d * 576) * t ^ 2) * (12 ^ d * P) :=
      (mul_le_mul_of_nonneg_left hP (mul_nonneg (sq_nonneg _) (by positivity))).trans
        (mul_le_mul_of_nonneg_right hc hP0)
    exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)
  have h5 : t ^ 2 * P ≤ (1 + CE) ^ 2 * (t ^ 2 * P) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith only [hCE]))
  have h6 : CE ^ 2 * (t ^ 2 * P) ≤ (1 + CE) ^ 2 * (t ^ 2 * P) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCE (by linarith only) 2) (by positivity)
  have efin : (CF * (1 + CE) * t * N) ^ 2 = (1 + CE) ^ 2 * (t ^ 2 * P) := by
    rw [hPdef]
    ring
  rw [efin]
  unfold s2bKXw
  have a1 := h1.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  have a2 := h2.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
  have a3 := h3.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  refine (add_le_add (add_le_add a1 a2) a3).trans_eq ?_
  ring

/-- **The strip bound** of `∇d + k`. -/
theorem s2b_arith_Xs {n : ℕ} (hCE : 0 ≤ CE) (hCv : 0 ≤ Cv) (hH : 0 < H)
    (ht1 : t ≤ 1) (hNN : NN * H / S ≤ t ^ 2) (hN : s ^ 2 * Sd = N ^ 2)
    (hb0 : 0 ≤ b) (hb : b ≤ 15 / 2 * t * H) (hκ : 0 ≤ κ') (hκt : κ' ≤ t)
    (hv0 : 0 ≤ volS) (hvol : volS ≤ Cv * (NN * H / S) * Sd) :
    4 * (((1 + 2 ^ d * Cπ) * (CF * s)) ^ 2 + (Cx * CF * (1 + n) * s) ^ 2) * volS +
        4 * (2 ^ d * Cπ ^ 2 * (CE ^ 2 * (2 ^ d * (CF * s) ^ 2 * volS))) +
        4 * (2 ^ d * (Real.sqrt d * (Cπ1 / H)) ^ 2 *
          (2 * ((7 / 4 : ℝ) ^ d * κ' ^ 2 * H ^ 2 + (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2) *
            (2 ^ d * (CF * s) ^ 2 * volS))) ≤
      s2bKXs d Cπ Cπ1 Cx Cv * (CF * (1 + CE) * (1 + n) * t * N) ^ 2 := by
  have h4 : (2 : ℝ) ^ d * 2 ^ d = 4 ^ d := by
    rw [← mul_pow]
    norm_num
  have ht : 0 ≤ t := hκ.trans hκt
  have hP : (CF * s) ^ 2 * volS ≤ Cv * (t ^ 2 * (CF * N) ^ 2) := by
    refine (mul_le_mul_of_nonneg_left hvol (sq_nonneg _)).trans ?_
    have h : (NN * H / S) * (CF * N) ^ 2 ≤ t ^ 2 * (CF * N) ^ 2 :=
      mul_le_mul_of_nonneg_right hNN (sq_nonneg _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hCv)
    rw [mul_pow, mul_pow CF N, ← hN]
    ring
  set P := t ^ 2 * (CF * N) ^ 2 with hPdef
  have hP0 : 0 ≤ P := by positivity
  have hn1 : (1 : ℝ) ≤ 1 + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  set Q := (1 + CE) ^ 2 * (1 + (n : ℝ)) ^ 2 * P with hQ
  have hQ1 : P ≤ Q := by
    rw [hQ]
    refine le_mul_of_one_le_left hP0 ?_
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hCE]))
      (one_le_pow₀ hn1)
  have hQ2 : (1 + (n : ℝ)) ^ 2 * P ≤ Q := by
    rw [hQ, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith only [hCE]))
  have hQ3 : CE ^ 2 * P ≤ Q := by
    rw [hQ, mul_assoc]
    refine mul_le_mul (pow_le_pow_left₀ hCE (by linarith only) 2) ?_ hP0 (sq_nonneg _)
    exact le_mul_of_one_le_left hP0 (one_le_pow₀ hn1)
  have h1 : 4 * (((1 + 2 ^ d * Cπ) * (CF * s)) ^ 2 + (Cx * CF * (1 + n) * s) ^ 2) * volS ≤
      4 * ((1 + 2 ^ d * Cπ) ^ 2 + Cx ^ 2) * Cv * Q := by
    have hsum : ((1 + 2 ^ d * Cπ) * (CF * s)) ^ 2 + (Cx * CF * (1 + n) * s) ^ 2 ≤
        ((1 + 2 ^ d * Cπ) ^ 2 + Cx ^ 2) * ((1 + (n : ℝ)) ^ 2 * (CF * s) ^ 2) := by
      have a : ((1 + 2 ^ d * Cπ) * (CF * s)) ^ 2 ≤
          (1 + 2 ^ d * Cπ) ^ 2 * ((1 + (n : ℝ)) ^ 2 * (CF * s) ^ 2) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hn1)) (sq_nonneg _)
      exact (add_le_add a le_rfl).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) hv0).trans
      ?_
    have hm := mul_le_mul_of_nonneg_left hP (show 0 ≤ 4 * ((1 + 2 ^ d * Cπ) ^ 2 + Cx ^ 2) *
      (1 + (n : ℝ)) ^ 2 by positivity)
    refine le_trans (le_of_eq (by ring)) (hm.trans ?_)
    have h := mul_le_mul_of_nonneg_left hQ2 (show 0 ≤ 4 * ((1 + 2 ^ d * Cπ) ^ 2 + Cx ^ 2) * Cv by
      positivity)
    exact le_trans (le_of_eq (by ring)) h
  have h2 : 4 * (2 ^ d * Cπ ^ 2 * (CE ^ 2 * (2 ^ d * (CF * s) ^ 2 * volS))) ≤
      4 * 4 ^ d * Cπ ^ 2 * Cv * Q := by
    have e : 4 * (2 ^ d * Cπ ^ 2 * (CE ^ 2 * (2 ^ d * (CF * s) ^ 2 * volS))) =
        (4 * 4 ^ d * Cπ ^ 2 * CE ^ 2) * ((CF * s) ^ 2 * volS) := by
      rw [← h4]
      ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_left hQ3 (show 0 ≤ 4 * 4 ^ d * Cπ ^ 2 * Cv by positivity)
    exact le_trans (le_of_eq (by ring)) h
  have h3 : 4 * (2 ^ d * (Real.sqrt d * (Cπ1 / H)) ^ 2 *
        (2 * ((7 / 4 : ℝ) ^ d * κ' ^ 2 * H ^ 2 + (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2) *
          (2 ^ d * (CF * s) ^ 2 * volS))) ≤
      8 * 4 ^ d * (d * Cπ1 ^ 2 * ((7 / 4) ^ d + (3 / 2) ^ d * 576)) * Cv * Q := by
    set W := (7 / 4 : ℝ) ^ d * κ' ^ 2 * H ^ 2 + (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2 with hW
    have e : 4 * (2 ^ d * (Real.sqrt d * (Cπ1 / H)) ^ 2 * (2 * W *
        (2 ^ d * (CF * s) ^ 2 * volS))) =
        (8 * 4 ^ d) * (((Real.sqrt d * (Cπ1 / H)) ^ 2 * W) * ((CF * s) ^ 2 * volS)) := by
      rw [← h4]
      ring
    rw [e]
    have hc := s2b_c3_term (d := d) (Cπ1 := Cπ1) hH hκ hκt hb0 hb
    rw [← hW] at hc
    have hc' : (Real.sqrt d * (Cπ1 / H)) ^ 2 * W ≤
        d * Cπ1 ^ 2 * ((7 / 4) ^ d + (3 / 2) ^ d * 576) :=
      hc.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht ht1))
    have hm : ((Real.sqrt d * (Cπ1 / H)) ^ 2 * W) * ((CF * s) ^ 2 * volS) ≤
        (d * Cπ1 ^ 2 * ((7 / 4) ^ d + (3 / 2) ^ d * 576)) * (Cv * P) :=
      mul_le_mul hc' hP (mul_nonneg (sq_nonneg _) hv0) (by positivity)
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_left hQ1 (show 0 ≤ 8 * 4 ^ d *
      (d * Cπ1 ^ 2 * ((7 / 4) ^ d + (3 / 2) ^ d * 576)) * Cv by positivity)
    exact le_trans (le_of_eq (by ring)) h
  have efin : (CF * (1 + CE) * (1 + n) * t * N) ^ 2 = Q := by
    rw [hQ, hPdef]
    ring
  rw [efin]
  unfold s2bKXs
  refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
  ring

/-- **`‖k‖²` on whole components.** -/
theorem s2b_arith_Kw {k : ℝ} (hH : 0 < H) (hS : 0 < S) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hHS : H / S ≤ t ^ 2) (hSd : 0 ≤ Sd) (hN : s ^ 2 * Sd = N ^ 2)
    (hvol : volU ≤ 12 ^ d * Sd) (hk0 : 0 ≤ k)
    (hk : k ≤ s2bKk d Cπ * (CF * s * (H / S))) :
    volU * k ^ 2 ≤ s2bKk d Cπ ^ 2 * 12 ^ d * (CF * t * N) ^ 2 := by
  have hHS0 : 0 ≤ H / S := (div_pos hH hS).le
  have h1 : k ^ 2 ≤ s2bKk d Cπ ^ 2 * ((CF * s) ^ 2 * (H / S) ^ 2) :=
    (pow_le_pow_left₀ hk0 hk 2).trans_eq (by ring)
  have h2 : (H / S) ^ 2 ≤ t ^ 2 :=
    (pow_le_pow_left₀ hHS0 hHS 2).trans (by
      have h : (t ^ 2) ^ 2 ≤ t ^ 2 := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one ht ht1 (by norm_num)
      exact h)
  have h3 : k ^ 2 ≤ s2bKk d Cπ ^ 2 * ((CF * s) ^ 2 * t ^ 2) :=
    h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right hvol (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity) hSd)).trans_eq ?_
  rw [mul_pow (CF * t) N, ← hN]
  ring

/-- **`‖k‖²` on the strip.** -/
theorem s2b_arith_Ks {k : ℝ} (hCv : 0 ≤ Cv) (hSd : 0 ≤ Sd) (hN : s ^ 2 * Sd = N ^ 2)
    (hNN : NN * H / S ≤ t ^ 2) (hvol : volS ≤ Cv * (NN * H / S) * Sd) (hk0 : 0 ≤ k)
    (hk : k ≤ 68 * d * (CF * s)) :
    volS * k ^ 2 ≤ (68 * d) ^ 2 * Cv * (CF * t * N) ^ 2 := by
  have h1 : k ^ 2 ≤ (68 * d) ^ 2 * (CF * s) ^ 2 :=
    (pow_le_pow_left₀ hk0 hk 2).trans_eq (by ring)
  have h2 : volS ≤ Cv * t ^ 2 * Sd :=
    hvol.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNN hCv) hSd)
  refine (mul_le_mul h2 h1 (sq_nonneg _)
    (mul_nonneg (mul_nonneg hCv (sq_nonneg _)) hSd)).trans_eq ?_
  rw [mul_pow (CF * t) N, ← hN]
  ring

end IsotropicDrift.UpdateStage2b

end
