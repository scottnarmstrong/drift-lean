/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Nonlinear
public import IsotropicDrift.Construction.ScaleFormulas
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The reach arithmetic of the update (Section 11)

`T = r_{n+1}`. The substeps reach `8.1 Σ_ν s_ν ≤ 8.1 T (1 + 6 L_n^{-1/n_sub}) ≤ 8.19 T`, the
nonlinear step and the margins `170 r_n`, the mask `1300 √d N_{n+8} r_n ≤ .65 T`, and the good
events `30 r_n`: in total at most `9 T`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The last substep scale is `s_{n_sub} = r_{n+1}`. -/
theorem subLoc_substepScale_last (p : ConstructionParams d) (hd : 0 < d) (n : ℕ) :
    substepScale p n (nSub d) = p.S.r (n + 1) := by
  have hN : 0 < nSub d := by
    unfold nSub
    omega
  have hm : p.S.m n ≤ p.S.m (n + 1) := by
    have h := hierarchy_radius_mono p.S (Nat.le_succ n)
    unfold ScaleParameters.r at h
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp h
  unfold substepScale ScaleParameters.r
  rw [Nat.mul_div_cancel_left _ hN, ← pow_add, Nat.add_sub_cancel' hm]

/-- Consecutive substep scales grow at least by the factor `3^{⌊(m_{n+1}-m_n)/n_sub⌋}`. -/
theorem subLoc_substepScale_ratio (p : ConstructionParams d) (n j : ℕ) :
    substepScale p n j * 3 ^ ((p.S.m (n + 1) - p.S.m n) / nSub d) ≤
      substepScale p n (j + 1) := by
  unfold substepScale
  rw [mul_assoc, ← pow_add]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ?_) ?_
  · rw [Nat.add_mul, one_mul]
    exact Nat.div_add_div_le_add_div
  · unfold ScaleParameters.r
    positivity

/-- `Σ_{μ<j} s_{μ+1} ≤ s_j (1 + 2q)` if `s_j ≤ q s_{j+1}` with `q ≤ 1/2`. -/
theorem subLoc_geometric_sum {s : ℕ → ℝ} {q : ℝ} (hs : ∀ j, 0 ≤ s j) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 2) (hr : ∀ j, s j ≤ q * s (j + 1)) :
    ∀ j, ∑ μ ∈ Finset.range (j + 1), s (μ + 1) ≤ s (j + 1) * (1 + 2 * q) := by
  intro j
  induction j with
  | zero =>
    rw [Finset.sum_range_one]
    exact le_mul_of_one_le_right (hs 1) (by linarith only [hq0])
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h1 := mul_le_mul_of_nonneg_right (hr (j + 1)) (show 0 ≤ 1 + 2 * q by
      linarith only [hq0])
    have h2 : q * (1 + 2 * q) ≤ 2 * q := by
      have := mul_le_mul_of_nonneg_left (show 1 + 2 * q ≤ 2 by linarith only [hq]) hq0
      linarith only [this]
    have h3 := mul_le_mul_of_nonneg_right h2 (hs (j + 1 + 1))
    have e : q * s (j + 1 + 1) * (1 + 2 * q) = q * (1 + 2 * q) * s (j + 1 + 1) := by ring
    linarith only [ih, h1, h3, e]

namespace SubLocScales

variable {κ : KitConstants d} {p : ConstructionParams d} {kit : Kit d}
  (F : SubLocScales κ p kit) {n : ℕ} {st : State d}

include F

/-- **The reach of the substeps** (Section 11):
`8.1 Σ_{ν=1}^{n_sub} s_ν ≤ 8.1 T (1 + 6 L_n^{-1/n_sub})`, and also `≤ 8.19 T`. -/
theorem reach_substeps_le (hH : IsAdmissibleHierarchy p.S n st.labels) :
    subLocReach p n (nSub d) ≤
        8.1 * p.S.r (n + 1) * (1 + 6 * p.S.bigL n ^ (-(1 / (nSub d : ℝ)))) ∧
      subLocReach p n (nSub d) ≤ 8.19 * p.S.r (n + 1) := by
  have hd := F.dim
  have hN : 0 < nSub d := by
    unfold nSub
    omega
  set k := (p.S.m (n + 1) - p.S.m n) / nSub d with hk
  have hr := F.r_pos n
  have hT := F.r_pos (n + 1)
  have h3k : (1000 : ℝ) ≤ 3 ^ k := by
    have h := (F.substep_scale hH 0).2
    unfold substepScale at h
    rw [zero_add, one_mul, ← hk, mul_comm (p.S.r n)] at h
    exact le_of_mul_le_mul_right h hr
  set q : ℝ := ((3 : ℝ) ^ k)⁻¹ with hq
  have hq0 : 0 ≤ q := inv_nonneg.mpr (by positivity)
  have hqs : q ≤ 1 / 1000 := by
    rw [hq, one_div]
    exact inv_anti₀ (by norm_num) h3k
  have hsum : ∑ μ ∈ Finset.range (nSub d), substepScale p n (μ + 1) ≤
      p.S.r (n + 1) * (1 + 2 * q) := by
    obtain ⟨j, hj⟩ : ∃ j, nSub d = j + 1 := ⟨nSub d - 1, by omega⟩
    have h := subLoc_geometric_sum (s := substepScale p n) (q := q)
      (fun j => (subLoc_substepScale_pos p n j).le) hq0 (by linarith only [hqs])
      (fun j => by
        have h1 := subLoc_substepScale_ratio p n j
        rw [← hk] at h1
        rw [hq, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        exact h1) j
    rw [← hj, subLoc_substepScale_last p (by omega) n] at h
    exact h
  have hqL : q ≤ 3 * p.S.bigL n ^ (-(1 / (nSub d : ℝ))) := by
    have hm : p.S.m n ≤ p.S.m (n + 1) := by
      have h := hierarchy_radius_mono p.S (Nat.le_succ n)
      unfold ScaleParameters.r at h
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp h
    set D := p.S.m (n + 1) - p.S.m n with hD
    have hL : p.S.bigL n = (3 : ℝ) ^ (D : ℝ) := by
      unfold ScaleParameters.bigL ScaleParameters.r
      rw [Real.rpow_natCast, hD, pow_sub₀ _ (by norm_num) hm, div_eq_mul_inv]
    have hq' : q = (3 : ℝ) ^ (-(k : ℝ)) := by
      rw [hq, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hfloor : (D : ℝ) / (nSub d : ℝ) ≤ k + 1 := by
      rw [div_le_iff₀ (by exact_mod_cast hN)]
      have h := Nat.lt_div_mul_add (a := D) hN
      have h' : (D : ℝ) < k * nSub d + nSub d := by exact_mod_cast h
      linarith only [h']
    rw [hq', hL, ← Real.rpow_mul (by norm_num)]
    have e : (3 : ℝ) * 3 ^ ((D : ℝ) * -(1 / (nSub d : ℝ))) =
        3 ^ (1 + (D : ℝ) * -(1 / (nSub d : ℝ))) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have e' : (D : ℝ) * -(1 / (nSub d : ℝ)) = -((D : ℝ) / nSub d) := by ring
    linarith only [hfloor, e']
  unfold subLocReach
  constructor
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left ?_ hT.le))
      (by norm_num)
    linarith only [hqL]
  · have h := mul_le_mul_of_nonneg_left (show 1 + 2 * q ≤ 1.01 by linarith only [hqs]) hT.le
    linarith only [hsum, h, hT]

/-- The reach of the substeps is at least `8.1 T`. -/
theorem le_reach_substeps (n : ℕ) : 8.1 * p.S.r (n + 1) ≤ subLocReach p n (nSub d) := by
  have hd := F.dim
  have hN : 0 < nSub d := by
    unfold nSub
    omega
  obtain ⟨j, hj⟩ : ∃ j, nSub d = j + 1 := ⟨nSub d - 1, by omega⟩
  have h : substepScale p n (j + 1) ≤
      ∑ μ ∈ Finset.range (j + 1), substepScale p n (μ + 1) :=
    Finset.single_le_sum (f := fun μ => substepScale p n (μ + 1))
      (fun μ _ => (subLoc_substepScale_pos p n (μ + 1)).le) (Finset.self_mem_range_succ j)
  rw [← hj, subLoc_substepScale_last p (by omega) n] at h
  unfold subLocReach
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- **The total reach is at most `9 T`**: substeps, nonlinear step, mask and good events. -/
theorem total_reach_le (hH : IsAdmissibleHierarchy p.S n st.labels) :
    subLocReach p n (nSub d) + 170 * p.S.r n +
        1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n + 30 * p.S.r n ≤
      9 * p.S.r (n + 1) := by
  have h1 := (F.reach_substeps_le hH).2
  have h2 := UpdateRecords.cap_next p.S F.dim F.base.facts.cap F.base.facts.base n
  have h3 := F.base.ten_thousand_le n (lt_of_lt_of_le (by norm_num) F.dim)
  have hT := F.r_pos (n + 1)
  have e : 1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n =
      0.65 * (2000 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n) := by ring
  rw [e]
  linarith only [h1, h2, h3, hT]

end SubLocScales

end IsotropicDrift.Construction

end
