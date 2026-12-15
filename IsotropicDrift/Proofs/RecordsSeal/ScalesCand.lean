/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.RecordsSeal.ScalesMerge
import IsotropicDrift.Proofs.RecordsSeal.ScalesBasic
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Repair.InputScales

/-!
# `p.records`, step 3: the scale inequalities of the merges of candidates and of groups (Section 13)

The radii of the candidate inputs are at most `r^{1-1.77τ}`, those of the group inputs at most `2T`,
and the discard distances `W_0²(4D+4)^{W_0} u` are below `r^{.001τ} u`; all the sums used in
`recordsSeal_candInputs_retained` and `recordsSeal_groupInputs_retained` are at most `11T`.
-/

public section

open Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- The radius bound of the concentric inputs of the merge of candidates (Section 13). -/
@[expose] noncomputable def uCand (p : ConstructionParams d) (n : ℕ) : ℝ :=
  max (p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9))
    (p.S.r n ^ (0.20 * p.K.tau p.α) * p.S.r n ^ (1 - 1.97 * p.K.tau p.α))

/-- The radius bound of the inputs of the merge of groups (Section 13). -/
@[expose] noncomputable def uGroup (p : ConstructionParams d) (n : ℕ) : ℝ :=
  2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1)

/-- The scale facts of the merges of candidates and of groups. -/
theorem forParameters_scales_cand : ForParameters fun p : ConstructionParams d =>
    ∀ n : ℕ, 8 ≤ n →
      (36 * p.S.r (n + 1) + 2 * ((p.capW0 n : ℝ) ^ 2 * (4 * p.K.rSep + 4) ^ p.capW0 n * uCand p n +
        3 * uCand p n + (28 : ℝ) ^ (p.capW0 n - 1 + (n + 1 - max 9 (n - 3)) * (p.capW1 n - 1)) *
          uCore p n) ≤ 58 * p.S.r (n + 1)) ∧
      (33 * p.S.r (n + 1) + 2 * ((p.capW0 n : ℝ) ^ 2 * (4 * 4 + 4) ^ p.capW0 n * uGroup p n +
        3 * uGroup p n + (4 * p.K.rSep + 4) ^ (p.capW0 n - 1) * uCand p n) ≤ 58 * p.S.r (n + 1)) := by
  obtain ⟨C, hC⟩ := merge_caps (d := d)
  have hA : ForParameters fun p : ConstructionParams d => ∀ n : ℕ, 8 ≤ n →
      uCore p n ≤ p.S.r n ^ (1 - 1.975 * p.K.tau p.α) ∧
      p.S.r n ^ (1 + p.K.tau p.α / 2) ≤ p.S.r (n + 1) ∧
      p.S.r n ^ (p.K.tau p.α / 2) ≤ p.S.bigL n ∧
      p.S.r (n + 1 - 9) ≤ p.S.r n ^ (1 - 3.92 * p.K.tau p.α) ∧
      (9 : ℝ) ≤ p.S.r n ^ (p.K.tau p.α / 8 - 0.001 * p.K.tau p.α) := by
    apply forParameters_of_baseThreshold
    intro K E a ha had
    have ht := K.tau_pos ha
    obtain ⟨M₁, hM₁⟩ := eventually_core_input_radius (K := K) ha
    obtain ⟨M₂, hM₂⟩ := ScaleParameters.eventually_const_le_r_rpow K ha 9
      (show 0 < K.tau a / 8 - 0.001 * K.tau a by linarith only [ht])
    refine ⟨max 40 (max M₁ M₂), fun S hS _ _ _ _ n hn => ?_⟩
    have h40 : 40 ≤ S.mBase := (le_max_left _ _).trans hS
    have hM1 : M₁ ≤ S.mBase := (le_max_left _ _).trans ((le_max_right _ _).trans hS)
    have hM2 : M₂ ≤ S.mBase := (le_max_right _ _).trans ((le_max_right _ _).trans hS)
    exact ⟨hM₁ S hM1 n hn, recordsSeal_r_succ_ge S h40 n, (repair_entrance_ratio S h40 n).1,
      (repair_entrance_eight S h40 n hn).2, hM₂ S hM2 n⟩
  refine forParameters_imp₂ hC hA fun p hc ha n hn => ?_
  obtain ⟨hcap, -, -⟩ := hc n hn
  obtain ⟨hu, hT, hL, hr9', h9⟩ := ha n hn
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hR := hierarchy_radius_one_le p.S n
  have hR0 : 0 < p.S.r n := by linarith only [hR]
  have hu0 := recordsSeal_uCore_nonneg p n
  set X : ℝ := p.S.r n ^ (0.001 * p.K.tau p.α) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hR (by positivity)
  have hRT : p.S.r n ≤ p.S.r (n + 1) := by
    refine le_trans ?_ hT
    conv_lhs => rw [← Real.rpow_one (p.S.r n)]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hτ])
  have hW01 : p.capW0 n ≤ p.capW1 n := by
    unfold ConstructionParams.capW0 ConstructionParams.capW1
    refine Nat.mul_le_mul_right _ ?_
    have : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hW1 : 1 ≤ p.capW1 n := by
    unfold ConstructionParams.capW1
    have : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h28 : (4 * 4 + 4 : ℝ) ≤ 4 * p.K.rSep + 4 := by
    have := repair_sep_ge_six p.K
    linarith only [this]
  have h28' : (4 * 6 + 4 : ℝ) ≤ 4 * p.K.rSep + 4 := by
    have := repair_sep_ge_six p.K
    linarith only [this]
  have hW1r : (1 : ℝ) ≤ (p.capW1 n : ℝ) := by exact_mod_cast hW1
  have hsq : (1 : ℝ) ≤ (p.capW1 n : ℝ) ^ 2 := one_le_pow₀ hW1r
  have hpowX : (4 * p.K.rSep + 4 : ℝ) ^ p.capW1 n ≤ X := by
    refine le_trans ?_ hcap
    nlinarith only [hsq, pow_nonneg (show (0 : ℝ) ≤ 4 * p.K.rSep + 4 by
      linarith only [repair_sep_ge_six p.K]) (p.capW1 n)]
  have hs0 : (p.capW0 n : ℝ) ^ 2 * (4 * p.K.rSep + 4) ^ p.capW0 n ≤ X := by
    refine le_trans ?_ hcap
    have h1 : (p.capW0 n : ℝ) ≤ p.capW1 n := by exact_mod_cast hW01
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
      (pow_le_pow_right₀ (by linarith only [repair_sep_ge_six p.K]) hW01) (by positivity)
      (by positivity)
  have hs20 : (p.capW0 n : ℝ) ^ 2 * (4 * 4 + 4) ^ p.capW0 n ≤ X := by
    refine le_trans ?_ hs0
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h28 _) (by positivity)
  have hucand : uCand p n ≤ p.S.r n ^ (1 - 1.77 * p.K.tau p.α) := by
    refine max_le ?_ ?_
    · calc p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9) ≤
          p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r n ^ (1 - 3.92 * p.K.tau p.α) :=
            mul_le_mul_of_nonneg_left hr9' (Real.rpow_nonneg hR0.le _)
        _ = p.S.r n ^ (1 - 1.82 * p.K.tau p.α) := by
            rw [← Real.rpow_add hR0]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hτ])
    · rw [← Real.rpow_add hR0]
      exact le_of_eq (by congr 1; ring)
  have hucand0 : 0 ≤ uCand p n :=
    le_trans (mul_nonneg (Real.rpow_nonneg hR0.le _) (hierarchy_radius_pos p.S _).le) (le_max_left _ _)
  have hle1 : p.S.r n ^ (1 - 1.77 * p.K.tau p.α) ≤ p.S.r n := by
    conv_rhs => rw [← Real.rpow_one (p.S.r n)]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hτ])
  have hsmall : X * uCand p n ≤ p.S.r n := by
    calc X * uCand p n ≤ p.S.r n ^ (0.001 * p.K.tau p.α) * p.S.r n ^ (1 - 1.77 * p.K.tau p.α) :=
          mul_le_mul_of_nonneg_left hucand (by linarith only [hX1])
      _ = p.S.r n ^ (1 - 1.769 * p.K.tau p.α) := by
          rw [← Real.rpow_add hR0]; congr 1; ring
      _ ≤ _ := by
          conv_rhs => rw [← Real.rpow_one (p.S.r n)]
          exact Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hτ])
  have h28X : (28 : ℝ) ^ p.capW1 n ≤ X := by
    refine le_trans ?_ hpowX
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [h28']) _
  have hX5 : X ^ 5 = p.S.r n ^ (0.005 * p.K.tau p.α) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; congr 1; push_cast; ring
  have hum : (28 : ℝ) ^ (p.capW0 n - 1 + (n + 1 - max 9 (n - 3)) * (p.capW1 n - 1)) * uCore p n ≤
      p.S.r n := by
    have hm4 : n + 1 - max 9 (n - 3) ≤ 4 := by omega
    have he : p.capW0 n - 1 + (n + 1 - max 9 (n - 3)) * (p.capW1 n - 1) ≤ 5 * p.capW1 n := by
      have := Nat.mul_le_mul_right (p.capW1 n - 1) hm4
      omega
    have h28e : (28 : ℝ) ^ (p.capW0 n - 1 + (n + 1 - max 9 (n - 3)) * (p.capW1 n - 1)) ≤ X ^ 5 :=
      calc _ ≤ (28 : ℝ) ^ (5 * p.capW1 n) := pow_le_pow_right₀ (by norm_num) he
        _ = ((28 : ℝ) ^ p.capW1 n) ^ 5 := by rw [mul_comm, pow_mul]
        _ ≤ X ^ 5 := pow_le_pow_left₀ (by positivity) h28X 5
    calc _ ≤ X ^ 5 * p.S.r n ^ (1 - 1.975 * p.K.tau p.α) :=
          mul_le_mul h28e hu hu0 (by positivity)
      _ = p.S.r n ^ (1 - 1.97 * p.K.tau p.α) := by
          rw [hX5, ← Real.rpow_add hR0]; congr 1; ring
      _ ≤ _ := by
          conv_rhs => rw [← Real.rpow_one (p.S.r n)]
          exact Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hτ])
  have hLneg : p.S.bigL n ^ (-(1 / 4 : ℝ)) ≤ p.S.r n ^ (-(p.K.tau p.α / 8)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR0 _) hL
      (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_mul hR0.le] at h1
    convert h1 using 2
    ring
  have hXL : X * p.S.bigL n ^ (-(1 / 4 : ℝ)) ≤ 1 := by
    calc X * p.S.bigL n ^ (-(1 / 4 : ℝ)) ≤ p.S.r n ^ (0.001 * p.K.tau p.α) *
          p.S.r n ^ (-(p.K.tau p.α / 8)) := mul_le_mul_of_nonneg_left hLneg (by linarith only [hX1])
      _ = p.S.r n ^ (0.001 * p.K.tau p.α - p.K.tau p.α / 8) := by
          rw [← Real.rpow_add hR0]; congr 1
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith only [hτ])
  have hL0 : 0 ≤ p.S.bigL n ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_nonneg (div_nonneg (hierarchy_radius_pos p.S _).le hR0.le) _
  have hL1 : p.S.bigL n ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    le_trans (le_mul_of_one_le_left hL0 hX1) hXL
  have hG0 : 0 ≤ uGroup p n := by
    unfold uGroup
    exact mul_nonneg (mul_nonneg (by norm_num) hL0) (hierarchy_radius_pos p.S _).le
  have hGX : X * uGroup p n ≤ 2 * p.S.r (n + 1) := by
    unfold uGroup
    have := mul_le_mul_of_nonneg_right hXL (hierarchy_radius_pos p.S (n + 1)).le
    nlinarith only [this]
  have hG1 : uGroup p n ≤ 2 * p.S.r (n + 1) := by
    unfold uGroup
    have := mul_le_mul_of_nonneg_right hL1 (hierarchy_radius_pos p.S (n + 1)).le
    nlinarith only [this]
  have hA1 : (p.capW0 n : ℝ) ^ 2 * (4 * p.K.rSep + 4) ^ p.capW0 n * uCand p n ≤ p.S.r n :=
    le_trans (mul_le_mul_of_nonneg_right hs0 hucand0) hsmall
  have hA3 : (4 * p.K.rSep + 4) ^ (p.capW0 n - 1) * uCand p n ≤ p.S.r n := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hucand0) hsmall
    exact le_trans (pow_le_pow_right₀ (by linarith only [repair_sep_ge_six p.K])
      (Nat.sub_le _ _ |>.trans hW01)) hpowX
  have hA2 : (p.capW0 n : ℝ) ^ 2 * (4 * 4 + 4) ^ p.capW0 n * uGroup p n ≤ 2 * p.S.r (n + 1) :=
    le_trans (mul_le_mul_of_nonneg_right hs20 hG0) hGX
  have hUc : uCand p n ≤ p.S.r n := hucand.trans hle1
  constructor
  · have h3 : 3 * uCand p n ≤ 3 * p.S.r n := mul_le_mul_of_nonneg_left hUc (by norm_num)
    generalize (p.capW0 n : ℝ) ^ 2 * (4 * p.K.rSep + 4) ^ p.capW0 n * uCand p n = a1 at hA1 ⊢
    generalize (28 : ℝ) ^ (p.capW0 n - 1 + (n + 1 - max 9 (n - 3)) * (p.capW1 n - 1)) * uCore p n
      = a2 at hum ⊢
    linarith only [hA1, hum, h3, hRT, hR]
  · have h3 : 3 * uGroup p n ≤ 3 * (2 * p.S.r (n + 1)) :=
      mul_le_mul_of_nonneg_left hG1 (by norm_num)
    generalize (p.capW0 n : ℝ) ^ 2 * (4 * 4 + 4) ^ p.capW0 n * uGroup p n = a1 at hA2 ⊢
    generalize (4 * p.K.rSep + 4) ^ (p.capW0 n - 1) * uCand p n = a3 at hA3 ⊢
    linarith only [hA2, hA3, h3, hRT, hR]

end IsotropicDrift.Construction.RecordsSeal

end
