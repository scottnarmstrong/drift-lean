/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RepairConseq.MergeAncestry
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.Merge.Rounds
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Params.Caps
import IsotropicDrift.Foundations.Params.Exponents

/-! # Radii of the retained repair balls -/

public section

open Set
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem cap_pow_le {p : ConstructionParams d} {n : ℕ} {a : ℝ} (ha : 1 ≤ a)
    (ha' : a ≤ 4 * p.K.rSep + 4)
    (hcap : (p.capW1 n : ℝ) ^ 2 * (4 * p.K.rSep + 4) ^ p.capW1 n ≤
      p.S.r n ^ (0.001 * p.K.tau p.α)) :
    a ^ (p.capW0 n - 1) ≤ p.S.r n ^ (0.001 * p.K.tau p.α) := by
  have hw : p.capW0 n ≤ p.capW1 n := by
    unfold ConstructionParams.capW0 ConstructionParams.capW1
    apply Nat.mul_le_mul_right
    have hpow : 0 < (3 : ℕ) ^ d := by positivity
    omega
  have hw₁ : (1 : ℝ) ≤ p.capW1 n := by
    exact_mod_cast (show 1 ≤ p.capW1 n from by
      unfold ConstructionParams.capW1
      have hp : 0 < (3 : ℕ) ^ d := by positivity
      exact Nat.mul_pos (Nat.mul_pos (by decide) hp) (by omega))
  calc
    _ ≤ a ^ p.capW1 n := pow_le_pow_right₀ ha ((Nat.sub_le _ _).trans hw)
    _ ≤ (4 * p.K.rSep + 4) ^ p.capW1 n := pow_le_pow_left₀ (zero_le_one.trans ha) ha' _
    _ ≤ _ := (le_mul_of_one_le_left (pow_nonneg ((zero_le_one.trans ha).trans ha') _)
      (one_le_pow₀ hw₁)).trans hcap

private theorem floor_le_input_bound {K : DimensionalConstants d} {a : ℝ}
    (S : ScaleParameters K a) (hm : 40 ≤ S.mBase) {n : ℕ} (hn : 8 ≤ n) :
    S.r n ^ (2.1 * K.tau a) * S.r (n + 1 - 9) ≤
      S.r n ^ (0.20 * K.tau a) * S.r n ^ (1 - 1.97 * K.tau a) := by
  have hr := hierarchy_radius_pos S n
  calc
    _ ≤ S.r n ^ (2.1 * K.tau a) * S.r n ^ (1 - 3.92 * K.tau a) :=
      mul_le_mul_of_nonneg_left (repair_entrance_eight S hm n hn).2 (Real.rpow_nonneg hr.le _)
    _ ≤ _ := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      exact Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S n)
        (by linarith only [K.tau_pos S.one_lt_alpha])

private theorem group_base_lower {K : DimensionalConstants d} {a : ℝ}
    (S : ScaleParameters K a) (hm : 40 ≤ S.mBase) (n : ℕ) :
    S.r n ^ (1 + 0.37 * K.tau a) ≤ 2 * S.bigL n ^ (-(1 / 4 : ℝ)) * S.r (n + 1) := by
  have hr := hierarchy_radius_pos S n
  have hL : 0 < S.bigL n := lt_of_lt_of_le (Real.rpow_pos_of_pos hr _) (repair_entrance_ratio S hm n).1
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hr.le _)
    (repair_entrance_ratio S hm n).1 (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  rw [← Real.rpow_mul hr.le] at hp
  calc
    _ ≤ S.r n ^ ((K.tau a / 2) * (3 / 4)) * S.r n := by
      calc
        _ ≤ S.r n ^ ((K.tau a / 2) * (3 / 4) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le S n)
            (by linarith only [K.tau_pos S.one_lt_alpha])
        _ = _ := by rw [Real.rpow_add hr, Real.rpow_one]
    _ ≤ S.bigL n ^ (3 / 4 : ℝ) * S.r n := mul_le_mul_of_nonneg_right hp hr.le
    _ = S.bigL n ^ (-(1 / 4 : ℝ)) * S.r (n + 1) := by
      rw [repair_radius_next, ← mul_assoc]
      congr 1
      calc
        _ = S.bigL n ^ (-(1 / 4 : ℝ) + 1) := by norm_num
        _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]
    _ ≤ _ := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left
        (mul_nonneg (Real.rpow_nonneg hL.le _) (hierarchy_radius_pos S _).le) (by norm_num)

private theorem group_bound {p : ConstructionParams d} {n : ℕ}
    (hm : 40 ≤ p.S.mBase)
    (hcap : (20 : ℝ) ^ (p.capW0 n - 1) ≤ p.S.r n ^ (0.001 * p.K.tau p.α))
    (h2 : (2 : ℝ) ≤ p.S.r n ^ (0.004 * p.K.tau p.α)) :
    (20 : ℝ) ^ (p.capW0 n - 1) * (2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1)) ≤
      p.S.r n ^ (-(0.12 * p.K.tau p.α)) * p.S.r (n + 1) := by
  have hr := hierarchy_radius_pos p.S n
  have ht := hierarchy_radius_pos p.S (n + 1)
  have hp := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr _)
    (repair_entrance_ratio p.S hm n).1 (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
  rw [← Real.rpow_mul hr.le] at hp
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ht.le
  calc
    _ ≤ (p.S.r n ^ (0.001 * p.K.tau p.α) * p.S.r n ^ (0.004 * p.K.tau p.α)) *
        p.S.r n ^ (p.K.tau p.α / 2 * -(1 / 4 : ℝ)) :=
      mul_le_mul (mul_le_mul hcap h2 (by norm_num) (Real.rpow_nonneg hr.le _)) hp
        (Real.rpow_nonneg (by unfold ScaleParameters.bigL; positivity) _)
        (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _))
    _ = _ := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring

private theorem candidate_radial_buffer {p : ConstructionParams d} {n : ℕ}
    (hm : 40 ≤ p.S.mBase) (hC : 400 * cRad d ≤ p.S.r n ^ (0.01 * p.K.tau p.α))
    {ρ : ℝ} (hρ : ρ ≤ p.S.r n ^ (1 - 1.76 * p.K.tau p.α)) :
    4 * (cRad d * ρ) ≤ (1 / 100 : ℝ) * p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1) := by
  have hr := hierarchy_radius_pos p.S n
  have hC₀ : 0 ≤ cRad d := by unfold cRad; positivity
  have h₁ := mul_le_mul_of_nonneg_left hρ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC₀)
  have h₂ := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le (1 - 1.76 * p.K.tau p.α))
  have h₃ : p.S.r n ^ (1 - 1.75 * p.K.tau p.α) ≤
      p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1) := by
    rw [repair_radius_next, ← mul_assoc]
    calc
      _ = (p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r n ^ (p.K.tau p.α / 2)) *
          p.S.r n := by
        rw [← Real.rpow_add hr, ← Real.rpow_add_one hr.ne']; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (repair_entrance_ratio p.S hm n).1 (Real.rpow_nonneg hr.le _)) hr.le
  calc
    _ = (4 * cRad d) * ρ := by ring
    _ ≤ _ := h₁
    _ = (1 / 100 : ℝ) * ((400 * cRad d) * p.S.r n ^ (1 - 1.76 * p.K.tau p.α)) := by ring
    _ ≤ (1 / 100 : ℝ) * (p.S.r n ^ (0.01 * p.K.tau p.α) *
          p.S.r n ^ (1 - 1.76 * p.K.tau p.α)) :=
      mul_le_mul_of_nonneg_left h₂ (by norm_num)
    _ = (1 / 100 : ℝ) * p.S.r n ^ (1 - 1.75 * p.K.tau p.α) := by
      rw [← Real.rpow_add hr]; congr 2; ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₃ (by norm_num)

/-- **(b), sizes** `(e.rep.sizes)` (Section 13), `r = r_n`, `T = r_{n+1}`, `L = L_n`. -/
theorem repair_sizes :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      (∀ co ∈ c.cores (c.activeAfter n) n, co.radius ≤ p.S.r n ^ (1 - 1.97 * p.K.tau p.α)) ∧
      (∀ α ∈ c.candidates (c.activeAfter n) n,
        p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9) ≤ α.radius ∧
        α.radius ≤ p.S.r n ^ (1 - 1.76 * p.K.tau p.α) ∧
        4 * (cRad d * α.radius) ≤
          (1 / 100 : ℝ) * p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1)) ∧
      (∀ γ ∈ c.groups (c.activeAfter n) n,
        p.S.r n ^ (1 + 0.37 * p.K.tau p.α) ≤ 2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1) ∧
        2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1) ≤ γ.radius ∧
        γ.radius ≤ p.S.r n ^ (-(0.12 * p.K.tau p.α)) * p.S.r (n + 1)) := by
  have hscales : ForParameters fun (p : ConstructionParams d) =>
      3 ≤ d ∧ 40 ≤ p.S.mBase ∧ ∀ n : ℕ,
        ((p.capW1 n : ℝ) ^ 2 * (4 * p.K.rSep + 4) ^ p.capW1 n ≤ p.S.r n ^ (0.001 * p.K.tau p.α)) ∧
        400 * cRad d ≤ p.S.r n ^ (0.01 * p.K.tau p.α) ∧
        (2 : ℝ) ≤ p.S.r n ^ (0.004 * p.K.tau p.α) := by
    apply forParameters_of_baseThreshold
    intro K E a ha had
    have hd := repair_dim_ge_three ha had
    have ht := K.tau_pos ha
    obtain ⟨A, hA⟩ := ScaleParameters.eventually_cap_powers (K := K) hd ha
    obtain ⟨B, hB⟩ := ScaleParameters.eventually_const_le_r_rpow K ha (400 * cRad d)
      (show 0 < 0.01 * K.tau a by positivity)
    obtain ⟨C, hC⟩ := ScaleParameters.eventually_const_le_r_rpow K ha 2
      (show 0 < 0.004 * K.tau a by positivity)
    refine ⟨max 40 (max A (max B C)), fun S hS η Lam _ _ => ?_⟩
    obtain ⟨hm, hA', hB', hC'⟩ := by
      simpa only [max_le_iff] using hS
    exact ⟨hd, hm, fun n => ⟨(hA S hA' n).1, hB S hB' n, hC S hC' n⟩⟩
  refine forParameters_imp₂ admission_mergeInputs hscales ?_
  intro p hinputs ⟨hd, hm, hs⟩ c hc n hn hH hcount
  obtain ⟨_, _, hCand, hGroup⟩ := hinputs c hc n hn hH hcount
  subst p
  let r := c.p.S.r n
  let τ := c.p.K.tau c.p.α
  have hr : 0 < r := hierarchy_radius_pos c.p.S n
  have ht : 0 < τ := c.p.K.tau_pos c.p.S.one_lt_alpha
  let i : Fin d := ⟨0, by omega⟩
  have hSep : 1 ≤ c.p.K.rSep := (by norm_num : (1 : ℝ) ≤ 6).trans (repair_sep_ge_six c.p.K)
  have hD₄ : (1 : ℝ) ≤ 4 := by norm_num
  have hCand' : IsMergeInput (r ^ (0.20 * τ) * r ^ (1 - 1.97 * τ))
      (c.candInputs (c.activeAfter n) n) := by
    simpa only [max_eq_right (floor_le_input_bound c.p.S hm hn)] using hCand
  have hcand := (ballMerge_retained _ hSep _ _ _ _ hCand'
    (mergeOutput_isBallMerge _ hSep (c.p.capW0 n) _ _ hCand')).2
  have hgroup := (ballMerge_retained _ hD₄ _ _ _ _ hGroup
    (mergeOutput_isBallMerge _ hD₄ (c.p.capW0 n) _ _ hGroup)).2
  have hcap := (hs n).1
  refine ⟨?_, ?_, ?_⟩
  · intro co hco
    let B : CandBall d := ⟨co.center, max (r ^ (2.1 * τ) * c.p.S.r (n + 1 - 9))
      (r ^ (0.20 * τ) * co.radius), 1, {co}⟩
    have hB := (hCand'.1 B ⟨co, hco, rfl⟩).2.1
    exact le_of_mul_le_mul_left ((le_max_right _ _).trans hB) (Real.rpow_pos_of_pos hr _)
  · intro a ha
    have hlo := mergeOutput_radius_lower i hSep hCand' (r := r ^ (2.1 * τ) * c.p.S.r (n + 1 - 9))
      (by rintro B ⟨co, hco, rfl⟩; exact le_max_left _ _) ha
    have hub : a.radius ≤ r ^ (1 - 1.76 * τ) := by
      calc
        _ ≤ _ := (hcand.1 a ha).2.1
        _ ≤ r ^ (0.001 * τ) * (r ^ (0.20 * τ) * r ^ (1 - 1.97 * τ)) :=
          mul_le_mul_of_nonneg_right (cap_pow_le (by linarith only [hSep]) le_rfl hcap)
            (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _))
        _ ≤ _ := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]
          exact Real.rpow_le_rpow_of_exponent_le (hierarchy_radius_one_le c.p.S n)
            (by linarith only [ht])
    exact ⟨hlo, hub, candidate_radial_buffer hm (hs n).2.1 hub⟩
  · intro γ hγ
    refine ⟨group_base_lower c.p.S hm n,
      mergeOutput_radius_lower i hD₄ hGroup (by rintro B ⟨_, a, _, _, _, rfl⟩; exact le_rfl) hγ, ?_⟩
    have hbase : (20 : ℝ) ≤ 4 * c.p.K.rSep + 4 := by linarith only [repair_sep_ge_six c.p.K]
    have hub := (hgroup.1 γ hγ).2.1
    rw [show (4 * 4 + 4 : ℝ) = 20 by norm_num] at hub
    exact hub.trans (group_bound hm (cap_pow_le (by norm_num) hbase hcap) (hs n).2.2)


end IsotropicDrift.Construction
