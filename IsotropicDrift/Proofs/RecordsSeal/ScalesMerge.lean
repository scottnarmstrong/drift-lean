/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RecordsSeal.ScalesBasic
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# `p.records`, step 3: the scale inequalities of the merges of records and of absorption (Section 13)

From `(e.rep.caps)`, `W_1²(4R_sep+4)^{W_1} ≤ r^{.001τ}`, the radius bound
`u ≤ r^{1-1.975τ}` of the first core merge and `r_{n+1} ≥ r_n^{1+τ/2}`: the discard distances of
the merges of records and of the (at most four) absorption rounds are at most `T/2`, and
less than `r_{n-3}/2`.
-/

public section

open Set

namespace IsotropicDrift.Construction.RecordsSeal

variable {d : ℕ}

/-- The radius bound of the inputs of the first core merge (Section 13). -/
@[expose] noncomputable def uCore (p : ConstructionParams d) (n : ℕ) : ℝ :=
  max (2.3 * (262 * Real.sqrt d * (p.S.capN (n + 1 - 5 + 8) : ℝ) * p.S.r (n + 1 - 5)))
    (6 * p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n)

theorem recordsSeal_uCore_nonneg (p : ConstructionParams d) (n : ℕ) : 0 ≤ uCore p n := by
  refine (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg
    (hierarchy_radius_pos p.S _).le _)) (hierarchy_radius_pos p.S n).le).trans (le_max_right _ _)

/-- The arithmetic of the discard distances: with `X = r^{.001τ}`, `u ≤ r^{1-1.975τ}` and the
absorption radii `28^e u`, `e ≤ 4 W_1`, `28^{W_1} ≤ X`, `W_1² 28^{W_1} ≤ X`. -/
theorem recordsSeal_merge_arith {R τ u T X ui s' rk : ℝ} (hR : 1 ≤ R) (hτ : 0 < τ)
    (hX : X = R ^ (0.001 * τ)) (hu0 : 0 ≤ u) (hu : u ≤ R ^ (1 - 1.975 * τ))
    (hT : R ^ (1 + τ / 2) ≤ T) (hc : (11 : ℝ) ≤ R ^ (2.474 * τ)) (hc' : (9 : ℝ) ≤ R ^ (0.37 * τ))
    (hrk : R ^ (1 - 1.6 * τ) ≤ rk) (hui : ui ≤ X ^ 4 * u) (hui0 : 0 ≤ ui) (hs' : s' ≤ X) :
    (s' * u + 4 * u < T / 2) ∧ (40 * T + 4 * ui + 2 * (s' * ui + 4 * ui) ≤ 58 * T) ∧
      (s' * ui + 3 * ui < rk / 2) := by
  have hR0 : 0 < R := by linarith only [hR]
  have hX1 : 1 ≤ X := by rw [hX]; exact Real.one_le_rpow hR (by positivity)
  have hX4 : X ^ 4 = R ^ (0.004 * τ) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; congr 1; push_cast; ring
  have hXu : X * u ≤ R ^ (1 - 1.974 * τ) := by
    calc X * u ≤ R ^ (0.001 * τ) * R ^ (1 - 1.975 * τ) := by
          rw [hX]; exact mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hR0.le _)
      _ = _ := by rw [← Real.rpow_add hR0]; congr 1; ring
  have hX5u : X ^ 5 * u ≤ R ^ (1 - 1.97 * τ) := by
    calc X ^ 5 * u = X ^ 4 * (X * u) := by ring
      _ ≤ R ^ (0.004 * τ) * R ^ (1 - 1.974 * τ) := by
          rw [hX4]; exact mul_le_mul_of_nonneg_left hXu (Real.rpow_nonneg hR0.le _)
      _ = _ := by rw [← Real.rpow_add hR0]; congr 1; ring
  have hT' : R ^ (1 + τ / 2) = R ^ (1 - 1.974 * τ) * R ^ (2.474 * τ) := by
    rw [← Real.rpow_add hR0]; congr 1; ring
  have hpos : 0 < R ^ (1 - 1.974 * τ) := Real.rpow_pos_of_pos hR0 _
  have hle1 : R ^ (1 - 1.97 * τ) ≤ R := by
    conv_rhs => rw [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hτ])
  have hRT : R ≤ T := by
    refine le_trans ?_ hT
    conv_lhs => rw [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hτ])
  refine ⟨?_, ?_, ?_⟩
  · have h1 : s' * u + 4 * u ≤ 5 * (X * u) := by nlinarith only [hs', hu0, hX1]
    have h2 : 5 * R ^ (1 - 1.974 * τ) < T / 2 := by
      have := mul_le_mul_of_nonneg_left hc hpos.le
      nlinarith only [this, hT', hT, hpos]
    linarith only [h1, hXu, h2]
  · have h1 : s' * ui ≤ X * ui := mul_le_mul_of_nonneg_right hs' hui0
    have h2 : X * ui ≤ X ^ 5 * u := by
      calc X * ui ≤ X * (X ^ 4 * u) := mul_le_mul_of_nonneg_left hui (by linarith only [hX1])
        _ = _ := by ring
    have h3 : ui ≤ X ^ 5 * u := by
      have hh := mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ X by linarith only [hX1]) 4) hu0
      nlinarith only [hui, hX1, hh]
    nlinarith only [h1, h2, h3, hX5u, hle1, hRT, hX1, hui0]
  · have h1 : s' * ui + 3 * ui ≤ 4 * (X * ui) := by nlinarith only [hs', hui0, hX1]
    have h2 : X * ui ≤ X ^ 5 * u := by
      calc X * ui ≤ X * (X ^ 4 * u) := mul_le_mul_of_nonneg_left hui (by linarith only [hX1])
        _ = _ := by ring
    have h4 : 8 * R ^ (1 - 1.97 * τ) < R ^ (1 - 1.6 * τ) := by
      have hh : R ^ (1 - 1.6 * τ) = R ^ (1 - 1.97 * τ) * R ^ (0.37 * τ) := by
        rw [← Real.rpow_add hR0]; congr 1; ring
      have hp2 : 0 < R ^ (1 - 1.97 * τ) := Real.rpow_pos_of_pos hR0 _
      rw [hh]; nlinarith only [hc', hp2]
    linarith only [h1, h2, hX5u, h4, hrk]

/-- The scale facts of the merges of records and of absorption (Section 13, `(e.rep.caps)`). -/
theorem forParameters_scales_merge : ForParameters fun p : ConstructionParams d =>
    ∀ n : ℕ, 8 ≤ n →
      ((p.capW0 n : ℝ) ^ 2 * (4 * 6 + 4) ^ p.capW0 n * uCore p n + 4 * uCore p n <
        p.S.r (n + 1) / 2) ∧
      ∀ j < n + 1 - max 9 (n - 3),
        (40 * p.S.r (n + 1) +
          4 * ((28 : ℝ) ^ (p.capW0 n - 1 + j * (p.capW1 n - 1)) * uCore p n) +
          2 * ((p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ p.capW1 n *
            ((28 : ℝ) ^ (p.capW0 n - 1 + j * (p.capW1 n - 1)) * uCore p n) +
            4 * ((28 : ℝ) ^ (p.capW0 n - 1 + j * (p.capW1 n - 1)) * uCore p n)) ≤
          58 * p.S.r (n + 1)) ∧
        ((p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ p.capW1 n *
            ((28 : ℝ) ^ (p.capW0 n - 1 + j * (p.capW1 n - 1)) * uCore p n) +
          3 * ((28 : ℝ) ^ (p.capW0 n - 1 + j * (p.capW1 n - 1)) * uCore p n) <
          p.S.r (max 9 (n - 3) + j) / 2) := by
  obtain ⟨C, hC⟩ := merge_caps (d := d)
  have hA : ForParameters fun p : ConstructionParams d => ∀ n : ℕ, 8 ≤ n →
      uCore p n ≤ p.S.r n ^ (1 - 1.975 * p.K.tau p.α) ∧
      p.S.r n ^ (1 + p.K.tau p.α / 2) ≤ p.S.r (n + 1) ∧
      (11 : ℝ) ≤ p.S.r n ^ (2.474 * p.K.tau p.α) ∧ (9 : ℝ) ≤ p.S.r n ^ (0.37 * p.K.tau p.α) ∧
      p.S.r n ^ (1 - 1.6 * p.K.tau p.α) ≤ p.S.r (n - 3) := by
    apply forParameters_of_baseThreshold
    intro K E a ha had
    have ht := K.tau_pos ha
    obtain ⟨M₁, hM₁⟩ := eventually_core_input_radius (K := K) ha
    obtain ⟨M₂, hM₂⟩ := ScaleParameters.eventually_const_le_r_rpow K ha 11
      (show 0 < 2.474 * K.tau a by positivity)
    obtain ⟨M₃, hM₃⟩ := ScaleParameters.eventually_const_le_r_rpow K ha 9
      (show 0 < 0.37 * K.tau a by positivity)
    refine ⟨max 40 (max M₁ (max M₂ (max M₃ ⌈35 / K.tau a⌉₊))), fun S hS _ _ _ _ n hn => ?_⟩
    have h40 : 40 ≤ S.mBase := (le_max_left _ _).trans hS
    have hM1 : M₁ ≤ S.mBase := (le_max_left _ _).trans ((le_max_right _ _).trans hS)
    have hM2 : M₂ ≤ S.mBase :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hS))
    have hM3 : M₃ ≤ S.mBase := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hS)))
    have hM4 : ⌈35 / K.tau a⌉₊ ≤ S.mBase := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hS)))
    refine ⟨hM₁ S hM1 n hn, recordsSeal_r_succ_ge S h40 n, hM₂ S hM2 n, hM₃ S hM3 n, ?_⟩
    exact recordsSeal_r_three_back S ((Nat.le_ceil _).trans (by exact_mod_cast hM4)) (by omega)
  refine forParameters_imp₂ hC hA fun p hc ha n hn => ?_
  obtain ⟨hcap, -, -⟩ := hc n hn
  obtain ⟨hu, hT, h11, h9, hr3⟩ := ha n hn
  have hτ := p.K.tau_pos p.S.one_lt_alpha
  have hR := hierarchy_radius_one_le p.S n
  have hu0 := recordsSeal_uCore_nonneg p n
  set X : ℝ := p.S.r n ^ (0.001 * p.K.tau p.α) with hX
  have hW01 : p.capW0 n ≤ p.capW1 n := by
    unfold ConstructionParams.capW0 ConstructionParams.capW1
    refine Nat.mul_le_mul_right _ ?_
    have : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hW1 : 1 ≤ p.capW1 n := by
    unfold ConstructionParams.capW1
    have : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have h20 : 1 ≤ 20 + p.S.capN (n + 1 + 3) := by omega
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h28 : (4 * 6 + 4 : ℝ) ≤ 4 * p.K.rSep + 4 := by
    have := repair_sep_ge_six p.K
    linarith only [this]
  have hW1r : (1 : ℝ) ≤ (p.capW1 n : ℝ) := by exact_mod_cast hW1
  have hs' : (p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ p.capW1 n ≤ X :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h28 _) (by positivity)) hcap
  have hs0 : (p.capW0 n : ℝ) ^ 2 * (4 * 6 + 4) ^ p.capW0 n ≤ X := by
    refine le_trans ?_ hs'
    have h1 : (p.capW0 n : ℝ) ≤ p.capW1 n := by exact_mod_cast hW01
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
      (pow_le_pow_right₀ (by norm_num) hW01) (by positivity) (by positivity)
  have h28X : (4 * 6 + 4 : ℝ) ^ p.capW1 n ≤ X := by
    refine le_trans ?_ hs'
    have : (1 : ℝ) ≤ (p.capW1 n : ℝ) ^ 2 := one_le_pow₀ hW1r
    nlinarith only [this, pow_nonneg (show (0 : ℝ) ≤ 4 * 6 + 4 by norm_num) (p.capW1 n)]
  refine ⟨(recordsSeal_merge_arith hR hτ rfl hu0 hu hT h11 h9 hr3 (ui := 0)
    (s' := (p.capW0 n : ℝ) ^ 2 * (4 * 6 + 4) ^ p.capW0 n)
    (by positivity) le_rfl hs0).1, fun j hj => ?_⟩
  have hj3 : j ≤ 3 := by omega
  have he : p.capW0 n - 1 + j * (p.capW1 n - 1) ≤ 4 * p.capW1 n := by
    have := Nat.mul_le_mul_right (p.capW1 n - 1) hj3
    omega
  have hui : (28 : ℝ) ^ (p.capW0 n - 1 + j * (p.capW1 n - 1)) ≤ X ^ 4 := by
    calc (28 : ℝ) ^ (p.capW0 n - 1 + j * (p.capW1 n - 1)) ≤ (28 : ℝ) ^ (4 * p.capW1 n) :=
          pow_le_pow_right₀ (by norm_num) he
      _ = ((4 * 6 + 4 : ℝ) ^ p.capW1 n) ^ 4 := by norm_num; ring
      _ ≤ X ^ 4 := pow_le_pow_left₀ (by positivity) h28X 4
  have hrk : p.S.r n ^ (1 - 1.6 * p.K.tau p.α) ≤ p.S.r (max 9 (n - 3) + j) :=
    hr3.trans (hierarchy_radius_mono p.S (by omega))
  have := recordsSeal_merge_arith hR hτ rfl hu0 hu hT h11 h9 hrk
    (ui := (28 : ℝ) ^ (p.capW0 n - 1 + j * (p.capW1 n - 1)) * uCore p n)
    (s' := (p.capW1 n : ℝ) ^ 2 * (4 * 6 + 4) ^ p.capW1 n)
    (mul_le_mul_of_nonneg_right hui hu0) (by positivity) hs'
  exact ⟨this.2.1, this.2.2⟩

end IsotropicDrift.Construction.RecordsSeal

end
