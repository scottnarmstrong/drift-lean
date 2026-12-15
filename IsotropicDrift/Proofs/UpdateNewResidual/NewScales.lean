/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.Hierarchy.Coverage
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.UpdateTrialCap.Scales
import IsotropicDrift.Proofs.UpdateWeights.FamilyScales

/-!
# The scale arithmetic of the new residual (Section 11)

At a large base scale, with `r = r_n`, `l = l_ν`, `S = s_{ν+1}`, `τ`, `δ₁`:
`r l ≤ S`, `25 d ≤ S`, `5 d ≤ l²`, `1 ≤ l`, and the three comparisons with
`e_ov / d_ν = r^{0.99δ₁} l^{-1/2}` used in Section 11:
`r^{-0.18τ} l`, `3 r^{1-2τ} l / S`, `1/l` are all at most `r^{0.99 δ₁} l^{-1/2}`.
-/

public section

open Filter

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `r^κ / 3 ≤ l ≤ 9 r^κ` from the entrance bounds `r^{τ/2} ≤ L ≤ 3 r^{τ/2}` and
`L^{1/N}/3 ≤ l ≤ 3 L^{1/N}`, `κ = τ/(2N)`. -/
private theorem newres_ratio_bounds {r L l τ : ℝ} {N : ℕ} (hN : 0 < N) (hr : 1 ≤ r)
    (hL1 : r ^ (τ / 2) ≤ L) (hL2 : L ≤ 3 * r ^ (τ / 2))
    (hl1 : L ^ (1 / (N : ℝ)) / 3 ≤ l) (hl2 : l ≤ 3 * L ^ (1 / (N : ℝ))) :
    r ^ (τ / 2 * (1 / (N : ℝ))) / 3 ≤ l ∧ l ≤ 9 * r ^ (τ / 2 * (1 / (N : ℝ))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hrp : 0 < r ^ (τ / 2) := Real.rpow_pos_of_pos hr0 _
  have hex : (r ^ (τ / 2)) ^ (1 / (N : ℝ)) = r ^ (τ / 2 * (1 / (N : ℝ))) := by
    rw [← Real.rpow_mul hr0.le]
  have h1N : 0 ≤ 1 / (N : ℝ) := by positivity
  constructor
  · have := Real.rpow_le_rpow hrp.le hL1 h1N
    rw [hex] at this
    linarith only [this, hl1]
  · have h3 : (3 : ℝ) ^ (1 / (N : ℝ)) ≤ 3 := by
      calc (3 : ℝ) ^ (1 / (N : ℝ)) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              rw [div_le_one hN0]; exact_mod_cast hN)
        _ = 3 := Real.rpow_one 3
    have hL0 : 0 ≤ L := hrp.le.trans hL1
    have := Real.rpow_le_rpow hL0 hL2 h1N
    rw [Real.mul_rpow (by norm_num) hrp.le, hex] at this
    have hrk : 0 ≤ r ^ (τ / 2 * (1 / (N : ℝ))) := Real.rpow_nonneg hr0.le _
    nlinarith only [this, hl2, h3, hrk]

/-- `l^{1/2} ≤ 3 r^{κ/2}` from `l ≤ 9 r^κ`. -/
private theorem newres_sqrt_bound {r l κ : ℝ} (hr : 1 ≤ r) (hl0 : 0 ≤ l)
    (hl : l ≤ 9 * r ^ κ) : l ^ (1 / 2 : ℝ) ≤ 3 * r ^ (κ / 2) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1 : l ^ (1 / 2 : ℝ) ≤ (9 * r ^ κ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hl0 hl (by norm_num)
  have h2 : (9 * r ^ κ) ^ (1 / 2 : ℝ) = 3 * r ^ (κ / 2) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le]
    have : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [this]; congr 2; ring
  exact h2 ▸ h1

/-- `l^{3/2} ≤ 27 r^{3κ/2}` from `l ≤ 9 r^κ`, `1 ≤ l`. -/
private theorem newres_three_halves {r l κ : ℝ} (hr : 1 ≤ r) (hl1 : 1 ≤ l)
    (hl : l ≤ 9 * r ^ κ) : l ^ (3 / 2 : ℝ) ≤ 27 * r ^ (3 * κ / 2) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hl0 : 0 < l := zero_lt_one.trans_le hl1
  have hs := newres_sqrt_bound hr hl0.le hl
  have hrk : 0 ≤ r ^ κ := Real.rpow_nonneg hr0.le _
  have hrk2 : 0 ≤ r ^ (κ / 2) := Real.rpow_nonneg hr0.le _
  have e1 : l ^ (3 / 2 : ℝ) = l * l ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hl0, Real.rpow_one]
  have e2 : r ^ (3 * κ / 2) = r ^ κ * r ^ (κ / 2) := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  rw [e1, e2]
  calc l * l ^ (1 / 2 : ℝ) ≤ (9 * r ^ κ) * (3 * r ^ (κ / 2)) :=
        mul_le_mul hl hs (Real.rpow_nonneg hl0.le _) (by positivity)
    _ = 27 * (r ^ κ * r ^ (κ / 2)) := by ring

theorem newres_scale_facts (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let l := substepRatio p n ν
      let S := substepScale p n (ν + 1)
      25 * (d : ℝ) ≤ S ∧ 5 * (d : ℝ) ≤ l ^ 2 ∧ 1 ≤ l ∧ T.r n * l ≤ S ∧
        T.r n ^ (-(0.18 * K.tau α)) * l ≤ T.r n ^ (0.99 * K.delta1 α) * l ^ (-(1 / 2 : ℝ)) ∧
        3 * T.r n ^ (1 - 2 * K.tau α) / S * l ≤
          T.r n ^ (0.99 * K.delta1 α) * l ^ (-(1 / 2 : ℝ)) ∧
        1 / l ≤ T.r n ^ (0.99 * K.delta1 α) * l ^ (-(1 / 2 : ℝ)) := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  have ht := hierarchy_tau_pos (K := K) hα
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hN : 0 < nSub d := by unfold nSub; omega
  have hNr : (nSub d : ℝ) = 10 * d := by unfold nSub; push_cast; ring
  obtain ⟨N1, h1⟩ := hierarchy_scale_threshold (K := K) hα (25 * d) (by positivity) 1 one_pos
  obtain ⟨N2, h2⟩ := hierarchy_scale_threshold (K := K) hα (45 * d) (by positivity)
    (2 * (K.tau α / 2 * (1 / (nSub d : ℝ)))) (by positivity)
  obtain ⟨N3, h3⟩ := hierarchy_scale_threshold (K := K) hα 27 (by norm_num) (0.15 * K.tau α)
    (by positivity)
  obtain ⟨N4, h4⟩ := hierarchy_scale_threshold (K := K) hα 9 (by norm_num) (K.tau α)
    ht
  refine ⟨max (max N1 N2) (max (max N3 N4) 40), fun T hT E η Λ n ν => ?_⟩
  dsimp only
  set p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩ with hp
  set τ := K.tau α with hτ
  set κ : ℝ := τ / 2 * (1 / (nSub d : ℝ)) with hκdef
  have hκ : 0 < κ := by positivity
  have hr : 1 ≤ T.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hr0 : 0 < T.r n := zero_lt_one.trans_le hr
  have hm40 : 40 ≤ T.mBase := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)
  have hent := repair_entrance_ratio T hm40 n
  have hrat := trialCap_substepRatio_bounds (by omega) p n ν
  obtain ⟨hlow, hup⟩ := newres_ratio_bounds hN hr hent.1 hent.2 hrat.1 hrat.2
  have hs0 : T.r n ≤ substepScale p n ν := by
    rw [substepScale_eq]
    exact le_mul_of_one_le_right hr0.le (one_le_pow₀ (by norm_num))
  have hspos : 0 < substepScale p n ν := hr0.trans_le hs0
  have hSeq : substepScale p n (ν + 1) = substepRatio p n ν * substepScale p n ν := by
    unfold substepRatio; field_simp
  have hSs : substepScale p n ν ≤ substepScale p n (ν + 1) := by
    rw [substepScale_eq, substepScale_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (substepExp_mono p n ν))
      hr0.le
  have hl1 : 1 ≤ substepRatio p n ν := by
    unfold substepRatio
    rw [le_div_iff₀ hspos, one_mul]; exact hSs
  set l := substepRatio p n ν with hl
  set S := substepScale p n (ν + 1) with hSdef
  have hl0 : 0 < l := zero_lt_one.trans_le hl1
  have hrl : T.r n * l ≤ S := by
    rw [hSeq, mul_comm]
    exact mul_le_mul_of_nonneg_left hs0 hl0.le
  have hN1 : N1 ≤ T.mBase := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hN2 : N2 ≤ T.mBase := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hN3 : N3 ≤ T.mBase :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hT
  have hN4 : N4 ≤ T.mBase :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hT
  have e25 := h1 T hN1 n
  have e45 := h2 T hN2 n
  have e27 := h3 T hN3 n
  have e9 := h4 T hN4 n
  rw [Real.rpow_one] at e25
  have hδ : K.delta1 α = τ / (200 * (nSub d : ℝ)) := rfl
  have hδ0 : 0 < K.delta1 α := by rw [hδ]; positivity
  have hrpos : ∀ x : ℝ, 0 < T.r n ^ x := fun x => Real.rpow_pos_of_pos hr0 x
  have hrmono : ∀ x y : ℝ, x ≤ y → T.r n ^ x ≤ T.r n ^ y := fun x y hxy =>
    Real.rpow_le_rpow_of_exponent_le hr hxy
  -- numerics of the exponents
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hκval : κ = τ / (20 * d) := by
    rw [hκdef, hNr]; field_simp; ring
  have hδval : K.delta1 α = τ / (2000 * d) := by
    rw [hδ, hNr]; field_simp; ring
  have hκτ : 3 * κ / 2 ≤ 0.025 * τ := by
    rw [hκval, show 3 * (τ / (20 * (d : ℝ))) / 2 = 3 * τ / (40 * d) by field_simp; ring,
      div_le_iff₀ (by positivity)]
    nlinarith only [ht, hd3]
  have hδτ : 0.99 * K.delta1 α ≤ 0.01 * τ := by
    rw [hδval, show 0.99 * (τ / (2000 * (d : ℝ))) = 0.99 * τ / (2000 * d) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith only [ht, hd3]
  refine ⟨?_, ?_, hl1, hrl, ?_, ?_, ?_⟩
  · exact le_trans e25 (hrl.trans' (le_mul_of_one_le_right hr0.le hl1))
  · have h2k : T.r n ^ (2 * κ) = (T.r n ^ κ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; congr 1; ring
    have hrk : T.r n ^ κ ≤ 3 * l := by linarith only [hlow]
    have h45 : (45 : ℝ) * d ≤ (T.r n ^ κ) ^ 2 := by rw [← h2k]; exact e45
    have hrk0 : 0 ≤ T.r n ^ κ := (hrpos _).le
    nlinarith only [h45, hrk, hrk0]
  · -- (a)
    have hb := newres_three_halves hr hl1 hup
    have hexp : 0.15 * τ + 3 * κ / 2 ≤ 0.18 * τ + 0.99 * K.delta1 α := by
      linarith only [hκτ, hδ0, ht]
    have hl32 : l ^ (3 / 2 : ℝ) ≤ T.r n ^ (0.18 * τ + 0.99 * K.delta1 α) := by
      calc l ^ (3 / 2 : ℝ) ≤ 27 * T.r n ^ (3 * κ / 2) := hb
        _ ≤ T.r n ^ (0.15 * τ) * T.r n ^ (3 * κ / 2) :=
            mul_le_mul_of_nonneg_right e27 (hrpos _).le
        _ = T.r n ^ (0.15 * τ + 3 * κ / 2) := (Real.rpow_add hr0 _ _).symm
        _ ≤ _ := hrmono _ _ hexp
    have hlsplit : l = l ^ (3 / 2 : ℝ) * l ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hl0]; norm_num
    have hrsplit : T.r n ^ (-(0.18 * τ)) * T.r n ^ (0.18 * τ + 0.99 * K.delta1 α) =
        T.r n ^ (0.99 * K.delta1 α) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    calc T.r n ^ (-(0.18 * τ)) * l
        = (T.r n ^ (-(0.18 * τ)) * l ^ (3 / 2 : ℝ)) * l ^ (-(1 / 2 : ℝ)) := by
          conv_lhs => rw [hlsplit]
          ring
      _ ≤ (T.r n ^ (-(0.18 * τ)) * T.r n ^ (0.18 * τ + 0.99 * K.delta1 α)) *
          l ^ (-(1 / 2 : ℝ)) := by
          gcongr
      _ = _ := by rw [hrsplit]
  · -- (b)
    have hls := newres_sqrt_bound hr hl0.le hup
    have hrl' : l / S ≤ 1 / T.r n := by
      rw [div_le_div_iff₀ (by linarith only [hrl, hr0, hl0, mul_pos hr0 hl0]) hr0]
      linarith only [hrl]
    have h1' : 3 * T.r n ^ (1 - 2 * τ) / S * l ≤ 3 * T.r n ^ (-(2 * τ)) := by
      have : T.r n ^ (1 - 2 * τ) = T.r n * T.r n ^ (-(2 * τ)) := by
        rw [show 1 - 2 * τ = 1 + -(2 * τ) by ring, Real.rpow_add hr0, Real.rpow_one]
      calc 3 * T.r n ^ (1 - 2 * τ) / S * l = 3 * T.r n ^ (1 - 2 * τ) * (l / S) := by ring
        _ ≤ 3 * T.r n ^ (1 - 2 * τ) * (1 / T.r n) :=
            mul_le_mul_of_nonneg_left hrl' (by positivity)
        _ = 3 * T.r n ^ (-(2 * τ)) := by rw [this]; field_simp
    refine h1'.trans ?_
    have hlm : 0 < l ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hl0 _
    have hlinv : l ^ (1 / 2 : ℝ) * l ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hl0]; norm_num
    have hk2 : κ / 2 ≤ 0.0125 * τ := by linarith only [hκτ, hκ]
    have hcore : 3 * T.r n ^ (-(2 * τ)) * l ^ (1 / 2 : ℝ) ≤ T.r n ^ (0.99 * K.delta1 α) := by
      calc 3 * T.r n ^ (-(2 * τ)) * l ^ (1 / 2 : ℝ)
          ≤ 3 * T.r n ^ (-(2 * τ)) * (3 * T.r n ^ (κ / 2)) :=
            mul_le_mul_of_nonneg_left hls (by positivity)
        _ = 9 * T.r n ^ (-(2 * τ) + κ / 2) := by rw [Real.rpow_add hr0]; ring
        _ ≤ T.r n ^ τ * T.r n ^ (-(2 * τ) + κ / 2) :=
            mul_le_mul_of_nonneg_right e9 (hrpos _).le
        _ = T.r n ^ (τ + (-(2 * τ) + κ / 2)) := (Real.rpow_add hr0 _ _).symm
        _ ≤ T.r n ^ (0.99 * K.delta1 α) := hrmono _ _ (by linarith only [hk2, hδ0, ht])
    calc 3 * T.r n ^ (-(2 * τ)) = 3 * T.r n ^ (-(2 * τ)) * (l ^ (1 / 2 : ℝ) * l ^ (-(1 / 2 : ℝ))) := by
          rw [hlinv, mul_one]
      _ = (3 * T.r n ^ (-(2 * τ)) * l ^ (1 / 2 : ℝ)) * l ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcore hlm.le
  · -- (c)
    have h1 : (1 : ℝ) ≤ T.r n ^ (0.99 * K.delta1 α) :=
      Real.one_le_rpow hr (by positivity)
    have h2 : 1 / l ≤ l ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)
    calc 1 / l ≤ l ^ (-(1 / 2 : ℝ)) := h2
      _ = 1 * l ^ (-(1 / 2 : ℝ)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hl0.le _)

end IsotropicDrift.Construction

end
