/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
import IsotropicDrift.Proofs.UpdateCells.Scales
import IsotropicDrift.Proofs.UpdateRecords.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Excess.ScaleGeometry
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Params.Absorption
import IsotropicDrift.Foundations.Scales.Entrance

/-!
# The scales of the comparison step (Section 11)

With `r = r_n`, `H = r_{n-1}` (`p.rShifted (n+1)`) and `S = s_{ν+1}`, for a large base scale:
`r ≤ S`, `1000 H ≤ S`, `H/S ≤ r^{-0.4τ}`, `N_{n+8} H/S ≤ r^{-0.4τ}` (Section 11), every label of an
admissible hierarchy has `r̂_β ≤ H/10⁶` and `r̂_β ≤ 3 r^{1-2τ}`, and `r^{1-τ} ≤ H`.
-/

public section

open Set Filter PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ}

private theorem cmp_exponent_step {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (n : ℕ) :
    (1 + K.tau α / 2) * (S.mShifted (n + 1) : ℝ) ≤ S.mShifted (n + 2) ∧
      (S.mShifted (n + 2) : ℝ) ≤ (1 + K.tau α / 2) * S.mShifted (n + 1) + 1 := by
  have h := Scales.exponent_step_bounds (m₀ := S.mBase)
    (K.tau_pos S.one_lt_alpha).le (n + 1)
  rw [← Construction.mShifted_eq_exponent S, ← Construction.mShifted_eq_exponent S] at h
  exact ⟨h.1, h.2.le⟩

private theorem cmp_substepScale_ge (p : ConstructionParams d) (n ν : ℕ) :
    p.S.r n ≤ substepScale p n ν := by
  unfold substepScale
  refine le_mul_of_one_le_right ?_ (one_le_pow₀ (by norm_num))
  unfold ScaleParameters.r
  positivity

private theorem cmp_rpow_three (m : ℕ) (a : ℝ) :
    ((3 : ℝ) ^ m) ^ a = (3 : ℝ) ^ ((m : ℝ) * a) := by
  rw [← Real.rpow_natCast 3 m, ← Real.rpow_mul (by norm_num)]

/-- The scale relations of the comparison step, at all large base scales. -/
theorem exists_cmpScale_threshold {K : DimensionalConstants d} {α : ℝ} (hd : 3 ≤ d)
    (hα : 1 < α) :
    ∃ M : ℕ, ∀ S : ScaleParameters K α, M ≤ S.mBase →
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
        let p : ConstructionParams d := ⟨K, E, α, S, η, Λ⟩
        let H := p.rShifted (n + 1)
        let s := substepScale p n (ν + 1)
        0 < H ∧ 0 < s ∧ S.r n ≤ s ∧ 1000 * H ≤ s ∧
          H / s ≤ S.r n ^ (-(0.4 * K.tau α)) ∧
          (S.capN (n + 8) : ℝ) * H / s ≤ S.r n ^ (-(0.4 * K.tau α)) ∧
          S.r n ^ (1 - K.tau α) ≤ H ∧
          ∀ H' : Set (Label d), IsAdmissibleHierarchy S n H' → ∀ β ∈ H',
            cRad d * β.radius ≤ H / 10 ^ 6 ∧
              cRad d * β.radius ≤ 3 * S.r n ^ (1 - 2 * K.tau α) := by
  have ht := K.tau_pos hα
  have ht' : K.tau α ≤ 1 / 128 := by
    unfold DimensionalConstants.tau
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (by linarith only [K.gammaA_le]))
  obtain ⟨M₁, h₁⟩ := UpdateRecords.scale_margins K hd hα
  obtain ⟨M₂, h₂⟩ := UpdateCells.exists_cell_radius_threshold (K := K) hα
  obtain ⟨M₃, h₃⟩ := ScaleParameters.eventually_const_le_r_rpow K hα 1000
    (show 0 < 0.4 * K.tau α by positivity)
  obtain ⟨M₄, h₄⟩ := exists_nat_ge (2 / K.tau α)
  refine ⟨max M₁ (max M₂ (max M₃ (max M₄ 40))), fun S hS E η Λ n ν => ?_⟩
  obtain ⟨hM₁, hM₂, hM₃, hM₄, h40⟩ := by simpa only [max_le_iff] using hS
  intro p H s
  obtain ⟨-, hcap, -⟩ := h₁ S hM₁
  have hH : H = (3 : ℝ) ^ S.mShifted (n + 1) := rfl
  have hr : S.r n = (3 : ℝ) ^ S.mShifted (n + 2) := rfl
  have hHpos : 0 < H := by rw [hH]; positivity
  have hrpos : 0 < S.r n := by rw [hr]; positivity
  have hr1 : 1 ≤ S.r n := by rw [hr]; exact one_le_pow₀ (by norm_num)
  have hrs : S.r n ≤ s := cmp_substepScale_ge p n (ν + 1)
  have hspos : 0 < s := hrpos.trans_le hrs
  have hstep := cmp_exponent_step S n
  have h3 : (1 : ℝ) < 3 := by norm_num
  set a : ℝ := (S.mShifted (n + 1) : ℝ) with ha
  set b : ℝ := (S.mShifted (n + 2) : ℝ) with hb
  have ha0 : 0 ≤ a := by rw [ha]; exact Nat.cast_nonneg _
  have hHr : H = (3 : ℝ) ^ a := by rw [hH, ha, Real.rpow_natCast]
  have hrr : S.r n = (3 : ℝ) ^ b := by rw [hr, hb, Real.rpow_natCast]
  have hpow (c : ℝ) : S.r n ^ c = (3 : ℝ) ^ (b * c) := by
    rw [hrr, ← Real.rpow_mul (by norm_num)]
  -- `H ≤ r^{1 - c τ}` for `c ≤ 0.47`
  have hHle (c : ℝ) (hc : c ≤ 0.47) : H ≤ S.r n ^ (1 - c * K.tau α) := by
    rw [hHr, hpow]
    refine (Real.rpow_le_rpow_left_iff h3).mpr ?_
    have h1 := hstep.1
    have h2 : c * K.tau α ≤ 0.47 * K.tau α := mul_le_mul_of_nonneg_right hc ht.le
    have hc0 : 0 ≤ 1 - c * K.tau α := by linarith only [h2, ht']
    have hc' : (1 : ℝ) ≤ (1 + K.tau α / 2) * (1 - c * K.tau α) := by
      have h3' : (1 : ℝ) ≤ (1 + K.tau α / 2) * (1 - 0.47 * K.tau α) := by
        nlinarith only [ht, ht']
      exact h3'.trans (mul_le_mul_of_nonneg_left (by linarith only [h2])
        (by linarith only [ht]))
    calc a = 1 * a := (one_mul a).symm
      _ ≤ ((1 + K.tau α / 2) * (1 - c * K.tau α)) * a := mul_le_mul_of_nonneg_right hc' ha0
      _ = ((1 + K.tau α / 2) * a) * (1 - c * K.tau α) := by ring
      _ ≤ b * (1 - c * K.tau α) := mul_le_mul_of_nonneg_right h1 hc0
  have hHs (c : ℝ) (hc : c ≤ 0.47) : H / s ≤ S.r n ^ (-(c * K.tau α)) := by
    rw [div_le_iff₀ hspos]
    refine (hHle c hc).trans ?_
    rw [sub_eq_neg_add, Real.rpow_add hrpos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hrs (Real.rpow_nonneg hrpos.le _)
  have h1000 : 1000 * H ≤ s := by
    have h := h₃ S hM₃ n
    have h' := hHs 0.4 (by norm_num)
    rw [div_le_iff₀ hspos, Real.rpow_neg hrpos.le, inv_mul_eq_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hrpos _)] at h'
    refine le_trans ?_ h'
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_right h hHpos.le
  have hN : (S.capN (n + 8) : ℝ) * H / s ≤ S.r n ^ (-(0.4 * K.tau α)) := by
    have hNr : (S.capN (n + 8) : ℝ) ≤ S.r n ^ (0.05 * K.tau α) := by
      have h := hcap n
      have hs1 : (1 : ℝ) ≤ 2000 * Real.sqrt d := by
        have := UpdateRecords.sqrt_one_le (show 1 ≤ d by omega)
        linarith only [this]
      refine (le_mul_of_one_le_left (Nat.cast_nonneg _) hs1).trans (h.trans ?_)
      refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
      have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hd3 ht.le
      linarith only [this, ht]
    have h' := hHs 0.45 (by norm_num)
    rw [mul_div_assoc]
    refine (mul_le_mul hNr h' (div_nonneg hHpos.le hspos.le)
      (Real.rpow_nonneg hrpos.le _)).trans (le_of_eq ?_)
    rw [← Real.rpow_add hrpos]
    congr 1
    ring
  have hrH : S.r n ^ (1 - K.tau α) ≤ H := by
    rw [hHr, hpow]
    refine (Real.rpow_le_rpow_left_iff h3).mpr ?_
    have h2 := hstep.2
    have hbig : 2 ≤ K.tau α * a := by
      have hm : (M₄ : ℝ) ≤ a := by
        have h : M₄ ≤ S.mShifted (n + 1) := by
          rw [Construction.mShifted_eq_exponent]
          exact hM₄.trans ((Nat.le_add_right _ _).trans
            (Scales.base_add_le_exponent ht S.one_le_mBase (n + 1)))
        rw [ha]
        exact_mod_cast h
      have := (div_le_iff₀ ht).mp (h₄.trans hm)
      rwa [mul_comm] at this
    have hprod : (1 + K.tau α / 2) * (1 - K.tau α) ≤ 1 - K.tau α / 2 := by
      nlinarith only [ht, ht']
    have h1t : 0 ≤ 1 - K.tau α := by linarith only [ht']
    calc b * (1 - K.tau α) ≤ ((1 + K.tau α / 2) * a + 1) * (1 - K.tau α) :=
          mul_le_mul_of_nonneg_right h2 h1t
      _ = ((1 + K.tau α / 2) * (1 - K.tau α)) * a + (1 - K.tau α) := by ring
      _ ≤ (1 - K.tau α / 2) * a + 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hprod ha0) (by linarith only [ht])
      _ ≤ a := by linarith only [hbig]
  refine ⟨hHpos, hspos, hrs, h1000, hHs 0.4 (by norm_num), hN, hrH,
    fun H' hadm β hβ => ⟨h₂ S hM₂ n H' hadm β hβ, ?_⟩⟩
  have hgen := (hadm.1.1 β hβ).2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hrad := Construction.label_expanded_radius_le S h40 hadm hβ
  have hk : S.r k = H := rfl
  rw [hk] at hrad
  refine hrad.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [hHr, ← Real.rpow_mul (by norm_num), hpow]
  refine (Real.rpow_le_rpow_left_iff h3).mpr ?_
  have h1 := hstep.1
  have h2t : 0 ≤ 1 - 2 * K.tau α := by linarith only [ht']
  have hprod : 1 - 1.75 * K.tau α ≤ (1 + K.tau α / 2) * (1 - 2 * K.tau α) := by
    nlinarith only [ht, ht']
  calc a * (1 - 1.75 * K.tau α)
      ≤ a * ((1 + K.tau α / 2) * (1 - 2 * K.tau α)) := mul_le_mul_of_nonneg_left hprod ha0
    _ = ((1 + K.tau α / 2) * a) * (1 - 2 * K.tau α) := by ring
    _ ≤ b * (1 - 2 * K.tau α) := mul_le_mul_of_nonneg_right h1 h2t

end IsotropicDrift.UpdateCompetitor
