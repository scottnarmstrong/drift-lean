/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Balls
import IsotropicDrift.Foundations.Scales.Entrance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The generation gap used for constitutive components

The paper, Section 7 and
Section 11. The eight-step estimate of
`l.entrance(a)` suffices for the radius ratio in this application.
-/

public section

open Filter Set
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.ConstitutiveCore

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem tau_pos (hα : 1 < α) : 0 < K.tau α := by
  unfold DimensionalConstants.tau
  exact lt_min (by norm_num)
    (lt_min (div_pos (sub_pos.mpr hα) (by norm_num)) (div_pos K.gammaA_pos (by norm_num)))

private theorem tau_le : K.tau α ≤ 1 / 128 := by
  unfold DimensionalConstants.tau
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith only [K.gammaA_le]))

private theorem mShifted_eq (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]

private theorem m_eq (S : ScaleParameters K α) (j : ℕ) :
    S.m j = Scales.exponent (K.tau α) S.mBase (j + 2) :=
  mShifted_eq S (j + 2)

private theorem m_mono (S : ScaleParameters K α) : Monotone S.m := by
  intro i j hij
  simp only [m_eq]
  exact (Scales.exponent_strictMono (tau_pos S.one_lt_alpha) (by have := S.one_le_mBase; omega)).monotone
    (Nat.add_le_add_right hij 2)

private theorem base_le_m (S : ScaleParameters K α) (j : ℕ) : S.mBase ≤ S.m j := by
  rw [m_eq]
  exact (Nat.le_add_right _ _).trans (Scales.base_add_le_exponent
    (tau_pos S.one_lt_alpha) (by have := S.one_le_mBase; omega) _)

private theorem r_eq_rpow_m (S : ScaleParameters K α) (j : ℕ) :
    S.r j = (3 : ℝ) ^ (S.m j : ℝ) :=
  (Real.rpow_natCast 3 _).symm

private theorem exponent_eight_back (S : ScaleParameters K α) (hm : 40 ≤ S.mBase)
    (j : ℕ) (hj : 9 ≤ j) :
    (1 - 4 * K.tau α) * (S.m j : ℝ) - 10 ≤ S.m (j - 8) := by
  have ht := (Scales.entrance_a (tau_pos S.one_lt_alpha) (tau_le (K := K) (α := α)) hm).2.1
    (j + 2) (by omega)
  have hi : (j + 2) - 8 = j - 8 + 2 := by omega
  have h3 : (0 : ℝ) < 3 := by norm_num
  rw [hi] at ht
  have hh := ht.1
  simp only [Scales.radius, ← m_eq, ← Real.rpow_natCast, ← Real.rpow_mul h3.le,
    ← Real.rpow_add h3] at hh
  have hh' := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mp hh
  linarith only [hh']

private theorem exponent_previous (S : ScaleParameters K α) (j : ℕ) (hj : 9 ≤ j) :
    (S.m j : ℝ) ≤ (1 + K.tau α / 2) * S.m (j - 1) + 1 := by
  have hn : j - 1 + 2 + 1 = j + 2 := by omega
  have h := (Scales.exponent_step_bounds (m₀ := S.mBase)
    (tau_pos (K := K) S.one_lt_alpha).le (j - 1 + 2)).2
  rw [hn, ← m_eq, ← m_eq] at h
  exact h.le

private theorem exponent_gap (S : ScaleParameters K α) (hm : 40 ≤ S.mBase)
    (hm' : 220 ≤ K.tau α * (S.mBase : ℝ)) (j k : ℕ)
    (hj : 9 ≤ j) (hjk : j < k) :
    -(2.25 * K.tau α) * (S.m (j - 1) : ℝ) + S.m j ≤
      -(K.tau α / 4) * (S.m 0 : ℝ) +
        (2.1 * K.tau α * (S.m (k - 1) : ℝ) + S.m (k - 9)) := by
  let τ := K.tau α
  have hτ := tau_pos (K := K) S.one_lt_alpha
  have ht := tau_le (K := K) (α := α)
  have h8 := exponent_eight_back S hm j hj
  have hprev := exponent_previous S j hj
  have hq : 2.2 * (1 + τ / 2) ≤ (2.25 : ℝ) := by
    dsimp only [τ]
    linarith only [ht]
  have hmp : 0 ≤ (S.m (j - 1) : ℝ) := Nat.cast_nonneg _
  have h22 :
      (2.2 : ℝ) * S.m j ≤ 2.25 * S.m (j - 1) + 2.2 := by
    calc
      _ ≤ 2.2 * ((1 + τ / 2) * S.m (j - 1) + 1) :=
        mul_le_mul_of_nonneg_left hprev (by norm_num)
      _ = (2.2 * (1 + τ / 2)) * S.m (j - 1) + 2.2 := by ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hq hmp) _
  have hmj : (S.mBase : ℝ) ≤ S.m j := by exact_mod_cast base_le_m S j
  have h0j : (S.m 0 : ℝ) ≤ S.m j := by exact_mod_cast m_mono S (Nat.zero_le j)
  have h1 : (S.m j : ℝ) ≤ S.m (k - 1) := by exact_mod_cast m_mono S (by omega : j ≤ k - 1)
  have h2 : (S.m (j - 8) : ℝ) ≤ S.m (k - 9) := by
    exact_mod_cast m_mono S (by omega : j - 8 ≤ k - 9)
  have hmj' := mul_le_mul_of_nonneg_left hmj hτ.le
  have h0j' := mul_le_mul_of_nonneg_left h0j hτ.le
  have h1' := mul_le_mul_of_nonneg_left h1 hτ.le
  have h22' := mul_le_mul_of_nonneg_left h22 hτ.le
  nlinarith only [h8, hm', hmj', h0j', h1', h2, h22', ht]

private theorem gammaStar_le_gHole (S : ScaleParameters K α) : gammaStar S ≤ gHole S := by
  have hRad : 1 ≤ cRad d := by
    unfold cRad
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
  have hA : 1 ≤ cAttach d := by
    unfold cAttach
    apply one_le_pow₀
    unfold mAttach
    linarith only [Real.sqrt_nonneg (2 * ((d : ℝ) + 1))]
  have hp : 0 ≤ gammaStar S := by
    unfold gammaStar ScaleParameters.r
    positivity
  unfold gHole
  have hprod := mul_nonneg (sub_nonneg.mpr hRad) (sub_nonneg.mpr hA)
  exact le_mul_of_one_le_left hp (by nlinarith only [hprod, hRad, hA])

/-- For large base exponent the expanded radii of successive generations have ratio at
most `g` (Section 7). The same choice makes
`0 ≤ g ≤ 1/100`, as needed by the component argument at Section 11. -/
theorem eventually_expanded_radius_gap (K : DimensionalConstants d) (α : ℝ) (hα : 1 < α) :
    ∀ᶠ m in atTop, ∀ S : ScaleParameters K α, S.mBase = m →
      0 ≤ gHole S ∧ gHole S ≤ 1 / 100 ∧
      ∀ (N : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S N H →
        ∀ β ∈ H, ∀ γ ∈ H, β.generation < γ.generation →
          cRad d * β.radius ≤ gHole S * (cRad d * γ.radius) := by
  let τ := K.tau α
  have hτ : 0 < τ := tau_pos hα
  let b : ℝ := (3 : ℝ) ^ (-(τ / 4))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb' : b < 1 := by
    dsimp [b]
    rw [← Real.rpow_zero (3 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [hτ])
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').const_mul
    (2 * cRad d * cAttach d)
  have hsmall : ∀ᶠ m : ℕ in atTop, 2 * cRad d * cAttach d * b ^ m < 1 / 100 := by
    rw [mul_zero] at htend
    have hlocal : ∀ᶠ t : ℝ in nhds 0, t < (1 / 100 : ℝ) := Iio_mem_nhds (by norm_num)
    exact htend.eventually hlocal
  obtain ⟨M, hM⟩ := exists_nat_ge (220 / τ)
  filter_upwards [hsmall, eventually_ge_atTop (40 : ℕ), eventually_ge_atTop M] with m hm h40 hm'
  intro S hS
  have hmS : 40 ≤ S.mBase := hS ▸ h40
  have hmt : 220 ≤ τ * (S.mBase : ℝ) := by
    have hcast : (M : ℝ) ≤ m := by exact_mod_cast hm'
    have he := (div_le_iff₀ hτ).mp (hM.trans hcast)
    rw [hS, mul_comm]
    exact he
  have hγ : gammaStar S ≤ b ^ m := by
    unfold gammaStar
    rw [r_eq_rpow_m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_natCast,
      show b ^ (m : ℝ) = (3 : ℝ) ^ ((-(τ / 4)) * m) by
        dsimp [b]; rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]]
    have hc : (m : ℝ) ≤ S.m 0 := by exact_mod_cast hS ▸ base_le_m S 0
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mpr
    have hle := mul_le_mul_of_nonpos_right hc (show -(τ / 4) ≤ 0 by linarith only [hτ])
    have hdiv : -K.tau α / 4 = -(τ / 4) := neg_div _ _
    rw [hdiv, mul_comm (-(τ / 4)) (m : ℝ)]
    exact hle
  have hA : 0 ≤ 2 * cRad d * cAttach d := by
    unfold cRad cAttach mAttach
    positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold gHole
    exact mul_nonneg hA (by unfold gammaStar ScaleParameters.r; positivity)
  · unfold gHole
    exact (mul_le_mul_of_nonneg_left hγ hA).trans hm.le
  · intro N H hH β hβ γ hγ hlt
    have hβgen := (hH.1.1 β hβ).2.1
    have hupper := (hH.2.2.1 β hβ).2
    have hlower := (hH.2.2.1 γ hγ).1
    have hcompare :
        S.r (β.generation - 1) ^ (-(2.25 * τ)) * S.r β.generation ≤
          gammaStar S * (S.r (γ.generation - 1) ^ (2.1 * τ) * S.r (γ.generation - 9)) := by
      have h3 : (0 : ℝ) < 3 := by norm_num
      simp only [gammaStar, r_eq_rpow_m, ← Real.rpow_mul h3.le, ← Real.rpow_add h3]
      apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).mpr
      have he := exponent_gap S hmS hmt β.generation γ.generation hβgen hlt
      linarith only [show
        -(2.25 * τ) * (S.m (β.generation - 1) : ℝ) + S.m β.generation ≤
          -(τ / 4) * (S.m 0 : ℝ) +
            (2.1 * τ * (S.m (γ.generation - 1) : ℝ) + S.m (γ.generation - 9)) from he]
    have hγpos : 0 ≤ gammaStar S := by unfold gammaStar ScaleParameters.r; positivity
    have hCr : 1 ≤ cRad d := by
      unfold cRad
      linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
    calc
      _ ≤ _ := hupper
      _ ≤ _ := hcompare
      _ ≤ gammaStar S * γ.radius := mul_le_mul_of_nonneg_left hlower hγpos
      _ ≤ gHole S * (cRad d * γ.radius) := by
        apply mul_le_mul (gammaStar_le_gHole S) _ (hH.1.1 γ hγ).1.le (mul_nonneg hA hγpos)
        exact le_mul_of_one_le_left (hH.1.1 γ hγ).1.le hCr

end IsotropicDrift.Foundations.ConstitutiveCore
