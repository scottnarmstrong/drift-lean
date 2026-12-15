/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.HierarchyFacts
import IsotropicDrift.Proofs.Hierarchy.Window
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation of rescaled balls
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem cRad_ge_one (d : ℕ) : 1 ≤ cRad d := by
  unfold cRad
  have : (0 : ℝ) ≤ 12 ^ d := by positivity
  linarith only [this]

private theorem radius_strictMono (S : ScaleParameters K α) : StrictMono S.r := by
  intro i j hij
  simp only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent]
  apply pow_lt_pow_right₀ (by norm_num)
  exact Scales.exponent_strictMono (hierarchy_tau_pos S.one_lt_alpha) S.one_le_mBase
    (Nat.add_lt_add_right hij 2)

private theorem lower_window_mono (S : ScaleParameters K α) :
    Monotone (fun k => S.r (k - 1) ^ (2.1 * K.tau α) * S.r (k - 9)) := by
  intro i j hij
  have hτ : 0 < K.tau α := hierarchy_tau_pos S.one_lt_alpha
  have hr (k : ℕ) : 0 ≤ S.r k := by unfold ScaleParameters.r; positivity
  exact mul_le_mul
    (Real.rpow_le_rpow (hr _) ((radius_strictMono S).monotone (Nat.sub_le_sub_right hij 1))
      (by positivity))
    ((radius_strictMono S).monotone (Nat.sub_le_sub_right hij 9))
    (hr _) (Real.rpow_nonneg (hr _) _)

private theorem window_factor_le_gamma (S : ScaleParameters K α) (k : ℕ)
    (hbase : 8 / (0.1 * K.tau α) ≤ (S.mBase : ℝ)) :
    (3 : ℝ) ^ (8 : ℝ) * S.r (k - 9) ^ (-0.35 * K.tau α) ≤ gammaStar S := by
  have hτ : 0 < K.tau α := hierarchy_tau_pos S.one_lt_alpha
  have h0 := Scales.base_add_le_exponent hτ S.one_le_mBase 2
  have hm := (Scales.exponent_strictMono hτ S.one_le_mBase).monotone
    (show 2 ≤ k - 9 + 2 by omega)
  have h₁ : (S.mBase : ℝ) ≤ Scales.exponent (K.tau α) S.mBase 2 := by
    exact_mod_cast (Nat.le_add_right _ _).trans h0
  have h₂ : (Scales.exponent (K.tau α) S.mBase 2 : ℝ) ≤
      Scales.exponent (K.tau α) S.mBase (k - 9 + 2) := by exact_mod_cast hm
  have h₃ := (div_le_iff₀ (show 0 < 0.1 * K.tau α by positivity)).mp (hbase.trans h₁)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 0.35 * K.tau α by positivity)
  have hp : (0 : ℝ) < 3 := by norm_num
  simp only [gammaStar, ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent,
    Nat.zero_add, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h₃, h₄])

private theorem shifted_distance (x x' z z' : PDE.Vec d) :
    PDE.vecEuclideanNorm (x - x') ≤ PDE.vecEuclideanNorm (z - z') +
      PDE.vecEuclideanNorm (z - x) + PDE.vecEuclideanNorm (z' - x') := by
  have he : x - x' = ((z - z') + (x - z)) + (z' - x') := by abel
  conv_lhs => rw [he]
  rw [PDE.vecEuclideanNorm_sub_comm z x]
  exact (PDE.vecEuclideanNorm_add_le _ _).trans
    (add_le_add (PDE.vecEuclideanNorm_add_le _ _) le_rfl)

/-- A uniform base threshold for both separation bounds. -/
theorem hierarchy_separation_threshold (hd : 3 ≤ d)
    (hSep : 2 * cRad d * cAttach d ≤ K.rSep) :
    ∃ N : ℕ, ∀ S : ScaleParameters K α, N ≤ S.mBase →
      ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cRad d * cAttach d → ∀ L : Set (LBall d), IsRescaledList H A L →
      (∀ c ∈ L, ∀ c' ∈ L, c.label.generation < c'.label.generation →
        c.radius ≤ gHole S * c'.radius) ∧
      ∀ c ∈ L, ∀ c' ∈ L, c.label ≠ c'.label → c.label.generation = c'.label.generation →
        (K.rSep / A - 1) * (c.radius + c'.radius) ≤
          PDE.vecEuclideanNorm (c.center - c'.center) := by
  let T := 8 / (0.1 * K.tau α)
  refine ⟨⌈T⌉₊, ?_⟩
  intro S hS n H hH A hA hAmax L hL
  have hbase : T ≤ (S.mBase : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast hS)
  have hc : 0 < cRad d := lt_of_lt_of_le zero_lt_one (cRad_ge_one d)
  have hC : 0 < cAttach d :=
    hc.trans ((cRad_lt_mAttach_pow_lt_cAttach hd).1.trans (cRad_lt_mAttach_pow_lt_cAttach hd).2)
  have hApos : 0 < A := zero_lt_one.trans_le hA
  constructor
  · intro c hcL c' hc'L hlt
    obtain ⟨hcH, _, hrc, _⟩ := hL.2 c hcL
    obtain ⟨hc'H, hrc', _, _⟩ := hL.2 c' hc'L
    have hrad := hH.1.1 _ hcH
    have hrad' := hH.1.1 _ hc'H
    have hk := hrad.2.1
    have hγ : 0 ≤ gammaStar S := by
      unfold gammaStar ScaleParameters.r
      positivity
    have hwin := hierarchy_next_window S _ hk
    have hmono := lower_window_mono S (show c.label.generation + 1 ≤ c'.label.generation by omega)
    dsimp only at hmono
    rw [show c.label.generation + 1 - 1 = c.label.generation by omega,
      show c.label.generation + 1 - 9 = c.label.generation - 8 by omega] at hmono
    have hlow := hmono.trans (hH.2.2.1 _ hc'H).1
    have hfac := window_factor_le_gamma S c.label.generation hbase
    have hfac_nonneg : 0 ≤ (3 : ℝ) ^ (8 : ℝ) *
        S.r (c.label.generation - 9) ^ (-0.35 * K.tau α) := by
      unfold ScaleParameters.r
      positivity
    have hsmall : c.label.radius ≤ gammaStar S * c'.label.radius := calc
      _ ≤ cRad d * c.label.radius := le_mul_of_one_le_left hrad.1.le (cRad_ge_one d)
      _ ≤ _ := (hH.2.2.1 _ hcH).2
      _ ≤ _ := hwin
      _ ≤ _ := mul_le_mul hfac hlow
        (by unfold ScaleParameters.r; positivity) hγ
    have hg : 0 ≤ gHole S := by unfold gHole; positivity
    calc
      _ ≤ A * c.label.radius := hrc
      _ ≤ A * (gammaStar S * c'.label.radius) := mul_le_mul_of_nonneg_left hsmall hApos.le
      _ ≤ (2 * cRad d * cAttach d) * (gammaStar S * c'.label.radius) :=
        mul_le_mul_of_nonneg_right hAmax (mul_nonneg hγ hrad'.1.le)
      _ = gHole S * c'.label.radius := by unfold gHole; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrc' hg
  · intro c hcL c' hc'L hne heq
    obtain ⟨hcH, _, hrc, hshift⟩ := hL.2 c hcL
    obtain ⟨hc'H, _, hrc', hshift'⟩ := hL.2 c' hc'L
    have hsep := hH.2.1 _ hcH _ hc'H hne heq
    have hdist := hsep.trans (shifted_distance c.label.center c'.label.center c.center c'.center)
    have hcoef : 0 ≤ K.rSep / A - 1 := sub_nonneg.mpr
      ((le_div_iff₀ hApos).2 (by simpa only [one_mul] using hAmax.trans hSep))
    calc
      _ ≤ (K.rSep / A - 1) * (A * c.label.radius + A * c'.label.radius) :=
        mul_le_mul_of_nonneg_left (add_le_add hrc hrc') hcoef
      _ = K.rSep * (c.label.radius + c'.label.radius) -
          (A * c.label.radius + A * c'.label.radius) := by field_simp
      _ ≤ _ := by linarith only [hdist, hshift, hshift']

/-- **`l.hierarchy`(a)** (Section 7). -/
theorem hierarchy_separation (hd : 3 ≤ d) :
    ForHierarchyScales d fun K _ S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H →
      ∀ A : ℝ, 1 ≤ A → A ≤ 2 * cRad d * cAttach d → ∀ L : Set (LBall d), IsRescaledList H A L →
      (∀ c ∈ L, ∀ c' ∈ L, c.label.generation < c'.label.generation →
        c.radius ≤ gHole S * c'.radius) ∧
      ∀ c ∈ L, ∀ c' ∈ L, c.label ≠ c'.label → c.label.generation = c'.label.generation →
        (K.rSep / A - 1) * (c.radius + c'.radius) ≤
          PDE.vecEuclideanNorm (c.center - c'.center) := by
  apply forHierarchyScales_of_threshold (2 * cRad d * cAttach d)
  exact fun _ hSep _ _ _ => hierarchy_separation_threshold hd hSep

end IsotropicDrift.Construction

end
