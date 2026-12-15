/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.FamilyScales
public import IsotropicDrift.Proofs.UpdateWeights.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Scales.Basic

/-!
# At most `T^{3d}` weight families (Section 11)

The weight families of the substep test `𝒯^sub_{n,ν}(z)` — both types, `ν < n_sub` — form a finite
set with at most `2 A(d) T^{2d+1}` elements, `T = r_{n+1}`, hence at most `T^{3d}` at large base
scale; this is the count used in the union bound of Section 11.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **The number of weight families** (Section 11), `T = r_{n+1}`. -/
theorem weightFamilies_card_le (kit : Kit d) (hΦ : MollifierSpec kit.mollifier) (hd : 3 ≤ d)
    (p : ConstructionParams d) (n ν : ℕ) (z : Fin d → ℤ) (hν : ν + 1 ≤ nSub d)
    (hSH : 10 * d * p.rShifted (n + 1) ≤ substepScale p n (ν + 1)) :
    {a | IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a}.Finite ∧
      (({a | IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a}.ncard : ℕ) : ℝ) ≤
        2 * famA d * p.S.r (n + 1) ^ (2 * d + 1) := by
  obtain ⟨hGf, hGc⟩ := greenFamilies_finite p n ν z
  obtain ⟨hCf, hCc⟩ := currentFamilies_finite kit hΦ hd p n ν z hSH
  have hd0 : 0 < d := by omega
  obtain ⟨hA1, hA2⟩ := family_arith d (T := p.S.r (n + 1)) (S := substepScale p n (ν + 1))
    (R := workSide p n ν) (M := netParam p n ν) (q := qBase p n) (one_le_r p (n + 1))
    (one_le_substepScale p n (ν + 1)) (substepScale_le_T p n hν) (workSide_nonneg p n ν)
    (workSide_le p n ν hν) (one_le_qBase p n) (netParam_pos p n ν) (netParam_le hd0 p n ν)
    (qBase_pow_le p n)
  have hunion : {a | IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a} =
      {a | IsGreenWeight p n ν z a} ∪ {a | IsCurrentWeight p kit n ν z a} := rfl
  rw [hunion]
  refine ⟨hGf.union hCf, ?_⟩
  have h := Set.ncard_union_le {a | IsGreenWeight p n ν z a} {a | IsCurrentWeight p kit n ν z a}
  have h' : (({a | IsGreenWeight p n ν z a} ∪ {a | IsCurrentWeight p kit n ν z a}).ncard : ℝ) ≤
      ({a | IsGreenWeight p n ν z a}.ncard : ℝ) + ({a | IsCurrentWeight p kit n ν z a}.ncard : ℝ) := by
    exact_mod_cast h
  linarith

/-- **At most `T^{3d}` weight families at large base scale** (Section 11): for every `ν < n_sub`. -/
theorem weightFamilies_card_le_pow (kit : Kit d) (hΦ : MollifierSpec kit.mollifier)
    (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T =>
      ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ) (z : Fin d → ℤ), ν + 1 ≤ nSub d →
        {a | IsGreenWeight (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n ν z a ∨
            IsCurrentWeight (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) kit n ν z a}.Finite ∧
          (({a | IsGreenWeight (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) n ν z a ∨
            IsCurrentWeight (⟨K, E, α, T, η, Λ⟩ : ConstructionParams d) kit n ν z a}.ncard : ℕ) : ℝ) ≤
            (T.r (n + 1)) ^ (3 * d) := by
  have hbig : ForHierarchyScales d fun K α T => 2 * famA d ≤ T.r 0 := by
    apply forHierarchyScales_of_threshold 0
    intro K _ α hα _
    refine ⟨⌈2 * famA d⌉₊, fun T hT => ?_⟩
    have h1 : (2 * famA d) ≤ (⌈2 * famA d⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (T.mBase : ℝ) < (3 : ℝ) ^ T.mBase := by exact_mod_cast Nat.lt_pow_self (by norm_num)
    have h3 : (3 : ℝ) ^ T.mBase ≤ T.r 0 := by
      unfold ScaleParameters.r ScaleParameters.m
      have ht := hierarchy_tau_pos (K := K) hα
      have hm : T.mBase ≤ T.mShifted 2 := by
        rw [mShifted_eq_exponent]
        exact (Scales.base_add_le_exponent ht T.one_le_mBase 2).trans' (Nat.le_add_right _ _)
      exact pow_le_pow_right₀ (by norm_num) hm
    have h4 : (⌈2 * famA d⌉₊ : ℝ) ≤ T.mBase := by exact_mod_cast hT
    linarith
  refine (weights_scale_margin.and hbig).mono fun K α T ⟨hm, hb⟩ E η Λ n ν z hν => ?_
  set p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩ with hp
  obtain ⟨hf, hc⟩ := weightFamilies_card_le kit hΦ hd p n ν z hν (hm E η Λ n ν)
  refine ⟨hf, hc.trans ?_⟩
  have hT1 : 1 ≤ T.r (n + 1) := one_le_r p (n + 1)
  have hmono : T.r 0 ≤ T.r (n + 1) := by
    unfold ScaleParameters.r
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : ∀ k : ℕ, T.m 0 ≤ T.m k := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (r_mono_succ p k)
    exact this (n + 1)
  have hA : 2 * famA d ≤ T.r (n + 1) := hb.trans hmono
  calc 2 * famA d * T.r (n + 1) ^ (2 * d + 1) ≤ T.r (n + 1) * T.r (n + 1) ^ (2 * d + 1) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
    _ = T.r (n + 1) ^ (2 * d + 2) := by ring
    _ ≤ T.r (n + 1) ^ (3 * d) := pow_le_pow_right₀ hT1 (by omega)

end IsotropicDrift.Construction

end
