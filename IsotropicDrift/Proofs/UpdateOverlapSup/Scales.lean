/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Proofs.UpdateOverlap.Iteration
public import IsotropicDrift.Proofs.UpdateOverlapSup.OneStep
import IsotropicDrift.Proofs.FixedObstacle.Scales
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The scales of the radius iteration

Section 11: with `ϱ_i = 2 - 0.2 μ^i`, `μ = 2^{-q/(2d)}`, and `N = ⌈2 log₂ (1+l)⌉`, each
step has `γ S / 2 ≥ c S (1+l)^{-q/d} ≥ s`.  Here: with the gap `g₀ = 0.2 (1-μ) (1+l)^{-q/d}`
one has `g₀ S ≳ r_n` (as `l ≥ 1`, `q ≤ d` and `S = l s_ν ≥ l r_n`), so at large base scales the
conditions of the one-step estimate (`ε ≥ r_{n-2}` and small hierarchy balls) hold for every
substep.
-/

public section

open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.UpdateOverlap

variable {d : ℕ}

/-- The smallest step `0.2 (1-μ) (1+l)^{-q/d}` of the iteration. -/
@[expose] noncomputable def ovSupGap (d : ℕ) (l : ℝ) : ℝ :=
  1 / 5 * (1 - overlapRatio ((d : ℝ) / ovSupQ d)) * (1 + l) ^ (-(1 / ((d : ℝ) / ovSupQ d)))

theorem ovSup_exponent_pos {d : ℕ} (hd : 2 ≤ d) : 0 < (d : ℝ) / ovSupQ d := by
  have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact div_pos this (ovSupQ_pos hd)

/-- The substep ratio is at least one, `s_{ν+1} = l_ν s_ν` and `s_ν ≥ r_n`. -/
theorem ovSup_substep_facts (p : ConstructionParams d) (n ν : ℕ) :
    1 ≤ substepRatio p n ν ∧
      substepScale p n (ν + 1) = substepRatio p n ν * substepScale p n ν ∧
      p.S.r n ≤ substepScale p n ν ∧ 0 < p.S.r n := by
  have hr : 0 < p.S.r n := by unfold ScaleParameters.r; positivity
  have hs : ∀ μ, 0 < substepScale p n μ := fun μ => by
    unfold substepScale; exact mul_pos hr (by positivity)
  have hmono : substepScale p n ν ≤ substepScale p n (ν + 1) := by
    unfold substepScale
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _)))) hr.le
  refine ⟨?_, ?_, ?_, hr⟩
  · unfold substepRatio
    rw [one_le_div (hs ν)]
    exact hmono
  · unfold substepRatio
    rw [div_mul_cancel₀ _ (hs ν).ne']
  · unfold substepScale
    exact le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))

/-- `g₀ S ≥ 0.1 (1-μ) r` for `S ≥ l r` and `l ≥ 1`. -/
theorem ovSup_gap_mul_ge {d : ℕ} (hd : 3 ≤ d) {l r S : ℝ} (hl : 1 ≤ l) (hr : 0 ≤ r)
    (hS : l * r ≤ S) :
    1 / 10 * (1 - overlapRatio ((d : ℝ) / ovSupQ d)) * r ≤ ovSupGap d l * S := by
  have he := ovSup_exponent_pos (d := d) (by omega)
  set e : ℝ := (d : ℝ) / ovSupQ d with hedef
  have h1 : 0 < 1 - overlapRatio e := by linarith only [overlapRatio_lt_one he]
  have hl1 : 0 < 1 + l := by linarith only [hl]
  have hinv : 1 / e ≤ 1 := by
    rw [hedef, one_div_div]
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_le_one (by linarith only [hd3])]
    linarith only [hd3, ovSupQ_lt_two (d := d) (by omega)]
  have hpow : (1 + l)⁻¹ ≤ (1 + l) ^ (-(1 / e)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hl]) (by linarith only [hinv])
  have hfrac : 1 / 2 * r ≤ (1 + l)⁻¹ * S := by
    rw [inv_mul_eq_div, le_div_iff₀ hl1]
    have h2 : r ≤ l * r := le_mul_of_one_le_left hr hl
    linarith only [h2, hS]
  have hS0 : 0 ≤ S := le_trans (mul_nonneg (by linarith only [hl]) hr) hS
  have hmain : 1 / 2 * r ≤ (1 + l) ^ (-(1 / e)) * S :=
    hfrac.trans (mul_le_mul_of_nonneg_right hpow hS0)
  unfold ovSupGap
  rw [← hedef]
  calc 1 / 10 * (1 - overlapRatio e) * r = 1 / 5 * (1 - overlapRatio e) * (1 / 2 * r) := by ring
    _ ≤ 1 / 5 * (1 - overlapRatio e) * ((1 + l) ^ (-(1 / e)) * S) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

private theorem ovSup_mShifted_step {K : DimensionalConstants d} {α : ℝ}
    (T : ScaleParameters K α) (j : ℕ) :
    (1 + K.tau α / 2) * (T.mShifted j : ℝ) ≤ T.mShifted (j + 1) := by
  rw [ScaleParameters.mShifted]
  exact Nat.le_ceil _

private theorem ovSup_mShifted_gap {K : DimensionalConstants d} {α : ℝ}
    (T : ScaleParameters K α) (n k : ℕ) (hτ : 0 < K.tau α)
    (hk : (k : ℝ) ≤ K.tau α / 2 * T.mBase) : T.mShifted n + k ≤ T.mShifted (n + 2) := by
  have hmono : ∀ j, T.mShifted j ≤ T.mShifted (j + 1) := by
    intro j
    have h1 : (T.mShifted j : ℝ) ≤ (1 + K.tau α / 2) * (T.mShifted j : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hτ])
    exact_mod_cast h1.trans (ovSup_mShifted_step T j)
  have hbase : ∀ j, T.mBase ≤ T.mShifted j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (hmono j)
  have h1 : (T.mShifted n : ℝ) + k ≤ T.mShifted (n + 1) := by
    have h := ovSup_mShifted_step T n
    have h2 : K.tau α / 2 * (T.mBase : ℝ) ≤ K.tau α / 2 * (T.mShifted n : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hbase n) (by positivity)
    linarith only [h, h2, hk]
  have h1' : T.mShifted n + k ≤ T.mShifted (n + 1) := by exact_mod_cast h1
  exact h1'.trans (hmono (n + 1))

/-- `c r_{n-2} ≤ r_n` at large base scales. -/
theorem ovSup_far_scale (c : ℝ) :
    ForHierarchyScales d fun _ _ T => ∀ n : ℕ, c * (3 : ℝ) ^ T.mShifted n ≤ T.r n := by
  apply forHierarchyScales_of_threshold 0
  intro K _ α hα _
  have hτ := hierarchy_tau_pos (K := K) hα
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c (show (1 : ℝ) < 3 by norm_num)
  refine ⟨⌈2 * (k : ℝ) / K.tau α⌉₊, fun T hT n => ?_⟩
  have hkT : (k : ℝ) ≤ K.tau α / 2 * T.mBase := by
    have h : 2 * (k : ℝ) / K.tau α ≤ (T.mBase : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hT)
    rw [div_le_iff₀ hτ] at h
    linarith only [h]
  have hgap := ovSup_mShifted_gap T n k hτ hkT
  have hr : T.r n = (3 : ℝ) ^ T.mShifted (n + 2) := rfl
  rw [hr]
  calc c * (3 : ℝ) ^ T.mShifted n ≤ (3 : ℝ) ^ k * (3 : ℝ) ^ T.mShifted n :=
        mul_le_mul_of_nonneg_right hk.le (by positivity)
    _ = (3 : ℝ) ^ (T.mShifted n + k) := by rw [← pow_add, Nat.add_comm]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hgap

/-- **The scale conditions of the iteration** (Section 11) at large base scales. -/
theorem ovSup_scales (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (n ν : ℕ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      let g₀ := ovSupGap d (substepRatio p n ν)
      9 * (3 : ℝ) ^ T.mShifted n ≤ g₀ * S / 2 ∧ (3 : ℝ) ^ T.mShifted n ≤ S / 10 ∧
        ∀ H : Set (Label d), IsAdmissibleHierarchy T n H →
          ∀ β ∈ H, ovSupRadConst d * β.radius ≤ g₀ * S / 18 := by
  have he := ovSup_exponent_pos (d := d) (by omega)
  set c : ℝ := 1 / 10 * (1 - overlapRatio ((d : ℝ) / ovSupQ d)) with hc
  have hc0 : 0 < c := by
    rw [hc]
    have : 0 < 1 - overlapRatio ((d : ℝ) / ovSupQ d) := by
      linarith only [overlapRatio_lt_one he]
    positivity
  have hcR : 0 < cRad d := cRad_pos d
  have hcA : 0 < cAttach d := lt_of_lt_of_le one_pos (one_le_cAttach d)
  have hη := ovSup_etaExt_pos hd
  have hRC : 0 < ovSupRadConst d := by
    unfold ovSupRadConst
    have := inv_pos.mpr hη
    positivity
  refine ForHierarchyScales.mono (ForHierarchyScales.and
    (ovSup_far_scale (d := d) (max (18 / c) 10))
    (holeScale_small (d := d) (e := c / (18 * ovSupRadConst d))
      (div_pos hc0 (mul_pos (by norm_num) hRC)))) ?_
  intro K α T ⟨hfar, hsmall⟩ E η Λ n ν p S g₀
  obtain ⟨hl, hSl, hrs, hr⟩ := ovSup_substep_facts p n ν
  set l := substepRatio p n ν with hldef
  have hlS : l * T.r n ≤ S := by
    show l * T.r n ≤ substepScale p n (ν + 1)
    rw [hSl]
    exact mul_le_mul_of_nonneg_left hrs (by linarith only [hl])
  have hrS : T.r n ≤ S := (le_mul_of_one_le_left hr.le hl).trans hlS
  have hgS : c * T.r n ≤ g₀ * S := ovSup_gap_mul_ge hd hl hr.le hlS
  have h3 : (0 : ℝ) < 3 ^ T.mShifted n := by positivity
  refine ⟨?_, ?_, fun H hH β hβ => ?_⟩
  · have h := (mul_le_mul_of_nonneg_right (le_max_left (18 / c) 10) h3.le).trans (hfar n)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0] at h
    linarith only [h, hgS]
  · have h := (mul_le_mul_of_nonneg_right (le_max_right (18 / c) 10) h3.le).trans (hfar n)
    linarith only [h, hrS]
  · have hrad := label_radius_le_stage_mul T hH hβ
    have hβ0 : 0 < β.radius := (hH.1.1 β hβ).1
    have hcR1 : 1 ≤ cRad d := by
      unfold cRad
      linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12) d]
    have hgen := (stage_radius_strictMono T).monotone (hH.1.1 β hβ).2.2
    have hγ0 := gammaStar_pos T
    have hγg : gammaStar T ≤ gHole T := by
      unfold gHole
      refine le_mul_of_one_le_left hγ0.le ?_
      have h1 : 1 ≤ cRad d * cAttach d :=
        one_le_mul_of_one_le_of_one_le hcR1 (one_le_cAttach d)
      linarith only [h1]
    have hβr : β.radius ≤ c / (18 * ovSupRadConst d) * T.r n :=
      calc β.radius ≤ cRad d * β.radius := le_mul_of_one_le_left hβ0.le hcR1
        _ ≤ gammaStar T * T.r β.generation := hrad
        _ ≤ c / (18 * ovSupRadConst d) * T.r n :=
            mul_le_mul (hγg.trans hsmall.1.le) hgen (stage_radius_pos T _).le
              (div_pos hc0 (mul_pos (by norm_num) hRC)).le
    calc ovSupRadConst d * β.radius
        ≤ ovSupRadConst d * (c / (18 * ovSupRadConst d) * T.r n) :=
          mul_le_mul_of_nonneg_left hβr hRC.le
      _ = c * T.r n / 18 := by field_simp
      _ ≤ g₀ * S / 18 := by linarith only [hgS]

end IsotropicDrift.UpdateOverlap

end
