/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GeomCount.SphereCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The constant `J` bounds the number of separated normals

The paper (Section 7, step 4) defines `J := ⌈2(d-1)(30.1 π √d (d+1))^(d-1)⌉` and bounds the number of
unit vectors that are pairwise more than `e` apart, `e ≥ ϑ_d/(11√d)`, `ϑ_d = 1/(3(d+1))`, by it.
Annulus packing (`card_separated_on_sphere_le`) gives the smaller count
`2 d ((2+e)/e)^(d-1)`, which is at most `J` for `d ≥ 3`.
-/

public section

open Real

namespace IsotropicDrift.Foundations

/-- The constant `J` of Section 7 (a natural number). -/
noncomputable def sepNormalBound (d : ℕ) : ℕ :=
  ⌈2 * ((d : ℝ) - 1) * (30.1 * π * √(d : ℝ) * ((d : ℝ) + 1)) ^ (d - 1)⌉₊

/-- Real-valued comparison: `2 d ((2+e)/e)^(d-1) ≤ 2 (d-1) (30.1 π √d (d+1))^(d-1)` as soon as
`e ≥ ϑ_d/(11√d) = 1/(33 (d+1) √d)`. -/
theorem J_bound {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : 1 / (33 * ((d : ℝ) + 1) * √(d : ℝ)) ≤ e) :
    2 * (d : ℝ) * ((2 + e) / e) ^ (d - 1) ≤
      2 * ((d : ℝ) - 1) * (30.1 * π * √(d : ℝ) * ((d : ℝ) + 1)) ^ (d - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hs : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr hd1
  set x := ((d : ℝ) + 1) * √(d : ℝ) with hx
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith only [hd1]
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul this hs zero_le_one (by linarith only [this])
  have hxpos : 0 < x := by linarith only [hx1]
  have hepos : 0 < e := lt_of_lt_of_le (by positivity) he
  -- `2/e ≤ 66 x`
  have h2e : 2 / e ≤ 66 * x := by
    rw [div_le_iff₀ hepos]
    have h1 : 1 / (33 * ((d : ℝ) + 1) * √(d : ℝ)) = 1 / (33 * x) := by rw [hx]; ring_nf
    rw [h1, div_le_iff₀ (by positivity)] at he
    nlinarith only [he, hxpos]
  have hA : (2 + e) / e ≤ 1 + 66 * x := by
    have : (2 + e) / e = 1 + 2 / e := by field_simp; ring
    linarith only [this, h2e]
  have hApos : 0 < (2 + e) / e := by positivity
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hB : 1.4 * ((2 + e) / e) ≤ 30.1 * π * √(d : ℝ) * ((d : ℝ) + 1) := by
    have : 30.1 * π * √(d : ℝ) * ((d : ℝ) + 1) = 30.1 * π * x := by rw [hx]; ring
    rw [this]
    nlinarith only [hA, hpi, hx1, hxpos]
  have hbern : 1 + (m : ℝ) * 0.4 ≤ (1 + 0.4) ^ m := one_add_mul_le_pow (by norm_num) m
  have hpow : (1.4 * ((2 + e) / e)) ^ m ≤ (30.1 * π * √(d : ℝ) * ((d : ℝ) + 1)) ^ m :=
    pow_le_pow_left₀ (by positivity) hB m
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hdm : (d : ℝ) = m + 1 := by rw [hm]; push_cast; ring
  have hAm : 0 < ((2 + e) / e) ^ m := pow_pos hApos m
  have hd1' : d - 1 = m := by omega
  rw [hd1']
  rw [mul_pow] at hpow
  have h14 : (1 + (m : ℝ) * 0.4) ≤ (1.4 : ℝ) ^ m := by
    have : (1 + 0.4 : ℝ) = 1.4 := by norm_num
    rwa [this] at hbern
  have key : ((m : ℝ) + 1) * ((2 + e) / e) ^ m ≤ (m : ℝ) * (30.1 * π * √(d : ℝ) * ((d : ℝ) + 1)) ^ m := by
    calc ((m : ℝ) + 1) * ((2 + e) / e) ^ m
        ≤ (m : ℝ) * (1 + (m : ℝ) * 0.4) * ((2 + e) / e) ^ m := by
          apply mul_le_mul_of_nonneg_right _ hAm.le
          nlinarith only [hmr]
      _ ≤ (m : ℝ) * (1.4 : ℝ) ^ m * ((2 + e) / e) ^ m := by
          gcongr
      _ = (m : ℝ) * ((1.4 : ℝ) ^ m * ((2 + e) / e) ^ m) := by ring
      _ ≤ _ := by gcongr
  have e2 : 2 * (d : ℝ) * ((2 + e) / e) ^ m = 2 * ((m : ℝ) + 1) * ((2 + e) / e) ^ m := by
    rw [hdm]
  have e3 : (d : ℝ) - 1 = m := by linarith only [hdm]
  rw [e2, e3]
  linarith only [key]

/-- Natural-number form: the packing count is at most `J`. -/
theorem card_separated_on_sphere_le_J {d : ℕ} (hd : 3 ≤ d) {e : ℝ}
    (he1 : e ≤ 1) (he : 1 / (33 * ((d : ℝ) + 1) * √(d : ℝ)) ≤ e)
    {ι : Type*} [Fintype ι] (v : ι → PDE.Vec d) (hv : ∀ i, PDE.vecEuclideanNorm (v i) = 1)
    (hsep : Pairwise fun i j => e < PDE.vecEuclideanNorm (v i - v j)) :
    Fintype.card ι ≤ sepNormalBound d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hepos : 0 < e := lt_of_lt_of_le (by positivity) he
  have h1 := card_separated_on_sphere_le (by omega : 1 ≤ d) hepos he1 v hv hsep
  have h2 := J_bound hd he
  have h3 := Nat.le_ceil (2 * ((d : ℝ) - 1) * (30.1 * π * √(d : ℝ) * ((d : ℝ) + 1)) ^ (d - 1))
  unfold sepNormalBound
  exact Nat.cast_le.mp (h1.trans (h2.trans h3))

end IsotropicDrift.Foundations
