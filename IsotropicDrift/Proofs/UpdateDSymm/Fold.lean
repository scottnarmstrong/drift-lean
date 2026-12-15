/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCovarianceClose.Basics

/-!
# The even reflection into a cube commutes with the motions (Section 11)

`foldCube_move`: the even reflection `foldCube x s` of `ℝ^d` into the cube `x + s □₀`, which is the
datum of the free fill of Section 11, satisfies `foldCube (T x) s (T y) = T (foldCube x s y)` for every
motion `T : y ↦ O y + z` (signed permutation `O`, integer `z`). The one-dimensional facts are the
translation and the reflection `t ↦ -t` of `foldInterval`.
-/

public section

namespace IsotropicDrift.UpdateCovariance

open IsotropicDrift.Construction PDE

variable {d : ℕ}

theorem foldInterval_add (a b t e : ℝ) :
    foldInterval (a + e) (b + e) (t + e) = foldInterval a b t + e := by
  unfold foldInterval
  simp only [add_sub_add_right_eq_sub]
  ring

private theorem fold_core (L u : ℝ) (hL : 0 < L) :
    min ((L - u) - 2 * L * ⌊(L - u) / (2 * L)⌋) (2 * L - ((L - u) - 2 * L * ⌊(L - u) / (2 * L)⌋)) =
      L - min (u - 2 * L * ⌊u / (2 * L)⌋) (2 * L - (u - 2 * L * ⌊u / (2 * L)⌋)) := by
  have h2L : 0 < 2 * L := by linarith only [hL]
  set k := ⌊u / (2 * L)⌋ with hk
  have h1 : (k : ℝ) ≤ u / (2 * L) := Int.floor_le _
  have h2 : u / (2 * L) < k + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2L] at h1
  rw [div_lt_iff₀ h2L] at h2
  by_cases hr : u - 2 * L * k ≤ L
  · have hf : ⌊(L - u) / (2 * L)⌋ = -k := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · rw [le_div_iff₀ h2L]; linarith only [hr]
      · rw [div_lt_iff₀ h2L]; linarith only [h1, hL]
    rw [hf]
    push_cast
    rw [min_eq_left (by linarith only [h1, hr, hL]), min_eq_left (by linarith only [h1, hr, hL])]
    ring
  · have hr' : L < u - 2 * L * k := not_le.mp hr
    have hf : ⌊(L - u) / (2 * L)⌋ = -k - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · rw [le_div_iff₀ h2L]; linarith only [h2, hL]
      · rw [div_lt_iff₀ h2L]; linarith only [hr']
    rw [hf]
    push_cast
    rw [min_eq_right (by linarith only [h2, hr', hL]), min_eq_right (by linarith only [h2, hr', hL])]
    ring

theorem foldInterval_neg (a b t : ℝ) (hab : a < b) :
    foldInterval (-b) (-a) (-t) = -foldInterval a b t := by
  have hL : 0 < b - a := by linarith only [hab]
  have e1 : -t - -b = (b - a) - (t - a) := by ring
  have e2 : -a - -b = b - a := by ring
  have h := fold_core (b - a) (t - a) hL
  unfold foldInterval
  rw [e1, e2, h]
  ring

private theorem fold_affine (σ e c s t : ℝ) (hs : 0 < s) (hσ : σ = 1 ∨ σ = -1) :
    foldInterval (σ * c + e - s / 2) (σ * c + e + s / 2) (σ * t + e) =
      σ * foldInterval (c - s / 2) (c + s / 2) t + e := by
  rcases hσ with h | h
  · subst h
    have h1 : 1 * c + e - s / 2 = (c - s / 2) + e := by ring
    have h2 : 1 * c + e + s / 2 = (c + s / 2) + e := by ring
    rw [h1, h2, one_mul t, foldInterval_add, one_mul]
  · subst h
    have h1 : -1 * c + e - s / 2 = -(c + s / 2) + e := by ring
    have h2 : -1 * c + e + s / 2 = -(c - s / 2) + e := by ring
    have h3 : -1 * t + e = -t + e := by ring
    rw [h1, h2, h3, foldInterval_add, foldInterval_neg _ _ _ (by linarith only [hs])]
    ring

namespace UpdCovMotion

variable (g : UpdCovMotion d)

/-- The even reflection into a cube commutes with every motion (Section 11). -/
theorem foldCube_move (x : Vec d) {s : ℝ} (hs : 0 < s) (y : Vec d) :
    foldCube (g.T x) s (g.T y) = g.T (foldCube x s y) := by
  funext i'
  obtain ⟨i, rfl⟩ := g.perm.surjective i'
  rw [g.coord_T]
  change foldInterval (g.T x (g.perm i) - s / 2) (g.T x (g.perm i) + s / 2) (g.T y (g.perm i)) =
    g.sgn i * foldInterval (x i - s / 2) (x i + s / 2) (y i) + (g.z (g.perm i) : ℝ)
  rw [g.coord_T, g.coord_T]
  exact fold_affine _ _ _ _ _ hs (g.sgn_cases i)

end UpdCovMotion

end IsotropicDrift.UpdateCovariance

end
