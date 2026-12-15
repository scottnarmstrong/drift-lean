/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DriftLimit.CubeTiling
public import Mathlib.Logic.Equiv.Fin.Basic
import IsotropicDrift.Foundations.ProbIndep.FieldSigma

/-! # Residue classes of the stage-zero tiling -/

public section

open MeasureTheory ProbabilityTheory

namespace IsotropicDrift.StageZero

variable {d : ℕ}

/-- Reindex the odd triadic tiling of Section 10 by its
positions modulo three, each with N^d tiles for N = K/3. -/
@[expose] def tileClassEquiv {q N : ℕ} (h : N * 3 = 2 * q + 1) :
    ((Fin d → Fin 3) × (Fin d → Fin N)) ≃ (Fin d → Fin (2 * q + 1)) where
  toFun p i := finCongr h (finProdFinEquiv (p.2 i, p.1 i))
  invFun j := (fun i => (finProdFinEquiv.symm ((finCongr h).symm (j i))).2,
               fun i => (finProdFinEquiv.symm ((finCongr h).symm (j i))).1)
  left_inv p := by ext i <;> simp
  right_inv j := by
    funext i
    change finCongr h (finProdFinEquiv (finProdFinEquiv.symm ((finCongr h).symm (j i)))) = j i
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Distinct cubes at the same residue in Section 10 are at least
two tile widths apart in the sup metric. -/
theorem tileClass_separated {q N : ℕ} (h : N * 3 = 2 * q + 1)
    (z : Fin d → ℤ) (m : ℕ) (k : Fin d → Fin 3) :
    Pairwise (fun j j' : Fin d → Fin N =>
      ∀ x ∈ cube (latticePoint (DriftLimit.tileCenter z m q (tileClassEquiv h (k, j)))) (3 ^ m),
      ∀ y ∈ cube (latticePoint (DriftLimit.tileCenter z m q (tileClassEquiv h (k, j')))) (3 ^ m),
      (2 : ℝ) * 3 ^ m ≤ dist x y) := by
  intro j j' hj x hx y hy
  obtain ⟨i, hi⟩ : ∃ i, j i ≠ j' i := by
    by_contra! hEq
    exact hj (funext hEq)
  let H : ℝ := 3 ^ m
  have hH : 0 < H := by dsimp [H]; positivity
  let w := latticePoint (DriftLimit.tileCenter z m q (tileClassEquiv h (k, j)))
  let w' := latticePoint (DriftLimit.tileCenter z m q (tileClassEquiv h (k, j')))
  have hcoord (u : Fin d → Fin N) :
      latticePoint (DriftLimit.tileCenter z m q (tileClassEquiv h (k, u))) i =
        (z i : ℝ) + ((k i : ℕ) + 3 * (u i : ℕ) - (q : ℝ)) * H := by
    simp [latticePoint, DriftLimit.tileCenter, tileClassEquiv, H, finProdFinEquiv_apply_val]
  obtain ⟨hx₁, hx₂⟩ : w i - H / 2 < x i ∧ x i < w i + H / 2 := hx i (Set.mem_univ i)
  obtain ⟨hy₁, hy₂⟩ : w' i - H / 2 < y i ∧ y i < w' i + H / 2 := hy i (Set.mem_univ i)
  have hw : w i = (z i : ℝ) + ((k i : ℕ) + 3 * (j i : ℕ) - (q : ℝ)) * H := hcoord j
  have hw' : w' i = (z i : ℝ) + ((k i : ℕ) + 3 * (j' i : ℕ) - (q : ℝ)) * H := hcoord j'
  refine le_trans ?_ (dist_le_pi_dist x y i)
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have hh : ((j i : ℕ) : ℝ) + 1 ≤ (j' i : ℕ) := by exact_mod_cast hlt
    have hmul := mul_le_mul_of_nonneg_right hh hH.le
    have hd : 2 * H ≤ -(x i - y i) := by
      linear_combination 3 * hmul + hx₂.le + hy₁.le + hw - hw'
    exact hd.trans (neg_le_abs _)
  · have hh : ((j' i : ℕ) : ℝ) + 1 ≤ (j i : ℕ) := by exact_mod_cast hlt
    have hmul := mul_le_mul_of_nonneg_right hh hH.le
    have hd : 2 * H ≤ x i - y i := by
      linear_combination 3 * hmul + hx₁.le + hy₂.le - hw + hw'
    exact hd.trans (le_abs_self _)

/-- The independence step in Section 10. The functions Y are
measurable in the individual tile fields at level zero. -/
theorem tileClass_independent {q N : ℕ} (h : N * 3 = 2 * q + 1)
    (z : Fin d → ℤ) (m : ℕ) (k : Fin d → Fin 3)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {η α : ℝ} (hscale : ScaleDecomposition P 1 η α a bs)
    {Y : (Fin d → Fin N) → Ω → ℝ}
    (hY : ∀ j, Measurable[fieldSigma a bs 0
      (cube (latticePoint (DriftLimit.tileCenter z m q (tileClassEquiv h (k, j)))) (3 ^ m))] (Y j)) :
    iIndepFun Y P := by
  have hh : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  exact Foundations.iIndepFun_fieldSigma hscale 0
    (by rw [pow_zero]; linarith only [hh])
    (fun j => cube (latticePoint (DriftLimit.tileCenter z m q (tileClassEquiv h (k, j)))) (3 ^ m))
    (fun _ => DriftLimit.isOpen_cube _ _) (tileClass_separated h z m k) hY

end IsotropicDrift.StageZero
