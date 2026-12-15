/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateWeights.GreenCell

/-!
# `greenWeight_bound` and its `x`-Lipschitz version (p.update, Step 3, Section 11)

`IsGreenWeight p n ν z a` says that `a` is a Green-difference family for some `z₀, z'` and pole
`x`; every coordinate of every cell weight is then the explicit formula `greenWeightFormula`
evaluated at `x`. The constant depends on `d` alone and the scales enter only through the
margin `10 d H ≤ S`, `H = r_{n-1}`, `S = s_{ν+1}` (`r_{n-1} ≤ s_{ν+1}/(1000)` at large base
scale, see `UpdateWeights.Scales`).
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE Foundations.NewtonGreen Foundations.NewtonForms

variable {d : ℕ} (p : ConstructionParams d)

/-- The Green-difference weight of the cell `k` (relative to the cube `z`) at the pole `x`, for
the centres `z₀, z'` (Section 11). -/
@[expose] noncomputable def greenWeightFormula (n ν : ℕ) (z z₀ z' : Fin d → ℤ) (k : Fin d → ℤ)
    (x : Vec d) : Vec d :=
  greenCellDiff (substepScale p n (ν + 1)) (p.rShifted (n + 1)) (cellCenter p n z k)
    (latticePoint z₀) (latticePoint z') x

/-- The weights of the family *Green differences* are given by `greenWeightFormula`. -/
theorem IsGreenWeight.exists_formula {n ν : ℕ} {z : Fin d → ℤ} {a : (Fin d → ℤ) → Vec d}
    (h : IsGreenWeight p n ν z a) :
    ∃ (z₀ z' : Fin d → ℤ) (x : Vec d),
      latticePoint z₀ ∈ cube (latticePoint z)
        (workSide p n ν + 1.2 * substepScale p n (ν + 1)) ∧
      vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 21 / 10 * substepScale p n (ν + 1) ∧
      x ∈ latticeNet (latticePoint z₀) (substepScale p n (ν + 1)) (substepRatio p n ν) ∧
      x ∈ euclideanClosedBall (latticePoint z₀) (2 * substepScale p n (ν + 1)) ∧
      ∀ k, a k = greenWeightFormula p n ν z z₀ z' k x := by
  obtain ⟨z₀, z', x, h1, h2, h3, h4, hk⟩ := h
  have hS : (0 : ℝ) ≤ 2 * substepScale p n (ν + 1) := by
    have := h4
    have h0 := vecEuclideanNorm_nonneg (x - latticePoint z₀)
    have : vecEuclideanNorm (x - latticePoint z₀) < 2 * substepScale p n (ν + 1) := h4
    linarith
  refine ⟨z₀, z', x, h1, by simpa [show (2.1 : ℝ) = 21 / 10 by norm_num] using h2, h3, ?_, fun k => ?_⟩
  · rw [mem_euclideanClosedBall_iff_vecEuclideanNorm_le hS]
    exact (show vecEuclideanNorm (x - latticePoint z₀) < _ from h4).le
  obtain ⟨u, u', hau, hu1, hu2, hu3, hu4⟩ := hk k
  unfold greenWeightFormula greenCellDiff
  unfold inSelector at hu1 hu2 hu3 hu4
  rw [hau]
  congr 1
  · by_cases hs : cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
        eBall (latticePoint z') (6 * substepScale p n (ν + 1) - 4 * p.rShifted (n + 1))
    · simp [hs, hu1 hs]
    · simp [hs, hu2 hs]
  · by_cases hs : cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
        eBall (latticePoint z₀) (6 * substepScale p n (ν + 1) - 4 * p.rShifted (n + 1))
    · simp [hs, hu3 hs]
    · simp [hs, hu4 hs]

theorem weights_substepScale_pos (n ν : ℕ) : 0 < substepScale p n ν := by
  unfold substepScale ScaleParameters.r
  positivity

theorem rShifted_pos (i : ℕ) : 0 < p.rShifted i := by
  unfold ConstructionParams.rShifted
  positivity

/-- **`greenWeight_bound`** (Section 11): `|a_k| ≤ C S^{1-d}` for the Green-difference weights,
`C = C(d)`, under the scale margin `10 d r_{n-1} ≤ s_{ν+1}`. -/
theorem greenWeight_bound (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ConstructionParams d) (n ν : ℕ) (z : Fin d → ℤ)
      (a : (Fin d → ℤ) → Vec d),
      10 * d * p.rShifted (n + 1) ≤ substepScale p n (ν + 1) →
      IsGreenWeight p n ν z a → ∀ k, vecEuclideanNorm (a k) ≤
        C * substepScale p n (ν + 1) ^ (1 - (d : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_greenCellDiff_bounds d hd
  refine ⟨C, hC, fun p n ν z a hSH hG k => ?_⟩
  obtain ⟨z₀, z', x, -, hz, -, hx, hak⟩ := hG.exists_formula p
  rw [hak k]
  exact (h (weights_substepScale_pos p n (ν + 1)) (rShifted_pos p (n + 1)) hSH _ _ _ hz x hx).1

/-- **The `x`-Lipschitz version of `greenWeight_bound`** (Section 11, `|∇_x a_W| ≤ C S^{-d}`): the
formula `x ↦ a_W(x)` with the centres `z₀, z'` fixed is `C S^{-d}`-Lipschitz on `B̄_{2S}(z₀)`. -/
theorem greenWeightFormula_lipschitz (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ConstructionParams d) (n ν : ℕ) (z z₀ z' : Fin d → ℤ)
      (k : Fin d → ℤ),
      10 * d * p.rShifted (n + 1) ≤ substepScale p n (ν + 1) →
      vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤
        21 / 10 * substepScale p n (ν + 1) →
      ∀ x ∈ euclideanClosedBall (latticePoint z₀) (2 * substepScale p n (ν + 1)),
      ∀ x' ∈ euclideanClosedBall (latticePoint z₀) (2 * substepScale p n (ν + 1)),
        vecEuclideanNorm (greenWeightFormula p n ν z z₀ z' k x' -
            greenWeightFormula p n ν z z₀ z' k x) ≤
          C * substepScale p n (ν + 1) ^ (-(d : ℝ)) * vecEuclideanNorm (x' - x) := by
  obtain ⟨C, hC, h⟩ := exists_greenCellDiff_bounds d hd
  refine ⟨C, hC, fun p n ν z z₀ z' k hSH hz x hx x' hx' => ?_⟩
  exact (h (weights_substepScale_pos p n (ν + 1)) (rShifted_pos p (n + 1)) hSH _ _ _ hz x hx).2 x' hx'

end IsotropicDrift.Construction

end
