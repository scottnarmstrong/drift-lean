/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStep7.Numerics
public import IsotropicDrift.Proofs.UpdateStep7.Iterate

/-!
# `p.update`, Step 7: iterating the substep (Section 11)

The incoming bound at `ν = 0`, the one-substep statement `(e.upd.incoming)_ν ⟹ (e.upd.incoming)_{ν+1}`
for `ν < n_sub` and the arithmetic of `d_ν` give
`T ‖f_{n_sub}‖_{L̲^{2d}(W)} ≤ 2 ε_n L^{-1.7}` for every cube `W ⊆ Q_{34T}` of side `T`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction.UpdateStep7

variable {d : ℕ}

theorem incomingSide_succ (p : ConstructionParams d) (n ν : ℕ) :
    step7IncomingSide p n (ν + 1) = workSide p n ν := by
  simp [step7IncomingSide]

theorem workSide_last (hd : 0 < d) (p : ConstructionParams d) (n : ℕ) :
    workSide p n (nSub d - 1) = 34 * p.S.r (n + 1) := by
  have hN : 0 < nSub d := by unfold nSub; omega
  unfold workSide
  simp only [show nSub d - 1 + 1 = nSub d by omega, ↓reduceIte]

/-- **The iteration** (Section 11): from the bound at `ν = 0` and the one-step statement. -/
theorem incoming_final (hd : 0 < d) (p : ConstructionParams d) (n : ℕ) (z : Fin d → ℤ)
    (f : ℕ → Vec d → Vec d)
    (h0 : ∀ y : Vec d, cube y (substepScale p n 0) ⊆
        cube (latticePoint z) (step7IncomingSide p n 0) →
      ENNReal.ofReal (substepScale p n 0) *
          vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n 0)) (f 0) ≤
        ENNReal.ofReal (substepD p n 0))
    (hstep : ∀ ν < nSub d,
      (∀ y : Vec d, cube y (substepScale p n ν) ⊆
          cube (latticePoint z) (step7IncomingSide p n ν) →
        ENNReal.ofReal (substepScale p n ν) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) (f ν) ≤
          ENNReal.ofReal (substepD p n ν)) →
      ∀ y : Vec d, cube y (substepScale p n (ν + 1)) ⊆
          cube (latticePoint z) (workSide p n ν) →
        ENNReal.ofReal (substepScale p n (ν + 1)) *
            vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n (ν + 1))) (f (ν + 1)) ≤
          ENNReal.ofReal (substepD p n (ν + 1))) :
    ∀ y : Vec d, cube y (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1)) →
      ENNReal.ofReal (p.S.r (n + 1)) *
          vecAvgLpNorm (2 * d : ℕ) (cube y (p.S.r (n + 1))) (f (nSub d)) ≤
        ENNReal.ofReal (2 * p.S.eps n * p.S.bigL n ^ (-(17 / 10 : ℝ))) := by
  have hN : 0 < nSub d := by unfold nSub; omega
  have hall : ∀ k ≤ nSub d, ∀ y : Vec d, cube y (substepScale p n k) ⊆
        cube (latticePoint z) (step7IncomingSide p n k) →
      ENNReal.ofReal (substepScale p n k) *
          vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n k)) (f k) ≤
        ENNReal.ofReal (substepD p n k) := by
    intro k
    induction k with
    | zero => exact fun _ => h0
    | succ k ih =>
      intro hk
      have := hstep k (by omega) (ih (by omega))
      rwa [incomingSide_succ]
  intro y hy
  have h := hall (nSub d) le_rfl y (by
    rw [step7_substepScale_nSub hd, show nSub d = (nSub d - 1) + 1 by omega,
      incomingSide_succ, workSide_last hd]
    exact hy)
  rw [step7_substepScale_nSub hd] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  exact step7_substepD_nSub_le hd p n (one_le_bigL p n)

end IsotropicDrift.Construction.UpdateStep7

end
