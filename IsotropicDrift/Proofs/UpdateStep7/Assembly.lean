/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStep7.Core
public import IsotropicDrift.Proofs.UpdateStep7.Thresholds
public import IsotropicDrift.Proofs.UpdateStep7.FinalNumeric
public import IsotropicDrift.Proofs.UpdateBoundsA.Main
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.UpdateRecords.Prefix

/-!
# `p.update`, Step 7: the numerical premises as eventual statements (Section 11)

At a large base scale, for every `n`: `η ≤ 1`, `3^{⌊Δ/n_sub⌋} ≥ 20 n_sub`, `2 d C_b ≤ 9·10⁻¹⁰ r^{12τ}`
and the last numerical chain (`final_numeric`) for a constant `C`; and the balls of the holes.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace IsotropicDrift.Construction.UpdateStep7

variable {d : ℕ}

/-- The numerical premises of Step 7, for `C` given before the scales. -/
theorem step7_numerics (hd : 3 ≤ d) (C : ℝ) :
    BAt d fun K E α S η =>
      (0 < η ∧ η < K.c0) ∧
      (∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
        eBall D.rootCenter D.rootRadius ⊆ D.carrier) ∧
      (∀ n : ℕ, 20 * (nSub d : ℝ) ≤ (3 : ℝ) ^ ((S.m (n + 1) - S.m n) / nSub d)) ∧
      (∀ n : ℕ, 2 * d * E.cDrift ≤ 9 / 10 ^ 10 * S.r n ^ (12 * K.tau α)) ∧
      (∀ n : ℕ, 12 * S.eps n * S.bigL n ^ (-(17 / 10 : ℝ)) +
        12 * E.cDepth ^ (n + 1) * Mraw S n * S.eps n * S.bigL n ^ (-(1 / 4 : ℝ)) +
        ((16 + 6 * |C|) * E.cDrift) * (E.cDepth ^ (n + 1)) ^ 2 * η * S.bigL n *
          S.r n ^ (1 - α + 5 * K.delta1 α) ≤
        1 / 2 * S.eps (n + 1) * S.bigL (n + 1) ^ (-(5 / 4 : ℝ))) := by
  have hd0 : 0 < d := by omega
  have h1 : BAt d fun K _ _ _ η => 0 < η ∧ η < K.c0 := BAt.eta
  have h2 : BAt d fun K _ α S _ => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
        eBall D.rootCenter D.rootRadius ⊆ D.carrier :=
    BAt.mono (BAt.of_hierarchy (hole_roots hd)) fun K E α S η h n H hH D hD => (h n H hH D hD).2.2.1
  have h3 : BAt d fun K _ α S _ => ∀ n : ℕ,
      20 * (nSub d : ℝ) ≤ (3 : ℝ) ^ ((S.m (n + 1) - S.m n) / nSub d) :=
    BAt.of_threshold fun K E α hα => (step_ratio_threshold hd0 K α hα).imp fun M hM S hS η => hM S hS
  have h4 : BAt d fun K E α S _ => ∀ n : ℕ,
      2 * d * E.cDrift ≤ 9 / 10 ^ 10 * S.r n ^ (12 * K.tau α) :=
    BAt.of_threshold fun K E α hα => (drift_threshold K E α hα).imp fun M hM S hS η => hM S hS
  have h5 : BAt d fun K E α S _ => ∀ n : ℕ,
      10 ^ 8 * (|(16 + 6 * |C|) * E.cDrift| + 1) ≤ S.r n ^ (K.tau α / 2) :=
    BAt.of_threshold fun K E α hα =>
      (rpow_threshold K α hα (10 ^ 8 * (|(16 + 6 * |C|) * E.cDrift| + 1))).imp
        fun M hM S hS η => hM S hS
  have h6 := BAt.numeric hd
  refine BAt.mono ((((h1.and h2).and h3).and h4).and (h5.and (h6.and h1))) ?_
  rintro K E α S η ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6, -⟩
  refine ⟨h1, h2, h3, h4, fun n => ?_⟩
  have hc : K.c0 ≤ 1 := K.c0_le.trans (by norm_num)
  have hη1 : η ≤ 1 := by linarith only [h1.2, hc]
  have := final_numeric (p := ⟨K, E, α, S, η, 1⟩) hd n ((16 + 6 * |C|) * E.cDrift) h1.1.le hη1
    (h6 n).2.1 (h5 n)
  exact this

end IsotropicDrift.Construction.UpdateStep7

end
