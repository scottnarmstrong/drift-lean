/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2.Defs
import IsotropicDrift.Proofs.UpdateCompetitor.Indices

/-!
# The decomposition of `∇d_i + k_i` (Section 11)

For the pieces of `Defs.lean`: `∇ d_i + k_i = Ṽ + ∇Ψ⁰ - ∇h_i` (the gradient of `a_i · y - B_{a_i}`
cancels), and with `e.upd.expand`, on a whole component,

`∇d_i + k_i = (F - Σ_W π_W p_W) + Σ_W (π_W - π_W(x_i)) ∇u_W + Σ_W t_W ∇π_W + ℛ₀`.

Both are identities of vectors (no hypotheses), valid at every point.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ} (p : ConstructionParams d) (st : State d) (π : Vec d → ℝ) (n ν : ℕ)
  (z z0 : Fin d → ℤ) (Pm U : Set (Vec d))

open scoped Classical in
/-- `∇ d_i + k_i = Ṽ + ∇Ψ⁰ - ∇h_i` on a whole component, `Ṽ + ∇Ψ⁰` on a component meeting
`Σ_H` (Section 11). -/
theorem s2DD_add_s2Ki (dlam : Label d → Vec d → Vec d) (S : ℝ) (V : Vec d → Vec d)
    (DΨ0 : Vec d → Vec d) (Du : (Fin d → ℤ) → Vec d → Vec d) (x y : Vec d) :
    s2DD p st π n ν z z0 Pm U DΨ0 V Du x y + s2Ki p st π n ν z z0 Pm U dlam S V x y =
      cmpVtilde p st dlam S z0 V y + DΨ0 y -
        (if s2Whole st U Pm (p.rShifted (n + 1)) x then s2DH p π n ν z z0 Pm Du x y else 0) := by
  unfold s2DD s2DWi s2Ki s2K
  by_cases h : s2Whole st U Pm (p.rShifted (n + 1)) x
  · simp only [h, ite_true]
    abel
  · simp only [h, ite_false]
    abel

/-- The printed decomposition (Section 11): `∇Ṽ + ∇Ψ⁰ - ∇h_i` as the sum of the four error terms.
`R` is the remainder of `e.upd.expand`. -/
theorem s2_decomp (V F DΨ0 : Vec d → Vec d) (dlam : Label d → Vec d → Vec d) (S : ℝ)
    (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d) (x y : Vec d) :
    cmpVtilde p st dlam S z0 V y + DΨ0 y - s2DH p π n ν z z0 Pm Du x y =
      (F y - ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
          cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
            cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) +
        (∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
          (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y -
            cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x) • Du k y) +
        (∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
          cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y •
            classicalGradient (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k)) y) +
        (cmpVtilde p st dlam S z0 V y + DΨ0 y - F y -
          cmpCellSum p st π n ν z z0 Pm F u Du y) := by
  have hfin := finite_cmpCells p n ν z z0 Pm
  unfold s2DH cmpCellSum
  simp only [finsum_mem_eq_finite_toFinset_sum _ hfin, sub_smul, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  abel

end IsotropicDrift.UpdateStage2

end
