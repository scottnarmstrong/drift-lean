/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
public import IsotropicDrift.Proofs.UpdateStage3.Algebra
import IsotropicDrift.Proofs.UpdateCompetitor.Indices

/-!
# The integrand of the energy identity on `E_c` (Section 11)

`stage3_decomp`: if `Ṽ + ∇Ψ⁰ = F + Σ_{W∈𝒮'}[π_W(∇u_W - p_W) + t_W∇π_W] + ℛ₀` (`e.upd.expand`) and
`∇Ψ_# = ∇Ψ⁰ + e`, then

`𝐀(Ṽ + ∇Ψ_#) - σF = Σ_W π_W(𝐀∇u_W - σp_W) + (𝐀 - σ Id)(F - Σπ_W p_W) + 𝐀(Σ t_W∇π_W + ℛ₀ + e)`,

with the sums over the finite set `𝒮'`.
-/

public section

open Set PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- `cmpCellSum` as a finite sum. -/
theorem stage3_cmpCellSum_eq (p : ConstructionParams d) (st : State d) (π : Vec d → ℝ)
    (n ν : ℕ) (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (F : Vec d → Vec d)
    (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d)
    (s : Finset (Fin d → ℤ)) (hs : ∀ k, k ∈ s ↔ k ∈ cmpCells p n ν z z0 Pm) (y : Vec d) :
    cmpCellSum p st π n ν z z0 Pm F u Du y =
      ∑ k ∈ s, (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
          (Du k y - cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) +
        cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y •
          classicalGradient (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k)) y) := by
  have hset : cmpCells p n ν z z0 Pm = ↑s := Set.ext fun k => ((hs k).symm)
  unfold cmpCellSum
  rw [hset, finsum_mem_coe_finset]

/-- The slope sum `Σᶠ π_W p_W` as a finite sum. -/
theorem stage3_slopeSum_eq (p : ConstructionParams d) (π : Vec d → ℝ) (n ν : ℕ)
    (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (F : Vec d → Vec d) (s : Finset (Fin d → ℤ))
    (hs : ∀ k, k ∈ s ↔ k ∈ cmpCells p n ν z z0 Pm) (y : Vec d) :
    ∑ᶠ k ∈ cmpCells p n ν z z0 Pm, cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
        cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k) =
      ∑ k ∈ s, cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
        cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k) := by
  have hset : cmpCells p n ν z z0 Pm = ↑s := Set.ext fun k => ((hs k).symm)
  rw [hset, finsum_mem_coe_finset]

end IsotropicDrift.UpdateStage3
