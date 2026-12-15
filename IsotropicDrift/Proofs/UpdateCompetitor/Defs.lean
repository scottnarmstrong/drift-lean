/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateCompetitor.Strip

/-!
# Stage 1 of the comparison: the initial competitor `Ψ⁰` (Section 11)

With `𝒲w = Π w + Σ_i λ_i (w)_{A_i ∩ V_ext}`, `B_p = Σ_i λ_i p · (y - x̄_i)`,
`t_W = u_W - p_W · y + B_{p_W}`, `p_W = ⨍_{3W/2} F`, and the cutoff `η_∂`,

`Ψ⁰ = 𝒲(η_∂ Ψ̄) + Σ_{W ∈ 𝒮'} π_W t_W`.

Here `x̄_i` is the mean of `y` on `A_i ∩ V_ext`, and the sums over `i` run over all root balls
`i` of the old obstacle (`oldRoots`).  `u_W` stands for `u_{W,p_W}`.  The vector
`Ṽ = Π V - Σ_{i ∈ I_{z₀}} [V(p_i) · (y - x̄_i)] ∇λ_i` (Section 11) is `cmpVtilde`.

The cutoff `η_∂` (Section 11) is chosen explicitly: `cmpEta` is `1` on `B_{6S-4H}(z₀)`, `0`
outside `B_{6S-3H}(z₀)` and affine in `|y - z₀|` in between, hence supported in
`B_{6S-2H}(z₀)` with `|∇η_∂| ≤ 1/H`.
-/

@[expose] public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ} (p : ConstructionParams d) (st : State d)

/-- The mean `(w)_{A_i ∩ V_ext}`. -/
noncomputable def cmpAnnMean (i : Label d) (w : Vec d → ℝ) : ℝ :=
  ⨍ x in clearA i.center i.radius ∩ Vext p st.labels, w x

/-- `x̄_i`, the mean of `y` on `A_i ∩ V_ext` (Section 11). -/
noncomputable def cmpAnnBar (i : Label d) : Vec d :=
  fun j => cmpAnnMean p st i fun x => x j

/-- `𝒲w = Π w + Σ_i λ_i (w)_{A_i ∩ V_ext}` (Section 11). -/
noncomputable def cmpW (w : Vec d → ℝ) (y : Vec d) : ℝ :=
  piAnn p st y * w y + ∑ᶠ i ∈ oldRoots p st, lamAnn p st i y * cmpAnnMean p st i w

/-- `B_q = Σ_i λ_i q · (y - x̄_i)` (Section 11). -/
noncomputable def cmpBp (q : Vec d) (y : Vec d) : ℝ :=
  ∑ᶠ i ∈ oldRoots p st, lamAnn p st i y * vecDot q (y - cmpAnnBar p st i)

/-- `p_W = ⨍_{3W/2} F` (Section 11), for the cell of side `H` and centre `x_W`. -/
noncomputable def cmpSlope (H : ℝ) (F : Vec d → Vec d) (xW : Vec d) : Vec d :=
  ⨍ y in cube xW (1.5 * H), F y

/-- `t_W = u_W - q · y + B_q` with `q = p_W` (Section 11). -/
noncomputable def cmpT (u : Vec d → ℝ) (q : Vec d) (y : Vec d) : ℝ :=
  u y - vecDot q y + cmpBp p st q y

/-- The boundary cutoff `η_∂` (Section 11). -/
noncomputable def cmpEta (H S : ℝ) (z0 : Vec d) (y : Vec d) : ℝ :=
  ramp (6 * S - 4 * H) (6 * S - 3 * H) (vecEuclideanNorm (y - z0))

/-- **The initial competitor** `Ψ⁰ = 𝒲(η_∂ Ψ̄) + Σ_{W ∈ 𝒮'} π_W t_W` (Section 11) at stage `n`,
substep `ν`: `S = s_{ν+1}`, `U = B_{6S}(z₀)`, the cells have side `H = r_{n-1}` and centres
`x_W = z + H k`, `k ∈ 𝒮' = cmpCells p n ν z z0 Pm`; `u k` is `u_{W,p_W}`. -/
noncomputable def competitorPsi (π : Vec d → ℝ) (n ν : ℕ) (z z0 : Fin d → ℤ)
    (Pm : Set (Vec d)) (Ψbar : Vec d → ℝ) (F : Vec d → Vec d)
    (u : (Fin d → ℤ) → Vec d → ℝ) (y : Vec d) : ℝ :=
  cmpW p st (fun x => cmpEta (p.rShifted (n + 1)) (substepScale p n (ν + 1))
      (latticePoint z0) x * Ψbar x) y +
    ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
      cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y *
        cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y

/-- `Ṽ = Π V - Σ_{i ∈ I_{z₀}} [V(p_i) · (y - x̄_i)] ∇λ_i` (Section 11); `dlam i` is the weak
gradient of `λ_i`. -/
noncomputable def cmpVtilde (dlam : Label d → Vec d → Vec d) (S : ℝ) (z0 : Fin d → ℤ)
    (V : Vec d → Vec d) (y : Vec d) : Vec d :=
  piAnn p st y • V y -
    ∑ᶠ i ∈ annIndex p st S z0, vecDot (V i.center) (y - cmpAnnBar p st i) • dlam i y

/-- The cell terms `Σ_{W ∈ 𝒮'} [π_W (∇u_W - p_W) + t_W ∇π_W]` of `e.upd.expand` (Section 11). -/
noncomputable def cmpCellSum (π : Vec d → ℝ) (n ν : ℕ) (z z0 : Fin d → ℤ) (Pm : Set (Vec d))
    (F : Vec d → Vec d) (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d)
    (y : Vec d) : Vec d :=
  ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
    (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
        (Du k y - cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) +
      cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y •
        classicalGradient (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k)) y)

end IsotropicDrift.UpdateCompetitor
