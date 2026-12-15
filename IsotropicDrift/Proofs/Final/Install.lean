/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.InstallAssembly.Main
import IsotropicDrift.Proofs.UpdateAMeas.Main

/-!
# The statement `installed_fields` (Proposition `p.install`, Section 4)

The statements on this part of the construction, from `update_a` by
`installed_fields_of_update_a`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Proposition `p.install`** (Section 4, proof Section 13). Assume `t = n + 1 ≥ 9` and `𝒮(n)`.
With `C(d)` before the dimensional constants (Section 4), for every realization (of the realization space) and every
choice of witnesses of `d.install`:
(i) `ρ_t, h_t ∈ W^{1,2d}_loc`; `e_t = (g_γ - ζ_γ u_γ θ_γ) e'_t + 𝐫_γ` in each `W_γ`, `e_t = e'_t`
outside `⋃ W_γ`, `e_t = 0` a.e. on `𝒩_t`; (ii) `|g_γ - 1| + |h^add_γ| ≤ 2^{C(n+10)²} (log r) 𝒫_γ`
a.e. off `𝒰_t`, and `|g_all - 1| + |h^add_all| ≤ C r^{-.17τ}` a.e. off `𝒰_t`; (iii)
`T ‖Σ 𝐫_γ‖_{L^∞} ≤ C r^{-2.19τ}`; (iv) for `Q = x + T□₀` and `Q₀ = Q ∖ ⋃_α B_{4 r̂_α}(x_α)`
(`α` of generation `t`): `|Q₀| ≥ |Q|/2` and
`‖(g_all - 1, h^add_all) 1_{ℝ^d∖𝒰_t}‖_{L̲^{p'}(Q₀)} ≤ C r^{-2.55τ}`, `p' = 2d/(2d-1)`.
The norm of the pair is `|g - 1| + |h|` (operator norm), equivalent to any other up to `C(d)`.
The unit-trace solutions `u_γ` are the witnesses; `unit_trace_solution` pins them. -/
theorem installed_fields (hd : 3 ≤ d) :
    ForConstructionsKC fun C p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          -- (i)
          (IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
              (run.state (n + 1) ω).fields.drho ∧
            ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.state (n + 1) ω).fields.h x i j)
              ((run.state (n + 1) ω).fields.dh i j)) ∧
          (∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume.restrict (repairBall γ)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x =
              (c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x) • c.eNew n x +
                c.rGroup kit n γ (w γ) x) ∧
          (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = c.eNew n x) ∧
          (∀ᵐ x ∂(volume.restrict (c.newRegion n)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0) ∧
          -- (ii)
          (∀ γ ∈ c.admitted n, ∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
            |c.gGroup n γ (w γ) x - 1| + matOpNorm (c.haddGroup kit n γ (w γ) x) ≤
              (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) * c.profile n γ x) ∧
          (∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
            |c.gAll n w x - 1| + matOpNorm (c.hAddAll kit n w x) ≤
              C * p.S.r n ^ (-(0.17 * p.K.tau p.α))) ∧
          -- (iii)
          (ENNReal.ofReal (p.S.r (n + 1)) *
              eLpNorm (fun x => PDE.vecEuclideanNorm (c.rAll kit n w x)) ⊤ volume ≤
            ENNReal.ofReal (C * p.S.r n ^ (-(2.19 * p.K.tau p.α)))) ∧
          -- (iv)
          ∀ x : PDE.Vec d,
            volume (cube x (p.S.r (n + 1))) / 2 ≤
              volume (cube x (p.S.r (n + 1)) \
                ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
                  eBall β.center (4 * (cRad d * β.radius))) ∧
            avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)))
                (cube x (p.S.r (n + 1)) \
                  ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
                    eBall β.center (4 * (cRad d * β.radius)))
                ((removedSet p (n + 1) (run.state (n + 1) ω).labels)ᶜ.indicator fun y =>
                  |c.gAll n w y - 1| + matOpNorm (c.hAddAll kit n w y)) ≤
              ENNReal.ofReal (C * p.S.r n ^ (-(2.55 * p.K.tau p.α))) :=
  installed_fields_of_update_a hd (update_a hd)

end IsotropicDrift.Construction
