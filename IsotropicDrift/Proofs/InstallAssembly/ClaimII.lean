/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.InstallAssembly.GroupBound
import IsotropicDrift.Proofs.InstallAssembly.GlobalBound

/-!
# `p.install`(ii): the two bounds from the profile of the primitive

Section 13, proof of `(ii)`: the profile bound `|u_γ - 1| + |𝐏_γ| ≤ Λ 𝒫_γ` on
`B_{1.49 R}(x_γ) ∖ 𝒰_t` gives the first bound; with `|u_γ-1| ≤ C 𝒫_γ ≤ C r^{-.19τ}`, the bound
`Λ 𝒫_γ ≤ K` there and the disjointness of the repair balls, the second bound.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`p.install`(ii), both bounds.** -/
theorem instAsm_claim_ii (c : RepairCtx d) (kit : Kit d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (U : Set (PDE.Vec d)) {Λ K : ℝ} (hΛ : 0 ≤ Λ)
    (hK0 : 0 ≤ K) (hR : ∀ γ ∈ c.admitted n, 0 < γ.radius)
    (hP0 : ∀ γ ∈ c.admitted n, ∀ x, 0 ≤ c.profile n γ x)
    (hprof : ∀ γ ∈ c.admitted n, ∀ x ∈ eBall γ.center (1.49 * γ.radius), x ∉ U →
      |(w γ).u x - 1| + matNorm (c.pGroup kit n γ (w γ) x) ≤ Λ * c.profile n γ x)
    (hoff : ∀ γ ∈ c.admitted n, ∀ x ∉ closedEBall γ.center (1.49 * γ.radius),
      c.gGroup n γ (w γ) x = 1 ∧ c.haddGroup kit n γ (w γ) x = 0)
    (hK : ∀ γ ∈ c.admitted n, ∀ x ∈ eBall γ.center (1.49 * γ.radius), x ∉ U →
      Λ * c.profile n γ x ≤ K) :
    (∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ U →
      |c.gGroup n γ (w γ) x - 1| + matOpNorm (c.haddGroup kit n γ (w γ) x) ≤
        Λ * c.profile n γ x) ∧
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ U →
      |c.gAll n w x - 1| + matOpNorm (c.hAddAll kit n w x) ≤ K := by
  refine ⟨fun γ hγ => ?_, ?_⟩
  · exact instAsm_group_bound c kit n (w γ) (hR γ hγ) U (fun x => Λ * c.profile n γ x)
      (fun x => mul_nonneg hΛ (hP0 γ hγ x)) (hprof γ hγ) (hoff γ hγ)
  · refine instAsm_global_bound c kit n w hR U K hK0 fun γ hγ => ?_
    refine instAsm_group_bound c kit n (w γ) (hR γ hγ) U (fun _ => K) (fun _ => hK0)
      (fun x hx hxU => (hprof γ hγ x hx hxU).trans (hK γ hγ x hx hxU)) (hoff γ hγ)

end IsotropicDrift.Construction

end
