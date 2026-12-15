/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateCutoffs.JQMembership
import IsotropicDrift.Proofs.UpdateLifts.TrialCoeffLocal
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# `𝒥𝐪_z ∈ L^{2d}(B_{2S}(z))` from the clauses of the data (Section 11)

`jQ_vecMemLp` takes the membership `𝐪_z ∈ L^{2d}(B_{4S}(z))` of the trial current as a
hypothesis; here it is derived from `f_ν ∈ L^{2d}_loc` and `∇φ*_z ∈ L^{2d}` on compact subsets of
`B_{6S}(z)` (clause (i) of `IsUpdateData`), through the local boundedness of `a_n^Z`.
-/

public section

open MeasureTheory Set
open PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`𝒥𝐪_z ∈ L^{2d}(B_{2S}(z))`** (Section 11), with the lift of `LiftSpec`. -/
theorem jq_memLp (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α T => ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d)
      (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
      (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ),
      let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
      let S := substepScale p n (ν + 1)
      let B := eBall (latticePoint z) (6 * S)
      LiftSpec κ p kit.lift → κ.Standing p → IsAdmissibleHierarchy T n st.labels →
      InRealizationSpace Λ ω → 1 ≤ Λ → |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ i ∈ oldRoots p st, VecMemLp ⊤ univ (dat.dlam i) ∧
        HasWeakGradientOn univ (lamAnn p st i) (dat.dlam i)) →
      (∀ Kc : Set (Vec d), IsCompact Kc → VecMemLp (2 * d : ℕ) Kc (dat.f ν)) →
      IsDirichletSolution B (fun x => (trialCoeff σ Pm st ω x).transpose) (dat.f ν)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (dat.phi ν z) (dat.dphi ν z) →
      (∀ Kc : Set (Vec d), IsCompact Kc → Kc ⊆ B → VecMemLp (2 * d : ℕ) Kc (dat.dphi ν z)) →
      VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (2 * S)) (jQ p kit dat n σ Pm st ω ν z) := by
  apply ForHierarchyScales.mono (jQ_vecMemLp hd κ)
  intro K α T hjq E η Λ kit dat n σ Pm st ω ν z
  dsimp only
  intro hKit hstand hH hω hΛ hσ hPm hrep hρ hskew hD hf htrial hdφ
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hσpos : 0 < σ := by
    have := K.cEff_le
    linarith only [(abs_le.mp hσ).1, this]
  have hq := trialQ_vecMemLp_ball (p := p) hω hΛ hσpos hPm hrep hρ hskew dat n ν z hf hdφ
  exact hjq E η Λ kit dat n σ Pm st ω ν z hKit hstand hH hD hq htrial

end IsotropicDrift.Construction

end
