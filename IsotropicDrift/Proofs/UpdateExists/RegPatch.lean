/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.Block
public import IsotropicDrift.Proofs.UpdateGauge.Final
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.PatchAFinal.Statement
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix

/-!
# The clauses of `l.patch`(a) for the linear corrections of the linear block (Section 11)

`LinPatchClauses` (the facts on `w_{ν,D}`, `P_{ν,D}`, `𝓔_{ν,D}` supplied by `l.patch`(a)) for any
data satisfying the linear block `UpdateLinearBlock`; it is `trialClose_update_premises` (last
conjunct) with `IsUpdateData` replaced by the linear block.
Ported from `UpdateTrialClose/Premises` of this library.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem linb_patch_clauses (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      UpdateLinearBlock p kit dat n σ Pm st ω → LinPatchClauses p kit dat n σ Pm st ω := by
  refine trialClose_forParamsK_of_hierarchy (patch_a hd)
    (Ψ₂ := fun _ K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (st : State d),
        IsAdmissibleHierarchy S n st.labels → UpdResGeom ⟨K, E, α, S, η, Lam⟩ n st)
    (fun _ => updRes_geometry hd) ?_
  intro κ C K E α S η Lam kit hC hΛ1 hΛ hkit hpatch hgeo dat n σ Pm st ω hH hω hrep hρ hskew hH3
    hdat
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  intro ν hν D hD
  obtain ⟨hDo, -, hR, -⟩ := (hgeo E η Lam n st hH).hole D hD.1
  have hlin := (hdat.2.2.2.2 ν hν).2.2.2.1 D hD
  have hPH := patchHyp_of_state (p := p) hd hC hω hΛ1 hΛ hrep hρ hskew hH3 hDo hR
    (fun x hx => (hD.2.2.2 x hx).1)
  obtain ⟨-, hrest⟩ := hpatch n st.labels hH D 0 hD.1 (Or.inl rfl) ω.a st.fields.rho
    st.fields.drho st.fields.h st.fields.dh hPH
  obtain ⟨-, hmain⟩ := hrest _ _ _ _ hlin.1
  obtain ⟨-, -, -, Dw, -, DP, -, -, -, -, hsupp, -, -, -, hW, hw1, hw2, hw3, heq, hE, -⟩ :=
    hmain _ hlin
  exact ⟨Dw, DP, hw1, hw2, hw3, hW, hsupp, heq, hE⟩

end IsotropicDrift.Construction

end
