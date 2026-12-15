/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.PatchBForall.OutCongr
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix

/-!
# The linear correction is determined by the a.e. classes of its data (Section 11)

On a selected hole `D`, two corrections `IsPatchOut` of data `(F, v, Dv, ξ)`, `(F', v', Dv', ξ')`
for the stage coefficient, with `F =ᵐ F'` on `D` and `v =ᵐ v'`, `Dv =ᵐ Dv'`, `ξ =ᵐ ξ'`, agree a.e.
(`patch_out_congr`, `l.patch`(a)).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

theorem linPatch_unique (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n : ℕ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      ∀ D ∈ selectedHoles p n Pm st ω, ∀ (F F' : Vec d → Vec d) (v v' : Vec d → ℝ)
        (Dv Dv' ξ ξ' : Vec d → Vec d),
        PatchData D (st.coeff ω) F v Dv ξ → PatchData D (st.coeff ω) F' v' Dv' ξ' →
        F =ᵐ[volume.restrict D.carrier] F' → v =ᵐ[volume] v' → Dv =ᵐ[volume] Dv' →
        ξ =ᵐ[volume] ξ' →
        ∀ out out' : PatchOut d, IsPatchOut p kit n st.labels 0 D (st.coeff ω) F v Dv ξ out →
          IsPatchOut p kit n st.labels 0 D (st.coeff ω) F' v' Dv' ξ' out' →
          out.w =ᵐ[volume] out'.w ∧ out.P =ᵐ[volume] out'.P ∧ out.E =ᵐ[volume] out'.E := by
  refine trialClose_forParamsK_of_hierarchy (Proofs.PatchBForall.patch_out_congr hd)
    (Ψ₂ := fun _ K α S => ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (st : State d),
        IsAdmissibleHierarchy S n st.labels → UpdResGeom ⟨K, E, α, S, η, Lam⟩ n st)
    (fun _ => updRes_geometry hd) ?_
  intro κ C K E α S η Lam kit hC hΛ1 hΛ hkit hcongr hgeo n Pm st ω hH hω hrep hρ hskew hH3 D hD
    F F' v v' Dv Dv' ξ ξ' hdata hdata' hF hv hDv hξ out out' h1 h2
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  obtain ⟨hDo, -, hR, -⟩ := (hgeo E η Lam n st hH).hole D hD.1
  have hPH := patchHyp_of_state (p := p) hd hC hω hΛ1 hΛ hrep hρ hskew hH3 hDo hR
    (fun x hx => (hD.2.2.2 x hx).1)
  exact hcongr n st.labels hH D 0 hD.1 (Or.inl rfl) ω.a st.fields.rho st.fields.drho st.fields.h
    st.fields.dh hPH F F' v v' Dv Dv' ξ ξ' hdata hdata' hF hv hDv hξ out out' h1 h2

end IsotropicDrift.Construction

end
