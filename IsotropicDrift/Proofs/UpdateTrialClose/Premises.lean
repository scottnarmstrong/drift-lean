/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateGauge.Final
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.PatchAFinal.Statement
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateResidual.Geometry
import IsotropicDrift.Proofs.UpdateTrialClose.Currents
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix

/-!
# The standing premises of `p.update`, Step 1, from `l.patch`(a)

Section 11. For the data of a run of `d.update` on a stage satisfying
`𝒮(n)`(H3), with a measurable mask, in the prefix `ForParamsK`:

* the annular lift and the mollifier of the kit satisfy their specifications, and the standing
  assumptions of Section 8 hold;
* the trial currents are in `L^{2d}(B_{4S}(z))`;
* the clauses `LinPatchClauses` of `l.patch`(a) hold for every linear correction on a selected
  hole; `l.patch`(a) is the library theorem `patch_a`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **The premises of Step 1 of `p.update`** (Section 11): the specifications of the kit
used there, the `L^{2d}` integrability of the trial currents and the clauses of `l.patch`(a) for
the linear corrections. -/
theorem trialClose_update_premises (hd : 3 ≤ d) :
    ForParamsK fun κ _ p kit => ∀ (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (Vec d))
      (st : State d) (ω : Realization d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff →
      MeasurableSet Pm → st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      IsUpdateData p kit dat n σ Pm st ω →
      LiftSpec κ p kit.lift ∧ κ.Standing p ∧ MollifierSpec kit.mollifier ∧
        (∀ ν < nSub d, ∀ z : Fin d → ℤ,
          VecMemLp (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
            (trialQ p dat n σ Pm st ω ν z)) ∧
        LinPatchClauses p kit dat n σ Pm st ω := by
  refine trialClose_forParamsK_of_hierarchy (patch_a hd)
    (Ψ₂ := fun κ K α S => (∀ (E : ExtraConstants d) (η Lam : ℝ),
        κ.Standing ⟨K, E, α, S, η, Lam⟩) ∧
      ∀ (E : ExtraConstants d) (η Lam : ℝ) (n : ℕ) (st : State d),
        IsAdmissibleHierarchy S n st.labels → UpdResGeom ⟨K, E, α, S, η, Lam⟩ n st)
    (fun κ => ForHierarchyScales.and (Foundations.PatchCore.patch_standing hd κ)
      (updRes_geometry hd)) ?_
  intro κ C K E α S η Lam kit hC hΛ1 hΛ hkit hpatch ⟨hst, hgeo⟩ dat n σ Pm st ω hH hω hσ hPm
    hrep hρ hskew hH3 hdat
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hΦ : MollifierSpec kit.mollifier := by
    rw [hkit.2.2.2.2.2.2.2.1]
    exact κ.mollifier_spec
  have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, K.cEff_le]
  refine ⟨hkit.1, hst E η Lam, hΦ,
    trialClose_trialQ_vecMemLp (p := p) hω hΛ1 hσpos hPm hrep hρ hskew hdat, ?_⟩
  intro ν hν D hD
  obtain ⟨hDo, -, hR, -⟩ := (hgeo E η Lam n st hH).hole D hD.1
  have hlin := (hdat.2.2.2.2.1 ν hν).2.2.2.1 D hD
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
