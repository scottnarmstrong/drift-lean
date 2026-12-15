/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Foundations.PatchA.Existence
import IsotropicDrift.Foundations.PatchCore.ParamsBridge
import IsotropicDrift.Foundations.PatchCore.ScalarValues
import IsotropicDrift.Proofs.PatchUnique.Unique

/-!
# Uniqueness of the compact correction (`l.patch`(a), Section 11)

For a datum `(F, v, ξ)` on a hole `D` satisfying the hypotheses of `l.patch`, any two compact
corrections `(w, P, 𝓔F)` agree almost everywhere (`patch_out_unique`). Together with existence this
gives the a.e. well-defined linear correction of `d.update` (Section 11,
`exists_linear_correction`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE PatchCore

variable {d : ℕ}

/-- **Uniqueness of the compact correction** (Section 11): the triple
`(w, P, 𝓔F)` of the compact correction of a datum `(F, v, ξ)` is determined almost everywhere. -/
theorem patch_out_unique (hd : 3 ≤ d) :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d),
        PatchData D c F v Dv ξ →
        ∀ out out' : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out →
          IsPatchOut p kit n H tr D c F v Dv ξ out' →
          out.w =ᵐ[volume] out'.w ∧ out.P =ᵐ[volume] out'.P ∧ out.E =ᵐ[volume] out'.E := by
  refine patch_forParamsK fun κ => ⟨1, 0, le_rfl, _, patch_ctx hd κ, ?_⟩
  intro K α S E η Lam kit hP _ hkit n H hH D tr hD htr a ρ Dρ h Dh hp c F v Dv ξ hdata out out'
    h1 h2
  have X := hP E η Lam 1 le_rfl n H hH D hD tr htr kit hkit a ρ Dρ h Dh hp
  exact X.patchOut_ae_unique hdata h1 h2

/-- **The linear correction exists and is unique almost everywhere** (Section 11): for
a selected hole `D` and data `(𝐠_ν, v, ξ)` satisfying `PatchData` (as provided by
`patchData_linear`), at the coefficient `a_n = gaugedCoeff ω.a ρ_n h_n`, the compact correction
exists and any two of them agree almost everywhere. -/
theorem exists_linear_correction (hd : 3 ≤ d) :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (st : State d) (ω : Realization d) (σ : ℝ)
      (Pm : Set (Vec d)) (dat : UpdateData d) (ν : ℕ) (D : Hole d),
      IsAdmissibleHierarchy p.S n st.labels → D ∈ selectedHoles p n Pm st ω →
      PatchHyp p C n st.labels 0 D ω.a st.fields.rho st.fields.drho st.fields.h st.fields.dh →
      PatchData D (st.coeff ω) (gNu p kit dat n σ Pm st ω ν) (vLin p dat n σ Pm st ω ν D)
        (dvLin p dat n σ Pm st ω ν D) (xiLin p kit dat n σ Pm st ω ν D) →
      (∃ out : PatchOut d, IsPatchOut p kit n st.labels 0 D (st.coeff ω)
        (gNu p kit dat n σ Pm st ω ν) (vLin p dat n σ Pm st ω ν D)
        (dvLin p dat n σ Pm st ω ν D) (xiLin p kit dat n σ Pm st ω ν D) out) ∧
      ∀ out out' : PatchOut d,
        IsPatchOut p kit n st.labels 0 D (st.coeff ω) (gNu p kit dat n σ Pm st ω ν)
          (vLin p dat n σ Pm st ω ν D) (dvLin p dat n σ Pm st ω ν D)
          (xiLin p kit dat n σ Pm st ω ν D) out →
        IsPatchOut p kit n st.labels 0 D (st.coeff ω) (gNu p kit dat n σ Pm st ω ν)
          (vLin p dat n σ Pm st ω ν D) (dvLin p dat n σ Pm st ω ν D)
          (xiLin p kit dat n σ Pm st ω ν D) out' →
        out.w =ᵐ[volume] out'.w ∧ out.P =ᵐ[volume] out'.P ∧ out.E =ᵐ[volume] out'.E := by
  refine patch_forParamsK fun κ => ⟨1, 0, le_rfl, _, patch_ctx hd κ, ?_⟩
  intro K α S E η Lam kit hP _ hkit n st ω σ Pm dat ν D hH hD hp hdata
  have hDh : D ∈ holes ⟨K, E, α, S, η, Lam⟩ st.labels := hD.1
  have X := hP E η Lam 1 le_rfl n st.labels hH D hDh 0 (Or.inl rfl) kit hkit ω.a
    st.fields.rho st.fields.drho st.fields.h st.fields.dh hp
  exact ⟨X.exists_patchOut hdata, fun out out' h1 h2 => X.patchOut_ae_unique hdata h1 h2⟩

end IsotropicDrift.Foundations.PatchA
