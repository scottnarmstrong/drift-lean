/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Foundations.PatchA.ErrorCongr
import IsotropicDrift.Foundations.PatchA.Existence
import IsotropicDrift.Foundations.PatchA.Identity
import IsotropicDrift.Foundations.PatchA.Linear
import IsotropicDrift.Foundations.PatchCore.ParamsBridge
import IsotropicDrift.Foundations.PatchCore.ScalarValues
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# `l.patch`(a): linearity, existence and the identity

The clauses of Lemma `l.patch`(a) (Section 11) which precede the two estimates: the compact
correction exists, it is linear in `(F, v, ξ)`, its error depends on `F` only, and it satisfies the
regularity, boundary, identity and support statements of Section 11.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.PatchA

open Construction PDE PatchCore

variable {d : ℕ}

/-- **`l.patch`(a), linearity** (Section 11): the compact correction is linear in
`(F, v, ξ)`. -/
theorem patch_a_linear (hd : 3 ≤ d) :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      ∀ (F F' : Vec d → Vec d) (v v' : Vec d → ℝ) (Dv Dv' ξ ξ' : Vec d → Vec d)
        (out out' : PatchOut d) (t : ℝ),
        PatchData D c F v Dv ξ → PatchData D c F' v' Dv' ξ' →
        IsPatchOut p kit n H tr D c F v Dv ξ out →
        IsPatchOut p kit n H tr D c F' v' Dv' ξ' out' →
        IsPatchOut p kit n H tr D c (fun x => F x + t • F' x) (fun x => v x + t * v' x)
          (fun x => Dv x + t • Dv' x) (fun x => ξ x + t • ξ' x)
          ⟨fun x => out.w x + t * out'.w x, fun x => out.P x + t • out'.P x,
            fun x => out.E x + t • out'.E x⟩ := by
  refine patch_forParamsK fun κ => ⟨1, 0, le_rfl, _, patch_ctx hd κ, ?_⟩
  intro K α S E η Lam kit hP _ hkit n H hH D tr hD htr a ρ Dρ h Dh hp c
    F F' v v' Dv Dv' ξ ξ' out out' t hdata hdata' h1 h2
  have X := hP E η Lam 1 le_rfl n H hH D hD tr htr kit hkit a ρ Dρ h Dh hp
  exact X.isPatchOut_add_smul t hdata hdata' h1 h2

/-- **`l.patch`(a), existence** (Section 11): every datum `(F, v, ξ)` has a
compact correction. -/
theorem patch_a_exists (hd : 3 ≤ d) :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d),
        PatchData D c F v Dv ξ →
        ∃ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out := by
  refine patch_forParamsK fun κ => ⟨1, 0, le_rfl, _, patch_ctx hd κ, ?_⟩
  intro K α S E η Lam kit hP _ hkit n H hH D tr hD htr a ρ Dρ h Dh hp c F v Dv ξ hdata
  have X := hP E η Lam 1 le_rfl n H hH D hD tr htr kit hkit a ρ Dρ h Dh hp
  exact X.exists_patchOut hdata

/-- **`l.patch`(a), the error depends on `F` only** (Section 11). -/
theorem patch_a_error_congr (hd : 3 ≤ d) :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d),
        PatchData D c F v Dv ξ →
        ∀ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out →
          ∀ (v' : Vec d → ℝ) (Dv' ξ' : Vec d → Vec d) (out' : PatchOut d),
            PatchData D c F v' Dv' ξ' → IsPatchOut p kit n H tr D c F v' Dv' ξ' out' →
              out'.E =ᵐ[volume] out.E := by
  refine patch_forParamsK fun κ => ⟨1, 0, le_rfl, _, patch_ctx hd κ, ?_⟩
  intro K α S E η Lam kit hP _ hkit n H hH D tr hD htr a ρ Dρ h Dh hp c F v Dv ξ _ out hout
    v' Dv' ξ' out' _ hout'
  have X := hP E η Lam 1 le_rfl n H hH D hD tr htr kit hkit a ρ Dρ h Dh hp
  exact X.error_ae_congr hout hout'

/-- **`l.patch`(a), the identity** (Section 11): `d_F` solves the Dirichlet problem and
is locally `W^{1,2d}`; `w = v + d_F` on `D`, `w` is constant on every other hole and vanishes off
`B_{1.45}`; `P ∈ W^{1,2d}_0(B_{1.65}; 𝔰𝔬(d))`; `𝐜ᵗ∇w - ∇·P = -1_D F - ξ + 𝓔F`, and `𝓔F = 0` off
`B_{1.65} ∖ ⋃𝒟_n`. -/
theorem patch_a_identity (hd : 3 ≤ d) :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      let R := D.rootRadius
      ∀ (F : Vec d → Vec d) (v : Vec d → ℝ) (Dv ξ : Vec d → Vec d),
        PatchData D c F v Dv ξ →
        ∀ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out →
          ∃ (dF : Vec d → ℝ) (DdF Dw : Vec d → Vec d)
            (P₀ : Vec d → Mat d) (DP : Fin d → Fin d → Vec d → Vec d),
            IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
              (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
            IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * R)) (2 * d : ℕ) dF DdF ∧
            (out.w =ᵐ[volume.restrict D.carrier] fun x => v x + dF x) ∧
            (∀ D' ∈ holes p H, D' ≠ D → ∃ c' : ℝ,
              out.w =ᵐ[volume.restrict D'.carrier] fun _ => c') ∧
            (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * R) → out.w x = 0) ∧
            out.P =ᵐ[volume] P₀ ∧
            IsW10pMat (2 * d : ℕ) (eBall D.rootCenter (1.65 * R)) P₀ DP ∧
            (∀ᵐ x ∂volume, IsSkew (out.P x)) ∧
            IsW1pMat (2 * d : ℕ) Set.univ out.P DP ∧
            MemLp out.w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) Set.univ Dw ∧
            HasWeakGradientOn Set.univ out.w Dw ∧
            (∀ᵐ x ∂volume, matTVec (c x) (Dw x) - colDiv DP x =
              -(vecIndicator D.carrier F x) - ξ x + out.E x) ∧
            (∀ᵐ x ∂volume, (x ∈ eBall D.rootCenter (1.65 * R) \
              ⋃ D' ∈ holes p H, D'.carrier) ∨ out.E x = 0) := by
  refine patch_forParamsK fun κ => ⟨1, 0, le_rfl, _,
    ForHierarchyScales.and (patch_ctx hd κ) (patch_out_scalar_geometry hd), ?_⟩
  intro K α S E η Lam kit hP _ hkit n H hH D tr hD htr a ρ Dρ h Dh hp c R F v Dv ξ _ out hout
  have X := hP.1 E η Lam 1 le_rfl n H hH D hD tr htr kit hkit a ρ Dρ h Dh hp
  exact X.identity hout (hP.2 E η Lam n H hH D hD kit tr c F v Dv ξ out hout)

end IsotropicDrift.Foundations.PatchA
