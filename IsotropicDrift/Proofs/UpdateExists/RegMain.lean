/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateExists.RegSkew
public import IsotropicDrift.Proofs.UpdateExists.PrefixUtil
import IsotropicDrift.Proofs.UpdateTrialClose.Prefix
import IsotropicDrift.Proofs.UpdateLifts.TrialCoeffLocal
import IsotropicDrift.Proofs.UpdateBounds.PsiCap
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# The linear pair has a continuous skew `W^{1,2d}_loc` representative (Section 11)
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- The regularity of the linear pair for data satisfying the linear block, given the clauses of
`l.patch`(a) for the corrections. -/
def LinRegularSpec (κ : KitConstants d) (K : DimensionalConstants d) (α : ℝ)
    (T : ScaleParameters K α) : Prop :=
  ∀ (E : ExtraConstants d) (η Λ : ℝ) (kit : Kit d) (dat : UpdateData d) (n : ℕ) (σ : ℝ)
    (Pm : Set (Vec d)) (st : State d) (ω : Realization d),
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  KitSpec κ p kit → IsAdmissibleHierarchy T n st.labels →
  InRealizationSpace Λ ω → 1 ≤ Λ → |σ - 1| ≤ 2 * K.cEff → MeasurableSet Pm →
  st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
  (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
  UpdateLinearBlock p kit dat n σ Pm st ω → LinPatchClauses p kit dat n σ Pm st ω →
  (∀ ν < nSub d, ∀ D ∈ selectedHoles p n Pm st ω,
    ∀ᵐ x ∂(volume : Measure (Vec d)), IsSkew ((dat.lin ν D).P x)) →
  ∃ F : FieldPair d, F.IsRepresentative ∧ F.rho =ᵐ[volume] rhoLin p dat n σ Pm st ω ∧
    F.h =ᵐ[volume] hLin p kit dat n σ Pm st ω ∧ ∀ x, IsSkew (F.h x)

theorem linb_regular_hier (hd : 3 ≤ d) (κ : KitConstants d) :
    ForHierarchyScales d fun K α T => LinRegularSpec κ K α T := by
  apply ForHierarchyScales.mono (ForHierarchyScales.and (linb_setup hd)
    (ForHierarchyScales.and (updRes_geometry hd) (ForHierarchyScales.and (psiNu_bound hd)
    (Foundations.PatchCore.patch_standing hd κ))))
  intro K α T ⟨hsetup, hgeo, hpsi, hstand⟩
  unfold LinRegularSpec
  intro E η Λ kit dat n σ Pm st ω
  dsimp only
  intro hκ hH hω hΛ1 hσ hPm hrep hρ hskew hdat hcl hPskew
  let p : ConstructionParams d := ⟨K, E, α, T, η, Λ⟩
  have hσpos : 0 < σ := by linarith only [(abs_le.mp hσ).1, K.cEff_le]
  have hG : UpdResGeom p n st := hgeo E η Λ n st hH
  have hq : ∀ ν < nSub d, ∀ z : Fin d → ℤ, VecMemLp (2 * d : ℕ)
      (eBall (latticePoint z) (4 * substepScale p n (ν + 1))) (trialQ p dat n σ Pm st ω ν z) :=
    fun ν hν z => trialQ_vecMemLp_ball (p := p) hω hΛ1 hσpos hPm hrep hρ hskew dat n ν z
      (hdat.2.1 ν hν.le) ((hdat.2.2.2.2 ν hν).1 z).2
  obtain ⟨-, hA⟩ := hsetup κ E η Λ kit dat n σ Pm st ω hκ.1 (hstand E η Λ) hH hdat hq
  have hΦ : MollifierSpec kit.mollifier := by
    rw [hκ.2.2.2.2.2.2.2.1]
    exact κ.mollifier_spec
  obtain ⟨F, hF, hρ', hh'⟩ := linb_pair_regular hd hΦ hG hA hdat hcl
    (fun ν _ => hpsi E η Λ dat n σ Pm st ω ν hH) hrep
  refine ⟨F, hF, hρ', hh', fun x => ?_⟩
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), (F.h x).transpose = -F.h x := by
    filter_upwards [hh', linb_hLin_skew_ae hG hskew hPskew] with x hx hx'
    rw [hx]
    exact hx'
  have hcont : Continuous fun x => (F.h x).transpose :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp
      ((continuous_apply j).comp hF.2.1)
  have hcont' : Continuous fun x => -F.h x := hF.2.1.neg
  exact congrFun (Measure.eq_of_ae_eq hae hcont hcont') x

/-- **The linear pair has a continuous skew `W^{1,2d}_loc` representative** (Section 11) for data satisfying the linear block: there is a field pair
`F = (ρ̃, ∇ρ̃, h̃, ∇h̃)` with `F.IsRepresentative` (continuous, weak gradients in `L^{2d}_loc`),
`ρ̃ = ρ_lin`, `h̃ = h_lin` a.e. and `h̃` skew everywhere. -/
theorem update_linear_regular (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n : ℕ) (σ : ℝ) (Pm : Set (Vec d)) (st : State d)
      (ω : Realization d) (dat : UpdateData d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      |σ - 1| ≤ 2 * p.K.cEff → MeasurableSet Pm →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
            vecEuclideanNorm ξ) →
      UpdateLinearBlock p kit dat n σ Pm st ω →
      ∃ F : FieldPair d, F.IsRepresentative ∧ F.rho =ᵐ[volume] rhoLin p dat n σ Pm st ω ∧
        F.h =ᵐ[volume] hLin p kit dat n σ Pm st ω ∧ ∀ x, IsSkew (F.h x) := by
  refine trialClose_forParamsK_of_hierarchy
    (linb_forParamsK_and_indep (linb_patch_clauses hd) (linb_patch_skew hd))
    (Ψ₂ := fun κ K α T => LinRegularSpec κ K α T) (fun κ => linb_regular_hier hd κ) ?_
  intro κ C K E α S η Lam kit hC hΛ1 hΛ hkit ⟨hcl, hskewP⟩ hreg n σ Pm st ω dat hH hω hσ hPm hrep hρ
    hskew hH3 hdat
  exact hreg E η Lam kit dat n σ Pm st ω hkit hH hω hΛ1 hσ hPm hrep hρ hskew hdat
    (hcl dat n σ Pm st ω hH hω hrep hρ hskew hH3 hdat)
    (hskewP dat n σ Pm st ω hH hω hrep hρ hskew hH3 hdat)

end IsotropicDrift.Construction

end
