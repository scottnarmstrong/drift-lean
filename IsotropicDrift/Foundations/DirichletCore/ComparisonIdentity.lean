/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DirichletCore.CutFillTrace
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import PDEFoundation.Sobolev.ClassicalGradient
import IsotropicDrift.Foundations.DirichletCore.BoundaryCutoff
import IsotropicDrift.Foundations.DirichletCore.CurrentEquation
import IsotropicDrift.Foundations.DirichletCore.Duality
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.ConstitutiveCore.RadiusGap

/-!
# The comparison identity for the fixed fill and current

The paper, Section 15.
-/

public section

open Filter MeasureTheory Set PDE
open IsotropicDrift.Construction
open IsotropicDrift.Foundations.ConstitutiveCore

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

/-- At a sufficiently large base scale the paper's cutoff gives the exact
Poisson comparison identity for the same kit's fill and current.
The source F is the original drift-free source ρ̄ f. -/
theorem exists_comparison_identity_threshold (hd : 3 ≤ d)
    {K : DimensionalConstants d} {α : ℝ} (hα : 1 < α)
    (hSep : 90001 * (2 * cRad d * cAttach d) + (2 * cRad d * cAttach d) ≤ K.rSep) :
    ∃ m₀ : ℕ, ∀ (p : ConstructionParams d), p.K = K → p.α = α → m₀ ≤ p.S.mBase →
      ∀ (N : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S N H →
      ∀ (z : Vec d) (R l σ : ℝ), 0 < R → 0 < l →
      let U := cube z R
      let Uₗ := {x ∈ U | l < Metric.infDist x (frontier U)}
      ∀ (κ : KitConstants d) (kit : Kit d), KitSpec κ p kit → κ.Standing p →
      ∀ (c : Vec d → Mat d) (k M : ℝ), RoughDrift.IsBoundedCoercive c U k M →
      ∀ (F : Vec d → ℝ), MemLp F 2 (volume.restrict U) →
      ∀ (G V Vflat wG : H1Function U),
      IsDirichletSolution U c 0 F G.toFun G.grad V.toFun V.grad →
      SameTrace wG G →
      (Vflat.toFun = fun x => G.toFun x +
        cutFill kit H U (fun y => V.toFun y - G.toFun y) x) →
      (∀ t : H10Function U,
        σ * (∫ x in U, vecDot (wG.grad x) (t.grad x)) = ∫ x in U, F x * t x) →
      let qhat := constitutiveQhat kit H U (fun x => matVecMul (c x) (V.grad x)) F
      ∃ ξ : Vec d → ℝ,
        (∀ x ∈ U, ξ x = min 1 (max 0 (Metric.infDist x (frontier U) / l - 1))) ∧
        ∀ (h : Vec d → ℝ) (φ : H10Function U),
          (∀ t : H10Function U,
            σ * (∫ x in U, vecDot (φ.grad x) (t.grad x)) = ∫ x in U, h x * t x) →
          let Dξφ := fun x => ξ x • φ.grad x + φ.toFun x • classicalGradient ξ x
          let Drest := fun x => (1 - ξ x) • φ.grad x - φ.toFun x • classicalGradient ξ x
          (∫ x in U, (Vflat.toFun x - wG.toFun x) * h x) =
            (∫ x in Uₗ, vecDot (σ • Vflat.grad x - qhat x) (Dξφ x)) +
            σ * (∫ x in U, vecDot (Vflat.grad x) (Drest x)) -
            ∫ x in U, (1 - ξ x) * F x * φ.toFun x := by
  obtain ⟨mCurr, hCurr⟩ := exists_constitutiveQhat_dirichlet_threshold hd hα hSep
  obtain ⟨mGap, hGap⟩ := eventually_atTop.mp (eventually_expanded_radius_gap K α hα)
  refine ⟨max mCurr mGap, ?_⟩
  rintro ⟨K', E, α', S, η, Lam⟩ hK hA
  dsimp only at hK hA
  subst K' α'
  intro hm N H hH z R l σ hR hl U Uₗ κ kit hkit hStanding c k M hc F hF
    G V Vflat wG hV hwG hVflat hWeak qhat
  have ho := PoincareForms.isOpen_cube z R
  have hUb := (PoincareForms.isOpenBoundedConvexDomain_cube z R).isBoundedDomain.isBounded
  have hWin : IsFillWindow U := ⟨ho, Or.inl ⟨z, R, hR, rfl⟩⟩
  have hfill := hkit.2.2.2.1
  have hflat := hkit.2.2.2.2.2.2.1
  obtain ⟨hQmem, hQ⟩ := hCurr _ rfl rfl ((le_max_left _ _).trans hm)
    N H hH U ho hUb κ kit hflat c k M hc F G.toFun V.toFun G.grad V.grad hF hV
  obtain ⟨v, ⟨hvA⟩, hv, hvD⟩ := hV.2.2.2.2.2.2.1
  let v₀ := v.toH1Function.toH10Function (by
    change v.toH1Function.toW1pFunction.SupportedSmoothApproximation
    rwa [W1pFunction.toW1pFunction_toH1Function])
  have hVG : SameTrace V G :=
    ⟨v₀, hv.mono fun _ hx => hx.symm, hvD.mono fun _ hx => hx.symm⟩
  have hhgap := hGap S.mBase ((le_max_right _ _).trans hm) S rfl
  obtain ⟨hg, hg', hgap⟩ := hhgap
  obtain ⟨t, ht, htD⟩ := sameTrace_of_cutFill hH hWin hUb hg hg' (hgap N H hH)
    hfill hStanding hVG hwG hVflat
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ξ, L, hUₗ, hL, hLU, hξ, hrange, hform, hzero, hzeroL, _, _⟩ :=
    exists_dirichlet_boundary_cutoff z (R := R) hl
  refine ⟨ξ, hform, fun h φ hh => ?_⟩
  exact poisson_cutoff_duality_identity ho hUₗ inter_subset_left hL hLU
    (inv_nonneg.mpr hl.le) hξ hrange hzero hzeroL hF hQmem φ hh hWeak hQ
    ⟨t, ht.mono fun _ hx => hx.symm, htD.mono fun _ hx => hx.symm⟩

end IsotropicDrift.Foundations.DirichletCore
