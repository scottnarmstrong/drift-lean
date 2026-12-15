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
import IsotropicDrift.Foundations.PatchBounds.Assembly
import IsotropicDrift.Foundations.PatchBounds.Geometry
import IsotropicDrift.Foundations.PatchBounds.Terms
import IsotropicDrift.Foundations.PatchCore.ScalarValues
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.PatchAFinal.Bounds

/-!
# `l.patch`(a), final assembly (Section 11)

`patch_a_strong`: the conclusion of Lemma `l.patch`(a) for every floor constant `C ≥ C₁`, with
`½ C_d` and `½ · 2^{C(n+10)²}` in the two bounds (Section 11). The statement
`patch_a` is its case `C = C₁` (`PatchAFinal.Statement`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE Foundations.PatchA Foundations.PatchBounds Foundations.PatchCore

variable {d : ℕ}

/-- **Lemma `l.patch`(a)** (Section 11, proof Section 11), for every floor constant `C ≥ C₁` with `½ C_d`
and `½ · 2^{C(n+10)²}` in the two bounds. -/
theorem patch_a_strong (hd : 3 ≤ d) :
    ∀ κ : KitConstants d, ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ C : ℝ, C₁ ≤ C →
      EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
        EventuallyScales (K := K) (α := α) fun S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
          ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
            let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
            ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      let R := D.rootRadius
      -- linear in `(F, v, ξ)`
      (∀ (F F' : PDE.Vec d → PDE.Vec d) (v v' : PDE.Vec d → ℝ) (Dv Dv' ξ ξ' : PDE.Vec d → PDE.Vec d)
        (out out' : PatchOut d) (t : ℝ),
        PatchData D c F v Dv ξ → PatchData D c F' v' Dv' ξ' →
        IsPatchOut p kit n H tr D c F v Dv ξ out → IsPatchOut p kit n H tr D c F' v' Dv' ξ' out' →
        IsPatchOut p kit n H tr D c (fun x => F x + t • F' x) (fun x => v x + t * v' x)
          (fun x => Dv x + t • Dv' x) (fun x => ξ x + t • ξ' x)
          ⟨fun x => out.w x + t * out'.w x, fun x => out.P x + t • out'.P x,
            fun x => out.E x + t • out'.E x⟩) ∧
      ∀ (F : PDE.Vec d → PDE.Vec d) (v : PDE.Vec d → ℝ) (Dv ξ : PDE.Vec d → PDE.Vec d),
        PatchData D c F v Dv ξ →
        (∃ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out) ∧
        ∀ out : PatchOut d, IsPatchOut p kit n H tr D c F v Dv ξ out →
          (∀ (v' : PDE.Vec d → ℝ) (Dv' ξ' : PDE.Vec d → PDE.Vec d) (out' : PatchOut d),
            PatchData D c F v' Dv' ξ' → IsPatchOut p kit n H tr D c F v' Dv' ξ' out' →
              out'.E =ᵐ[volume] out.E) ∧
          ∃ (dF : PDE.Vec d → ℝ) (DdF Dw : PDE.Vec d → PDE.Vec d)
            (P₀ : PDE.Vec d → PDE.Mat d) (DP : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
            IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
              (vecIndicator D.carrier F) (fun _ => 0) (fun _ => 0) (fun _ => 0) dF DdF ∧
            IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * R)) (2 * d : ℕ) dF DdF ∧
            (out.w =ᵐ[volume.restrict D.carrier] fun x => v x + dF x) ∧
            (∀ D' ∈ holes p H, D' ≠ D → ∃ c' : ℝ, out.w =ᵐ[volume.restrict D'.carrier] fun _ => c') ∧
            (∀ᵐ x ∂volume, x ∉ eBall D.rootCenter (1.45 * R) → out.w x = 0) ∧
            out.P =ᵐ[volume] P₀ ∧
            IsW10pMat (2 * d : ℕ) (eBall D.rootCenter (1.65 * R)) P₀ DP ∧
            (∀ᵐ x ∂volume, IsSkew (out.P x)) ∧
            IsW1pMat (2 * d : ℕ) Set.univ out.P DP ∧
            MemLp out.w (2 * d : ℕ) volume ∧ VecMemLp (2 * d : ℕ) Set.univ Dw ∧
            PDE.HasWeakGradientOn Set.univ out.w Dw ∧
            (∀ᵐ x ∂volume, matTVec (c x) (Dw x) - colDiv DP x =
              -(vecIndicator D.carrier F x) - ξ x + out.E x) ∧
            (∀ᵐ x ∂volume, (x ∈ eBall D.rootCenter (1.65 * R) \ ⋃ D' ∈ holes p H, D'.carrier) ∨
              out.E x = 0) ∧
            ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) * eLpNorm dF ⊤ volume +
              vecLpNorm (2 * d : ℕ) (eBall D.rootCenter (1.65 * R))
                (vecIndicator (Vext p H) DdF) +
              ENNReal.ofReal (p.E.cDepth ^ (n + 1))⁻¹ * vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
            ENNReal.ofReal (1 / 2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
              vecLpNorm (2 * d : ℕ) D.carrier F ∧
            ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * R) \
                (D.carrier ∩ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
              ENNReal.ofReal (matNorm (out.P x)) ≤
                ENNReal.ofReal (1 / 2 * (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * R ^ (1 / 2 : ℝ)) *
                  (ENNReal.ofReal (p.S.r n ^ (2 * p.K.delta1 p.α)) * vecLpNorm (2 * d : ℕ) D.carrier F +
                    vecLpNorm (2 * d : ℕ) D.carrier (vecIndicator
                      (ballsSet (dilatedBalls p n H ⟨(tr + 1) % 8, Nat.mod_lt _ (by decide)⟩))ᶜ
                      (fun y => matTVec (c y) (Dv y) + ξ y))) := by
  intro κ
  obtain ⟨C₁, hC₁, hb⟩ := patchFinal_bounds hd κ
  refine ⟨C₁, hC₁, fun C hC => ?_⟩
  obtain ⟨T, Pb, hPb, hbd⟩ := hb C hC
  have hC1 : 1 ≤ C := hC₁.trans hC
  have hP := ForHierarchyScales.and hPb (ForHierarchyScales.and (patch_ctx hd κ)
    (ForHierarchyScales.and (patch_out_scalar_geometry hd) (patch_geometry hd)))
  unfold ForHierarchyScales at hP
  unfold EventuallyDim EventuallyScales at hP ⊢
  filter_upwards [hP] with γA hP
  filter_upwards [hP] with cEff hP
  filter_upwards [hP] with rSep hP
  filter_upwards [hP] with cShell hP
  filter_upwards [hP] with cB hP
  filter_upwards [hP] with cCap hP
  filter_upwards [hP, eventually_ge_atTop T] with cDep hP hT
  filter_upwards [hP] with c0 hP
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [hP K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd] with m hm
  filter_upwards [hm] with η hη
  intro S hS Lam _ _ kit hkit
  obtain ⟨hPb', hctx, hscal, hgeo⟩ := hη S hS
  intro p n H hH D tr hD htr a ρ Dρ h Dh hp c R
  have X := hctx E η Lam C hC1 n H hH D hD tr htr kit hkit a ρ Dρ h Dh hp
  have hbd' := hbd K α S E η Lam kit hPb' (h₈ ▸ hT) hkit n H hH D tr hD htr a ρ Dρ h Dh hp
  refine ⟨fun F F' v v' Dv Dv' ξ ξ' out out' t hdata hdata' h1 h2 =>
    X.isPatchOut_add_smul t hdata hdata' h1 h2, fun F v Dv ξ hdata => ⟨X.exists_patchOut hdata,
    fun out hout => ⟨fun v' Dv' ξ' out' _ h' => X.error_ae_congr hout h', ?_⟩⟩⟩
  obtain ⟨hbE, hbP⟩ := hbd' F v Dv ξ out hout
  obtain ⟨dF₀, DdF₀, hsol₀, hzero₀⟩ := patch_exists_dF_zero_extension hout
  obtain ⟨dF₁, DdF₁, Dw, P₀, DP, hsol₁, _, hwD, hwother, hwoff, hPP, h10, hskew, hP1, hLp, hDw,
    hgrad, hid, hEz⟩ := X.identity hout (hscal E η Lam n H hH D hD kit tr c F v Dv ξ out hout)
  obtain ⟨hreg₀, hb₀⟩ := hbE dF₀ DdF₀ hsol₀ hzero₀
  have hdFeq : dF₁ =ᵐ[volume.restrict D.carrier] dF₀ := by
    have hu := (patch_dF_unique hd (hgeo E η Lam n H hH D hD) hp hdata.1 hsol₁ hsol₀).1
    refine ae_restrict_of_ae_restrict_of_subset ?_ hu
    intro x hx
    have h : vecEuclideanNorm (x - D.rootCenter) < 1.01 * D.rootRadius :=
      X.geom.subset_ball D X.geom.mem hx
    change vecEuclideanNorm (x - D.rootCenter) < 1.8 * D.rootRadius
    linarith only [h, X.geom.radius_pos D X.geom.mem]
  refine ⟨dF₀, DdF₀, Dw, P₀, DP, hsol₀, hreg₀, ?_, hwother, hwoff, hPP, h10, hskew, hP1, hLp,
    hDw, hgrad, hid, hEz, hb₀, hbP⟩
  filter_upwards [hwD, hdFeq] with x hx hx'
  rw [hx, hx']

end IsotropicDrift.Construction
