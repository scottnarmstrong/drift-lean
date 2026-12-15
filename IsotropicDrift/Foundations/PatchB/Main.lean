/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Foundations.PatchB.Core
import IsotropicDrift.Foundations.PatchB.Hierarchy
import IsotropicDrift.Foundations.PatchB.Strong
import IsotropicDrift.Foundations.PatchB.Sup
import IsotropicDrift.Foundations.PatchB.Unique
import IsotropicDrift.Foundations.PatchCore.ParamsBridge
import IsotropicDrift.Foundations.PatchCore.Standing
import IsotropicDrift.Proofs.Holes.ScaleBounds

/-!
# `l.patch`(b) from `l.patch`(a) (Section 11, proof Section 11)

The Neumann series `F = Σ 𝖲^k 𝐯` with `𝖲F = 𝐯 d_F|_D` (norm at most `½ κ_D ≤ 1/4`, by `l.patch`(a) with
`½ C_d`) gives `F = (1 + d_F) 𝐯`, `‖F‖ ≤ (4/3)‖𝐯‖`, hence `u = 1 + d_F`; the remaining clauses follow
from the estimates of `l.patch`(a) for the data `(u𝐯, 0, 0)` (see `PatchB.Core`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open IsotropicDrift.Foundations.PatchB

variable {d : ℕ}

/-- **`l.patch`(b)** (Section 11) from `l.patch`(a) in the form produced by the final assembly of its
proof (Section 11). -/
theorem patch_b_of_patch_a_strong (hd : 3 ≤ d)
    (h_patch_a : ∀ κ : KitConstants d, ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ C : ℝ, C₁ ≤ C →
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
                      (fun y => matTVec (c y) (Dv y) + ξ y)))) :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
      let c := gaugedCoeff a ρ h
      let R := D.rootRadius
      ∀ vv : PDE.Vec d → PDE.Vec d, VecMemLp (2 * d : ℕ) D.carrier vv →
        p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * R ^ (1 / 2 : ℝ) *
            (vecLpNorm (2 * d : ℕ) D.carrier vv).toReal < 1 / 2 →
        ∃ (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
          IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
            (vecIndicator D.carrier (fun x => u x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0) u Du ∧
          IsW1pLocOnWithGrad (eBall D.rootCenter (1.8 * R)) (2 * d : ℕ) u Du ∧
          (∀ (u' : PDE.Vec d → ℝ) (Du' : PDE.Vec d → PDE.Vec d),
            IsDirichletSolution (eBall D.rootCenter (1.8 * R)) (fun x => (c x).transpose)
              (vecIndicator D.carrier (fun x => u' x • vv x)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
              u' Du' →
              u' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * R))] u ∧
              Du' =ᵐ[volume.restrict (eBall D.rootCenter (1.8 * R))] Du) ∧
          (∀ᵐ x ∂volume.restrict (eBall D.rootCenter (1.8 * R)), 0 < u x) ∧
          ENNReal.ofReal (R ^ (-(1 / 2 : ℝ))) *
              eLpNorm (fun x => u x - 1) ⊤ (volume.restrict (eBall D.rootCenter (1.8 * R))) ≤
            ENNReal.ofReal (2 * p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α)) *
              vecLpNorm (2 * d : ℕ) D.carrier vv ∧
          ∀ out : PatchOut d,
            IsPatchOut p kit n H tr D c (fun x => u x • vv x) (fun _ => 0) (fun _ => 0) (fun _ => 0) out →
            (∀ᵐ x ∂volume.restrict D.carrier, 1 + out.w x = u x) ∧
            eLpNorm (fun x => out.w x) ⊤ volume ≤
              eLpNorm (fun x => u x - 1) ⊤ (volume.restrict (eBall D.rootCenter (1.8 * R))) ∧
            vecLpNorm (2 * d : ℕ) Set.univ out.E ≤
              ENNReal.ofReal (p.E.cDepth * p.E.cDepth ^ (n + 1) * p.S.r n ^ (2 * p.K.delta1 p.α)) *
                vecLpNorm (2 * d : ℕ) D.carrier vv ∧
            ∀ᵐ x ∂volume, x ∈ eBall D.rootCenter (1.65 * R) \
                (D.carrier ∩ ballsSet (dilatedBalls p n H ⟨(tr + 2) % 8, Nat.mod_lt _ (by decide)⟩)) →
              ENNReal.ofReal (matNorm (out.P x)) ≤
                ENNReal.ofReal ((2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * p.S.r n ^ (2 * p.K.delta1 p.α) *
                  R ^ (1 / 2 : ℝ)) * vecLpNorm (2 * d : ℕ) D.carrier vv := by
  intro κ
  obtain ⟨C₁, hC₁, hA⟩ := h_patch_a κ
  obtain ⟨CU, hCU, hUh⟩ := patch_b_unique hd κ
  have hX := hA C₁ le_rfl
  have hP := ForHierarchyScales.and (patch_b_geometry hd)
    (ForHierarchyScales.and (Foundations.PatchCore.patch_standing hd κ)
      (ForHierarchyScales.and hUh (patch_b_sup hd)))
  refine ⟨C₁, hC₁, ?_⟩
  unfold ForHierarchyScales EventuallyDim EventuallyScales at hP
  unfold EventuallyDim EventuallyScales at hX ⊢
  filter_upwards [hP, hX] with γA hP hX
  filter_upwards [hP, hX] with cEff hP hX
  filter_upwards [hP, hX] with rSep hP hX
  filter_upwards [hP, hX] with cShell hP hX
  filter_upwards [hP, hX] with cB hP hX
  filter_upwards [hP, hX] with cCap hP hX
  filter_upwards [hP, hX, eventually_ge_atTop (CU * C₁)] with cDep hP hX hT
  filter_upwards [hP, hX] with c0 hP hX
  intro K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd
  filter_upwards [hP K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd,
    hX K h₁ h₂ h₃ h₄ h₅ E h₆ h₇ h₈ α hα hαd] with m hP hX
  filter_upwards [hP, hX] with η hP hX
  intro S hS Lam hLam₁ hLam₂ kit hkit
  obtain ⟨hgeo, hstd, hU, hsup⟩ := hP S hS
  have hX' : PatchAStrong C₁ ⟨K, E, α, S, η, Lam⟩ kit := hX S hS Lam hLam₁ hLam₂ kit hkit
  have hT' : CU * C₁ ≤ E.cDepth := h₈ ▸ hT
  intro n H hH D tr hD htr a ρ Dρ h Dh hp
  obtain ⟨hR, hDm, hDB⟩ := hgeo n H hH D hD
  exact patch_b_at hd hp hR hDm hDB (hX' n H hH D tr hD htr a ρ Dρ h Dh hp)
    (fun vv hvv hκ u u' Du Du' h₁ h₂ =>
      hU E η Lam C₁ hC₁ n H hH D hD tr htr (hstd E η Lam) kit.ext hkit.2.1 a ρ Dρ h Dh hp hT'
        vv hvv hκ u u' Du Du' h₁ h₂)
    (fun F out hout hwm => hsup E η Lam n H hH D hD kit tr (gaugedCoeff a ρ h) F out hout hwm)

end IsotropicDrift.Construction

end
