/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.Install

/-!
# The two statements of `l.patch`

`PatchAStrong` is the form of `l.patch`(a) produced by its proof (Section 11), with `½ C_d` in the
first estimate and `½ · 2^{C(n+10)²}` in the bound of `P`; `PatchBBody` is the body of
`l.patch`(b) (Section 11). Both are written for fixed parameters `(C, p, kit)`, and split into the
hypotheses on the hole data (`PatchAStrong`, `PatchBBody`) and the conclusion at one hole
(`PatchAStrongAt`, `PatchBBodyAt`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Foundations.PatchB

open Construction

variable {d : ℕ}

/-- The body of `l.patch`(a) with the constants `½ C_d` and `½ · 2^{C(n+10)²}` of Section 11 (conclusion at one hole). -/
@[expose] def PatchAStrongAt (C : ℝ) (p : ConstructionParams d) (kit : Kit d) (n : ℕ) (H : Set (Label d))
    (tr : ℕ) (D : Hole d) (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ)
    (h : PDE.Vec d → PDE.Mat d) : Prop :=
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
                      (fun y => matTVec (c y) (Dv y) + ξ y)))

/-- The body of `l.patch`(a) with the constants `½ C_d` and `½ · 2^{C(n+10)²}` of Section 11 -/
@[expose] def PatchAStrong (C : ℝ) (p : ConstructionParams d) (kit : Kit d) : Prop :=
  ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
    PatchAStrongAt C p kit n H tr D a ρ h

/-- The body of `l.patch`(b) (Section 11) (conclusion at one hole). -/
@[expose] def PatchBBodyAt (C : ℝ) (p : ConstructionParams d) (kit : Kit d) (n : ℕ) (H : Set (Label d))
    (tr : ℕ) (D : Hole d) (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ)
    (h : PDE.Vec d → PDE.Mat d) : Prop :=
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
                  R ^ (1 / 2 : ℝ)) * vecLpNorm (2 * d : ℕ) D.carrier vv

/-- The body of `l.patch`(b) (Section 11) -/
@[expose] def PatchBBody (C : ℝ) (p : ConstructionParams d) (kit : Kit d) : Prop :=
  ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy p.S n H →
      ∀ (D : Hole d) (tr : ℕ), D ∈ holes p H → (tr = 0 ∨ tr = 2) →
      ∀ (a : PDE.Vec d → PDE.Mat d) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
        (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        PatchHyp p C n H tr D a ρ Dρ h Dh →
    PatchBBodyAt C p kit n H tr D a ρ h

end IsotropicDrift.Foundations.PatchB

end
