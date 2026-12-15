/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.GaugedDrift
import IsotropicDrift.Proofs.Dirichlet.Theorem
import IsotropicDrift.Proofs.KitExists.KitExists

/-!
# Theorem `t.dirichlet`

The paper, Section 4 and Section 15: the
per-realization comparison of `dirichlet_comparison_of_kit`, for the kit of `kit_exists`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

/-- Theorem `t.dirichlet`, per realization. `C_B` is the constant of the bounds of
`t.structure`(ii),(iii); `R_D` depends on `(d, α, C_B)` and the scales, `C` also on `(p, s)`.
The contrast is only `Λ ≤ 1 + c₀` (Section 6). The bounds (iii) are assumed only if the
source does not vanish; the second part is the variant for `f ∈ H¹`, with `s = 1`. -/
theorem dirichlet_comparison (d : ℕ) (hd : 3 ≤ d) :
    EventuallyDim d fun K _ => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    ∀ᶠ m₀ in atTop, ∀ S : ScaleParameters K α, S.mBase = m₀ →
    ∀ CB : ℝ, ∃ RD : ℝ, ∃ C : ℝ → ℝ → ℝ,
    ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
    ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + K.c0 →
    ∀ (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d),
      InRealizationSpace Lam ⟨a, fun _ => b⟩ →
    ∀ m : ℕ, 1 ≤ m → RD ≤ (3 : ℝ) ^ m →
    ∀ (σ ρbar : ℝ) (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d)
      (h : PDE.Vec d → PDE.Mat d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d)
      (H : Set (Label d)),
      IsStageData S (S.stage m) σ ρ Dρ h Dh H → 1 / 2 ≤ ρbar → ρbar ≤ 2 →
      StructureBoundsAt S CB a b σ ρ Dρ h Dh H m →
    ∀ g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p),
      let U := triadicCube d m
      let c := gaugedCoeff a ρ h
      let e := gaugedDrift a b ρ Dρ Dh
      let lhs := fun u w : PDE.H1Function U =>
        ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * avgLpNorm 2 U (fun x => u.toFun x - w.toFun x)
      let dg := avgLpNorm (ENNReal.ofReal p) U (fun x => PDE.vecEuclideanNorm (g.grad x))
      let Solves := fun (f : PDE.Vec d → ℝ) =>
        UniquelySolvable (fun u => HasBoundaryValues u g ∧
          IsWeakSolution U c e (fun x => ρ x * f x) u) ∧
        UniquelySolvable (fun w => HasBoundaryValues w g ∧
          IsWeakSolution U (fun _ => σ • (1 : PDE.Mat d)) 0 (fun x => ρbar * f x) w)
      (∀ f : PDE.Vec d → ℝ, holderSeminorm (closure U) s f < ⊤ →
        ((∃ x ∈ closure U, f x ≠ 0) →
          StructureSourceBoundsAt S CB a b σ ρ Dρ h Dh H ρbar m) →
        Solves f ∧ ∀ u w : PDE.H1Function U,
          HasBoundaryValues u g → IsWeakSolution U c e (fun x => ρ x * f x) u →
          HasBoundaryValues w g →
          IsWeakSolution U (fun _ => σ • (1 : PDE.Mat d)) 0 (fun x => ρbar * f x) w →
          lhs u w ≤
            ENNReal.ofReal (C p s * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m))) *
              (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f +
                ENNReal.ofReal ((3 : ℝ) ^ ((1 + s) * m)) * holderSeminorm U s f)) ∧
      ∀ f : PDE.H1Function U,
        (¬ f.toFun =ᵐ[volume.restrict U] 0 →
          StructureSourceBoundsAt S CB a b σ ρ Dρ h Dh H ρbar m) →
        Solves f.toFun ∧ ∀ u w : PDE.H1Function U,
          HasBoundaryValues u g → IsWeakSolution U c e (fun x => ρ x * f.toFun x) u →
          HasBoundaryValues w g →
          IsWeakSolution U (fun _ => σ • (1 : PDE.Mat d)) 0 (fun x => ρbar * f.toFun x) w →
          lhs u w ≤
            ENNReal.ofReal (C p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) *
              (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f.toFun +
                ENNReal.ofReal ((3 : ℝ) ^ (2 * (m : ℝ))) *
                  avgLpNorm 2 U (fun x => PDE.vecEuclideanNorm (f.grad x))) := by
  obtain ⟨κ, kit, hKit⟩ := kit_exists hd
  exact dirichlet_comparison_of_kit d hd κ kit hKit

end IsotropicDrift.Construction

end
