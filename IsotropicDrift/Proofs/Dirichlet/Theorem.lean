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
import IsotropicDrift.Proofs.Dirichlet.Claims
import IsotropicDrift.Proofs.Dirichlet.HolderCase
import IsotropicDrift.Proofs.Dirichlet.H1Case
import IsotropicDrift.Foundations.ConstitutiveCore.Core
import IsotropicDrift.Proofs.FixedObstacle.Scales

/-!
# Theorem `t.dirichlet`, final assembly

The paper, Section 15 (the proof of Theorem `t.dirichlet`) and
Section 4. `dirichlet_comparison_of_kit` is the statement
`dirichlet_comparison` for a fixed kit `(κ, kit)` satisfying the
specification of Section 8 at every parameter set. The statement is obtained by the choice of `(κ, kit)`
from `kit_exists`:

```
obtain ⟨κ, kit, hKit⟩ := kit_exists hd
exact dirichlet_comparison_of_kit d hd κ kit hKit
```

The multiplier is `C(p, s) = max(C_Hölder(p, s), C_{H¹}(p))`, and the threshold `R_D` is the
maximum of the two thresholds, so that the constants are chosen in the order of the statement.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
open IsotropicDrift.Foundations.ConstitutiveCore (stripBudgetConstant)
open IsotropicDrift.Proofs.Dirichlet

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Theorem `t.dirichlet`, per realization, for a kit `(κ, kit)` meeting the
specification of Section 8 at every parameter set (`kit_exists`). -/
theorem dirichlet_comparison_of_kit (d : ℕ) (hd : 3 ≤ d) (κ : KitConstants d) (kit : Kit d)
    (hKit : ∀ p, KitSpec κ p kit) :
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
  classical
  obtain ⟨C₁, hC₁, hH⟩ := holder_claim d hd
  obtain ⟨C₂, hC₂, hH1⟩ := h1_claim d hd
  let A := 2 * cRad d * cAttach d
  have hA : 0 < A :=
    mul_pos (mul_pos (by norm_num) (cRad_pos d)) (zero_lt_one.trans_le (one_le_cAttach d))
  unfold EventuallyDim
  apply Eventually.of_forall
  intro γA
  filter_upwards [(eventually_le_nhds κ.cStar_pos).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))] with cEff hcEff
  filter_upwards [eventually_ge_atTop (max ((κ.RStar + 1) * A) (90001 * A + A))] with rSep hrSep
  apply Eventually.of_forall
  intro cShell
  apply Eventually.of_forall
  intro cB
  apply Eventually.of_forall
  intro cCap
  filter_upwards [eventually_ge_atTop (max
    (C₁ * max 1 (Real.sqrt (stripBudgetConstant d rSep)) * κ.C ^ 2)
    (C₂ * max 1 (Real.sqrt (stripBudgetConstant d rSep)) * κ.C ^ 2))] with cDep hcDep
  apply Eventually.of_forall
  intro c0 K hγ hcE hrS hsh hc0 E hb hcap hdep α hα1 hα2
  have hRs : κ.RStar ≤ K.rSep / A - 1 := by
    refine le_sub_iff_add_le.mpr ((le_div_iff₀ hA).mpr ?_)
    rw [hrS]; exact (le_max_left _ _).trans hrSep
  have hsep : 90001 * A + A ≤ K.rSep := by
    rw [hrS]; exact (le_max_right _ _).trans hrSep
  have hE1 : C₁ * max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) * κ.C ^ 2 ≤ E.cDepth := by
    rw [hrS, hdep]; exact (le_max_left _ _).trans hcDep
  have hE2 : C₂ * max 1 (Real.sqrt (stripBudgetConstant d K.rSep)) * κ.C ^ 2 ≤ E.cDepth := by
    rw [hrS, hdep]; exact (le_max_right _ _).trans hcDep
  obtain ⟨m₁, hm₁⟩ := hH κ kit hKit K hα1 (hcE ▸ hcEff) hRs hsep E hE1
  obtain ⟨m₂, hm₂⟩ := hH1 κ kit hKit K hα1 (hcE ▸ hcEff) hRs hsep E hE2
  filter_upwards [eventually_ge_atTop (max m₁ m₂)] with m₀ hm₀
  intro S hSb CB
  obtain ⟨RD₁, hRD₁⟩ := hm₁ S (hSb ▸ (le_max_left _ _).trans hm₀) CB
  obtain ⟨RD₂, hRD₂⟩ := hm₂ S (hSb ▸ (le_max_right _ _).trans hm₀) CB
  refine ⟨max RD₁ RD₂, fun p s =>
    max (if h : (d : ℝ) < p ∧ 0 < s ∧ s ≤ 1 then
        Classical.choose (hRD₁ p s h.1 h.2.1 h.2.2) else 0)
      (if h : (d : ℝ) < p then Classical.choose (hRD₂ p h) else 0), ?_⟩
  intro p s hp hs hs1 Lam hLam hLam' a b hReal m hm1 hRD σ ρbar ρ Dρ h Dh H hStage hρ1 hρ2 hSB g
  have hc₁ := Classical.choose_spec (hRD₁ p s hp hs hs1)
  have hc₂ := Classical.choose_spec (hRD₂ p hp)
  intro U c e lhs dg Solves
  refine ⟨?_, ?_⟩
  · refine HolderClaim.mono (Cp := Classical.choose (hRD₁ p s hp hs hs1)) ?_
      (hc₁.2 Lam hLam hLam' a b hReal m hm1 ((le_max_left _ _).trans hRD) σ ρbar ρ Dρ h Dh H
        hStage hρ1 hρ2 hSB g)
    simp only [hp, hs, hs1, and_self, ↓reduceDIte]
    exact le_max_left _ _
  · refine H1Claim.mono (Cp := Classical.choose (hRD₂ p hp)) ?_
      (hc₂.2 Lam hLam hLam' a b hReal m hm1 ((le_max_right _ _).trans hRD) σ ρbar ρ Dρ h Dh H
        hStage hρ1 hρ2 hSB g)
    simp only [hp, ↓reduceDIte]
    exact le_max_right _ _

end IsotropicDrift.Construction
