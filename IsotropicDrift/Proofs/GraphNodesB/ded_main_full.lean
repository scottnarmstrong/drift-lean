/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
import IsotropicDrift.Proofs.Final.Structure
import IsotropicDrift.Proofs.Dirichlet.Main
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Foundations.MainDeduction.Main
import IsotropicDrift.Proofs.GraphNodes.ded_main

/-!
# Graph node `ded#main`

Section 5.  The two estimates of Theorem `t.main` and the variant for an `H¹`
source, for every `λ ≤ Λ ≤ (1 + η) λ` with `η ≤ η₀`, with the restored factors `λ⁻¹` on the
source and `λ` on `ā`, the minimal scales enlarged by a deterministic threshold, and the
explicit exponent `e.main.rate`.

`MainDeduction.main_deduction` is the deduction.  Here all three of its premises are
discharged: `t.structure` is `Construction.structure_internal`, `t.dirichlet` is
`Construction.dirichlet_comparison`, and the rough Dirichlet problem is
`GraphNodes.graphNode_rough_dirichlet_clause`.  The dimensional constants are taken in the
order of `d.parameters` (`Construction.EventuallyDim`), then `α`, then the base exponent; the
constants `η₀`, `c`, `C₁` and `C'(p, s)` are chosen before `λ`, `Λ`, `η`, the probability
space and the environment.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.GraphNodesB

open IsotropicDrift.Construction

/-- **`ded#main`** (Section 5), unconditional: the two estimates of `t.main` and
the `H¹`-source variant, with `λ` restored. -/
theorem graphNodeB_ded_main_full (d : ℕ) (hd : 3 ≤ d) :
    EventuallyDim d fun K _ => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    ∀ᶠ m₀ in atTop, ∀ S : ScaleParameters K α, S.mBase = m₀ →
    ∃ η₀ c C₁ : ℝ, 0 < η₀ ∧ η₀ ≤ K.c0 ∧ 0 < c ∧ ∃ C' : ℝ → ℝ → ℝ,
      ∀ lam Lam η : ℝ, 0 < lam → lam ≤ Lam → 0 < η → η ≤ η₀ → Lam ≤ (1 + η) * lam →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → Vec d → Mat d) (bs : ℕ → Ω → Vec d → Vec d) (b : Ω → Vec d → Vec d),
        IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P lam Lam a →
        ScaleDecomposition P lam η α a bs → SignedPermutationSymmetry P a bs →
        IsDriftLimit P bs b →
      ∃ ahom : ℝ, lam / 4 ≤ ahom ∧ ahom ≤ 4 * Lam ∧
      ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧
        (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
        (∀ R : ℝ, 1 ≤ R →
          P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₁ * Real.exp (-c * Real.log R ^ 2)) ∧
          P {ω | R < X ω} ≤ ENNReal.ofReal (C₁ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → ∀ g : W1pFunction (triadicCube d m) (ENNReal.ofReal p),
      let U := triadicCube d m
      let lhs := fun u w : H1Function U =>
        ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * avgLpNorm 2 U (fun x => u.toFun x - w.toFun x)
      let dg := avgLpNorm (ENNReal.ofReal p) U (fun x => vecEuclideanNorm (g.grad x))
      let SolA := fun (f : Vec d → ℝ) (u : H1Function U) =>
        HasBoundaryValues u g ∧ IsWeakSolution U (a ω) (b ω) f u
      let SolH := fun (f : Vec d → ℝ) (w : H1Function U) =>
        HasBoundaryValues w g ∧ IsWeakSolution U (fun _ => ahom • (1 : Mat d)) 0 f w
      (∀ f : Vec d → ℝ, holderSeminorm (closure U) s f < ⊤ →
        UniquelySolvable (SolA f) ∧ UniquelySolvable (SolH f) ∧
        ∀ u uhom : H1Function U, SolA f u → SolH f uhom →
          (Xbd ω ≤ (3 : ℝ) ^ m → (∀ x ∈ closure U, f x = 0) →
            lhs u uhom ≤ ENNReal.ofReal
              (C' p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) * dg) ∧
          (X ω ≤ (3 : ℝ) ^ m →
            lhs u uhom ≤ ENNReal.ofReal
                (C' p s * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m))) *
              (dg + ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 U f +
                ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ ((1 + s) * m)) * holderSeminorm U s f))) ∧
      ∀ f : H1Function U, UniquelySolvable (SolA f.toFun) ∧ UniquelySolvable (SolH f.toFun) ∧
        ∀ u uhom : H1Function U, SolA f.toFun u → SolH f.toFun uhom →
        X ω ≤ (3 : ℝ) ^ m →
          lhs u uhom ≤ ENNReal.ofReal
              (C' p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) *
            (dg + ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 U f.toFun +
              ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ (2 * (m : ℝ))) *
                avgLpNorm 2 U (fun x => vecEuclideanNorm (f.grad x))) := by
  refine eventuallyDim_mono ?_
    (eventuallyDim_and (structure_internal.{u} d hd) (dirichlet_comparison d hd))
  intro K _ hK α hα hαd
  filter_upwards [hK.1 α hα hαd, hK.2 α hα hαd] with m₀ hB hD S hS
  obtain ⟨CB, c, C₀, hc, hev⟩ := hB S hS
  obtain ⟨RD, C, hDir⟩ := hD S hS CB
  obtain ⟨η₁, hη₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  have hη₀ : 0 < min η₁ K.c0 := lt_min hη₁ K.c0_pos
  obtain ⟨C₁, C', hMain⟩ := MainDeduction.main_deduction.{u} d hd S (min η₁ K.c0) CB c C₀ RD hc
    (min_le_right _ _) C
    (fun p s hp hs hs₁ Lam hL hLc a b hReal m hm hRD σ ρbar ρ Dρ h Dh H hSt hρ₁ hρ₂ hBd g => by
      have hD' := hDir p s hp hs hs₁ Lam hL hLc a b hReal m hm hRD σ ρbar ρ Dρ h Dh H hSt
        hρ₁ hρ₂ hBd g
      refine ⟨fun f hf hsrc => ?_, fun f hsrc => ?_⟩
      · obtain ⟨hsolve, hest⟩ := hD'.1 f hf hsrc
        exact ⟨hsolve.2.1, fun v w hv hw => hest v w hv.1 hv.2 hw.1 hw.2⟩
      · obtain ⟨hsolve, hest⟩ := hD'.2 f hsrc
        exact ⟨hsolve.2.1, fun v w hv hw => hest v w hv.1 hv.2 hw.1 hw.2⟩)
    (fun Lam η hL hη hηle hLη Ω _ P _ a bs b hEnv hStat hEll hScale hSymm hLim => by
      have hη' : η ∈ Ioc 0 η₁ := ⟨hη, hηle.trans (min_le_left _ _)⟩
      obtain ⟨ρbar, ahom, hρ₁, hρ₂, ha₁, ha₂, Xbd, X, hmb, hmX, hord, htail,
        σ, ρ, Dρ, h, Dh, H, hStage, hMean, hBounds, hSource, -⟩ :=
        hsub hη' Lam hL hLη Ω P a bs b hEnv hStat hEll hScale hSymm hLim
      exact ⟨ρbar, ahom, hρ₁, hρ₂, ha₁, ha₂, Xbd, X, hmb, hmX, hord, htail,
        σ, ρ, Dρ, h, Dh, H, fun n ω => (hStage n).2.2.2.2.2 ω,
        fun n => (le_add_of_nonneg_left (abs_nonneg _)).trans (hMean n).2, hBounds, hSource⟩)
    (fun m {_ _ _} => GraphNodes.graphNode_rough_dirichlet_clause hd m)
  exact ⟨min η₁ K.c0, c, C₁, hη₀, min_le_right _ _, hc, C', hMain⟩

end IsotropicDrift.GraphNodesB

end
