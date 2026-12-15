/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.DensityMoment
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Frozen.Defs.IsCovariantField
public import IsotropicDrift.Frozen.Defs.IsCovariantHierarchy
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.IsJointlyStationary
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
import IsotropicDrift.Proofs.Dirichlet.Main
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Homogenization.Scales

/-!
# The internal Theorem A

The paper, Section 5 and Section 1
(`t.main` with `λ = 1`, the explicit exponent `e.main.rate` and the variant for `f ∈ H¹`),
deduced from the internal Theorem B (`t.structure`, Section 3), taken as the
hypothesis `hStructure`, and from `dirichlet_comparison` (`t.dirichlet`,
Section 4).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

/-- The internal Theorem A with `λ = 1` (`t.main`, Section 1), deduced
(Section 5) from the statement `hStructure` of the internal Theorem B and the
Dirichlet comparison theorem, for all admissible constants and with the explicit exponent
`e.main.rate`, taken with `s = 1` in (i).  The last clause is the variant for `f ∈ H¹`. -/
theorem homogenization_internal_of_inputs (d : ℕ) (hd : 3 ≤ d)
    (hStructure : EventuallyDim d fun K _ => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
      ∀ᶠ m₀ in atTop, ∀ S : ScaleParameters K α, S.mBase = m₀ →
      ∃ C c C₀ : ℝ, 0 < c ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
        (b : Ω → PDE.Vec d → PDE.Vec d),
        IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P 1 Lam a →
        ScaleDecomposition P 1 η α a bs → SignedPermutationSymmetry P a bs →
        IsDriftLimit P bs b →
      ∃ ρbar ahom : ℝ, 1 / 2 ≤ ρbar ∧ ρbar ≤ 2 ∧ 1 / 4 ≤ ahom ∧ ahom ≤ 4 ∧
      ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧ (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
        (∀ R : ℝ, 1 ≤ R →
          P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
          P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∃ (σ : ℕ → ℝ) (ρ : ℕ → Ω → PDE.Vec d → ℝ) (Dρ : ℕ → Ω → PDE.Vec d → PDE.Vec d)
        (h : ℕ → Ω → PDE.Vec d → PDE.Mat d) (Dh : ℕ → Ω → Fin d → Fin d → PDE.Vec d → PDE.Vec d)
        (H : ℕ → Ω → Set (Label d)),
        (∀ n : ℕ,
          Measurable (Function.uncurry (ρ n)) ∧ Measurable (Function.uncurry (h n)) ∧
          IsCovariantField a bs (ρ n) ∧ IsCovariantField a bs (h n) ∧
          IsCovariantHierarchy a bs (H n) ∧
          ∀ ω, IsStageData S n (σ n) (ρ n ω) (Dρ n ω) (h n ω) (Dh n ω) (H n ω)) ∧
        -- (i)
        (∀ n : ℕ, densityMoment P (ρ n) (K.upsilon α) ≤ ENNReal.ofReal (4 * 2 ^ K.upsilon α) ∧
          |(∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρ n ω x)) ∂P).toReal - ρbar| +
              |σ n / (ρbar * ahom) - 1| ≤ S.r n ^ (-(K.tau α / 2))) ∧
        -- (ii)
        (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → Xbd ω ≤ (3 : ℝ) ^ m →
          StructureBoundsAt S C (a ω) (b ω) (σ (S.stage m)) (ρ (S.stage m) ω)
            (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) m) ∧
        -- (iii)
        (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → X ω ≤ (3 : ℝ) ^ m →
          StructureSourceBoundsAt S C (a ω) (b ω) (σ (S.stage m)) (ρ (S.stage m) ω)
            (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) ρbar m) ∧
        -- (iv)
        ∃ (ρinv : Ω → PDE.Vec d → ℝ) (Dρinv : Ω → PDE.Vec d → PDE.Vec d),
          Measurable (Function.uncurry ρinv) ∧ IsCovariantField a bs ρinv ∧
          IsJointlyStationary P a bs
            (Sum.elim (fun n : ℕ => ρ n)
              (Sum.elim (fun (q : ℕ × Fin d × Fin d) ω x => h q.1 ω x q.2.1 q.2.2)
                (fun _ : Unit => ρinv))) ∧
          (∀ᵐ ω ∂P,
            TendstoLocallyUniformly (fun n => ρ n ω) (fun x => ρbar * ρinv ω x) atTop ∧
            Continuous (ρinv ω) ∧ (∀ x, 0 < ρinv ω x) ∧
            IsW1pLocWithGrad (2 * d : ℕ) (ρinv ω) (Dρinv ω) ∧
            ∀ φ : PDE.WeakTestFunction (Set.univ : Set (PDE.Vec d)),
              Integrable (fun x => PDE.vecDot
                (PDE.matVecMul (a ω x).transpose (Dρinv ω x) + ρinv ω x • b ω x)
                (fun i => φ.partialDeriv i x)) ∧
              ∫ x, PDE.vecDot
                (PDE.matVecMul (a ω x).transpose (Dρinv ω x) + ρinv ω x • b ω x)
                (fun i => φ.partialDeriv i x) = 0) ∧
          ∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρinv ω x)) ∂P = 1 ∧
          densityMoment P ρinv (K.upsilon α) ≤ ENNReal.ofReal (4 * 4 ^ K.upsilon α)) :
    EventuallyDim d fun K _ => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    ∀ᶠ m₀ in atTop, ∀ S : ScaleParameters K α, S.mBase = m₀ →
    ∃ c C₀ : ℝ, 0 < c ∧ ∃ C : ℝ → ℝ → ℝ,
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (b : Ω → PDE.Vec d → PDE.Vec d),
      IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P 1 Lam a →
      ScaleDecomposition P 1 η α a bs → SignedPermutationSymmetry P a bs →
      IsDriftLimit P bs b →
    ∃ ahom : ℝ, 1 / 4 ≤ ahom ∧ ahom ≤ 4 ∧
    ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧ (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
      (∀ R : ℝ, 1 ≤ R →
        P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
      ∀ g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p),
        let U := triadicCube d m
        let lhs := fun u w : PDE.H1Function U =>
          ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * avgLpNorm 2 U (fun x => u.toFun x - w.toFun x)
        let dg := avgLpNorm (ENNReal.ofReal p) U (fun x => PDE.vecEuclideanNorm (g.grad x))
        let SolA := fun (f : PDE.Vec d → ℝ) (u : PDE.H1Function U) =>
          HasBoundaryValues u g ∧ IsWeakSolution U (a ω) (b ω) f u
        let SolH := fun (f : PDE.Vec d → ℝ) (u : PDE.H1Function U) =>
          HasBoundaryValues u g ∧
            IsWeakSolution U (fun _ => ahom • (1 : PDE.Mat d)) 0 f u
        (∀ f : PDE.Vec d → ℝ, holderSeminorm (closure U) s f < ⊤ →
          UniquelySolvable (SolA f) ∧ UniquelySolvable (SolH f) ∧
          ∀ u w : PDE.H1Function U, SolA f u → SolH f w →
            (Xbd ω ≤ 3 ^ m → (∀ x ∈ closure U, f x = 0) →
              lhs u w ≤ ENNReal.ofReal
                (C p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) * dg) ∧
            (X ω ≤ 3 ^ m →
              lhs u w ≤ ENNReal.ofReal
                  (C p s * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m))) *
                (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f +
                  ENNReal.ofReal ((3 : ℝ) ^ ((1 + s) * m)) * holderSeminorm U s f))) ∧
        ∀ f : PDE.H1Function U, X ω ≤ 3 ^ m →
          UniquelySolvable (SolA f.toFun) ∧ UniquelySolvable (SolH f.toFun) ∧
          ∀ u w : PDE.H1Function U, SolA f.toFun u → SolH f.toFun w →
            lhs u w ≤ ENNReal.ofReal
                (C p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) *
              (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f.toFun +
                ENNReal.ofReal ((3 : ℝ) ^ (2 * (m : ℝ))) *
                  avgLpNorm 2 U (fun x => PDE.vecEuclideanNorm (f.grad x))) := by
  refine IsotropicDrift.Construction.eventuallyDim_mono ?_
    (eventuallyDim_and hStructure (dirichlet_comparison d hd))
  intro K _ hK α hα hαd
  filter_upwards [hK.1 α hα hαd, hK.2 α hα hαd] with m₀ hB hD S hS
  obtain ⟨CB, c, C₀, hc, hev⟩ := hB S hS
  obtain ⟨RD, C, hDir⟩ := hD S hS CB
  obtain ⟨C₁, C', hDed⟩ := HomogInternal.homogenization_at_scales.{u} d hd S CB c C₀ RD hc C
    (fun p s hp hs hs₁ Lam hL hLc a b hReal m hm hRD σ ρbar ρ Dρ h Dh H hSt hρ₁ hρ₂ hBd g => by
      have hD' := hDir p s hp hs hs₁ Lam hL hLc a b hReal m hm hRD σ ρbar ρ Dρ h Dh H hSt
        hρ₁ hρ₂ hBd g
      refine ⟨fun f hf hsrc => ?_, fun f hsrc => ?_⟩
      · obtain ⟨hsolve, hest⟩ := hD'.1 f hf hsrc
        exact ⟨hsolve.2.1, fun v w hv hw => hest v w hv.1 hv.2 hw.1 hw.2⟩
      · obtain ⟨hsolve, hest⟩ := hD'.2 f hsrc
        exact ⟨hsolve.2.1, fun v w hv hw => hest v w hv.1 hv.2 hw.1 hw.2⟩)
  refine ⟨c, C₁, hc, C', ?_⟩
  filter_upwards [hev, Ioc_mem_nhdsGT K.c0_pos] with η hη hηI Lam hL hLη Ω _ P _ a bs b
    hEnv hStat hEll hScale hSymm hLim
  obtain ⟨ρbar, ahom, hρ₁, hρ₂, ha₁, ha₂, Xbd, X, hmb, hmX, hord, htail,
    σ, ρ, Dρ, h, Dh, H, hStage, hMean, hBounds, hSource, -⟩ :=
    hη Lam hL hLη Ω P a bs b hEnv hStat hEll hScale hSymm hLim
  exact ⟨ahom, ha₁, ha₂, hDed η hηI.1 hηI.2 Lam hL hLη Ω P a bs b hEnv hEll hScale hLim
    ρbar ahom hρ₁ hρ₂ ha₁ Xbd X hmb hmX hord htail σ ρ Dρ h Dh H
    (fun n => (hStage n).2.2.2.2.2)
    (fun n => (le_add_of_nonneg_left (abs_nonneg _)).trans (hMean n).2)
    hBounds hSource⟩

end IsotropicDrift.Construction

end
