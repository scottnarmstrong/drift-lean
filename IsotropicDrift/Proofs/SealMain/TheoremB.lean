/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
public import IsotropicDrift.Frozen.Defs.Label
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Frozen.Defs.DensityMoment
public import IsotropicDrift.Frozen.Defs.IsCovariantField
public import IsotropicDrift.Frozen.Defs.IsCovariantHierarchy
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.IsJointlyStationary
public import IsotropicDrift.Frozen.Defs.IsRandomEnvironment
public import IsotropicDrift.Frozen.Defs.Ellipticity
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Frozen.Defs.ScaleDecomposition
public import IsotropicDrift.Frozen.Defs.SignedPermutationSymmetry
public import IsotropicDrift.Frozen.Defs.NegNorm
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.EBall
public import IsotropicDrift.Frozen.Defs.StructureBounds
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
import IsotropicDrift.Construction.NonVacuity
import IsotropicDrift.Proofs.SealMain.Eventual

/-!
# Theorem B from the internal Theorem B (`t.structure`, Section 3)

The theorem `operator_at_large_scales` follows from the statement `structure_internal` (taken as the
hypothesis `hStruct`, written out verbatim): the constants `K` exist because `EventuallyDim` is not
an empty quantifier, the scale parameters `S` with `S.mBase = m₀` exist for `m₀ ≥ 1` large, the
threshold `η₀ ≤ K.c0` comes from the eventual choice of `η`, and `IsStageData`,
`StructureBoundsAt`, `StructureSourceBoundsAt` are unfolded into the `Frozen` conjuncts.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.SealMain

open IsotropicDrift.Construction

/-- Theorem B (`t.structure`) from the internal Theorem B. -/
theorem thmB_of_internal (d : ℕ) (hd : 3 ≤ d)
    (hStruct :
    EventuallyDim d fun K _ => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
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
    ∃ K : DimensionalConstants d,
    ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    ∃ S : ScaleParameters K α,
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ K.c0 ∧
    ∃ C c C₀ : ℝ, 0 < c ∧
    ∀ Lam η : ℝ, 1 ≤ Lam → 0 < η → η ≤ η₀ → Lam ≤ 1 + η →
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
      -- the stage data: ranges, regularity, measurability, covariance, admissibility
      (∀ n : ℕ, 1 / 2 ≤ σ n ∧ σ n ≤ 2 ∧
        Measurable (Function.uncurry (ρ n)) ∧ Measurable (Function.uncurry (h n)) ∧
        IsCovariantField a bs (ρ n) ∧ IsCovariantField a bs (h n) ∧
        IsCovariantHierarchy a bs (H n) ∧
        ∀ ω, Continuous (ρ n ω) ∧ (∀ x, 0 < ρ n ω x) ∧
          IsW1pLocWithGrad (2 * d : ℕ) (ρ n ω) (Dρ n ω) ∧
          (∀ x, (h n ω x).transpose = -h n ω x) ∧
          (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => h n ω x i j) (Dh n ω i j)) ∧
          IsAdmissibleHierarchy S n (H n ω)) ∧
      -- (i)
      (∀ n : ℕ, densityMoment P (ρ n) (K.upsilon α) ≤ ENNReal.ofReal (4 * 2 ^ K.upsilon α) ∧
        |(∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρ n ω x)) ∂P).toReal - ρbar| +
            |σ n / (ρbar * ahom) - 1| ≤ S.r n ^ (-(K.tau α / 2))) ∧
      -- (ii)
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → Xbd ω ≤ (3 : ℝ) ^ m →
        ∃ centers : Finset (PDE.Vec d), (centers.card : ℝ) ≤ C * (m : ℝ) ^ 2 ∧
          StructureBounds S C (a ω) (b ω) (S.stage m) (σ (S.stage m)) (ρ (S.stage m) ω)
            (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) m
            (⋃ x ∈ centers,
              eBall x (4 * Real.sqrt d * (3 : ℝ) ^ ((1 - K.tau α / 8) * m)))) ∧
      -- (iii)
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → X ω ≤ (3 : ℝ) ^ m →
        StructureBounds S C (a ω) (b ω) (S.stage m) (σ (S.stage m)) (ρ (S.stage m) ω)
            (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) m ∅ ∧
          ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
              negNorm (triadicCube d m) (fun x => ρ (S.stage m) ω x - ρbar) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ (-(K.tau α ^ 2 * m / 4))) ∧
          avgLpNorm 2 (triadicCube d m) (ρ (S.stage m) ω) ≤ 3) ∧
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
        densityMoment P ρinv (K.upsilon α) ≤ ENNReal.ofReal (4 * 4 ^ K.upsilon α)
  := by
  have _ : 3 ≤ d := hd
  obtain ⟨K, E, hK⟩ := EventuallyDim.exists hStruct
  refine ⟨K, fun α hα hαd => ?_⟩
  obtain ⟨m₀, hm₀, hm₁⟩ := ((hK α hα hαd).and (eventually_ge_atTop 1)).exists
  let S : ScaleParameters K α := ⟨hα, m₀, hm₁⟩
  obtain ⟨C, c, C₀, hc, hη⟩ := hm₀ S rfl
  obtain ⟨η₀, hη₀, hη₀c, hη₀'⟩ := sealMain_exists_threshold hη K.c0_pos
  refine ⟨S, η₀, hη₀, hη₀c, C, c, C₀, hc, ?_⟩
  intro Lam η hL hηpos hηle hLη Ω _ P _ a bs b hEnv hStat hEll hScale hSymm hLim
  obtain ⟨ρbar, ahom, hρ₁, hρ₂, ha₁, ha₂, Xbd, X, hmb, hmX, hord, htail,
    σ, ρ, Dρ, h, Dh, H, hStage, hI, hII, hIII, hIV⟩ :=
    hη₀' η hηpos hηle Lam hL hLη Ω P a bs b hEnv hStat hEll hScale hSymm hLim
  obtain ⟨ω₀⟩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  refine ⟨ρbar, ahom, hρ₁, hρ₂, ha₁, ha₂, Xbd, X, hmb, hmX, hord, htail,
    σ, ρ, Dρ, h, Dh, H, ?_, hI, ?_, ?_, hIV⟩
  · intro n
    obtain ⟨hm1, hm2, hc1, hc2, hc3, hst⟩ := hStage n
    obtain ⟨s1, s2, -⟩ := hst ω₀
    refine ⟨s1, s2, hm1, hm2, hc1, hc2, hc3, fun ω => ?_⟩
    obtain ⟨-, -, r3, r4, r5, r6, r7, r8⟩ := hst ω
    exact ⟨r3, r4, r5, r6, r7, r8⟩
  · exact hII
  · filter_upwards [hIII] with ω hω m hm hX
    exact hω m hm hX

end IsotropicDrift.SealMain

end
