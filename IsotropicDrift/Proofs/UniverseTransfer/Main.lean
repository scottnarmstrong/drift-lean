/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Frozen.Defs.DensityMoment
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Frozen.Defs.IsCovariantField
public import IsotropicDrift.Frozen.Defs.IsCovariantHierarchy
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.IsJointlyStationary
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.UniverseTransfer.ConclusionComap
import IsotropicDrift.Proofs.UniverseTransfer.Factorization

/-!
# Universe transfer for the internal Theorem B

`structure_internal_univ`: the statement `structure_internal` (
Section 3) stated for probability spaces `Ω : Type` (the hypothesis `h0`, written out)
implies the same statement for `Ω : Type u` (the conclusion, exactly the statement).  The proof factors
the environment through a space in `Type` (`exists_environment_factorization`), pushes the
hypotheses forward, applies `h0` there and pulls the conclusion back.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.UniverseTransfer

open IsotropicDrift.Construction

private theorem exists_measurable_null_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∃ Z : Set Ω, MeasurableSet Z ∧ P Z = 0 ∧ ∀ ω, ω ∉ Z → p ω := by
  obtain ⟨Z, hsub, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Z, hZm, hZ0, fun ω hω => ?_⟩
  by_contra hp
  exact hω (hsub hp)

/-- **Universe transfer for `structure_internal`.** The hypothesis `h0` is the statement with
`Ω : Type`; the conclusion is the statement with `Ω : Type u`. -/
theorem structure_internal_univ (d : ℕ) (hd : 3 ≤ d)
    (h0 : EventuallyDim d fun K _ => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
      ∀ᶠ m₀ in atTop, ∀ S : ScaleParameters K α, S.mBase = m₀ →
      ∃ C c C₀ : ℝ, 0 < c ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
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
          densityMoment P ρinv (K.upsilon α) ≤ ENNReal.ofReal (4 * 4 ^ K.upsilon α)
    ) :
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
        densityMoment P ρinv (K.upsilon α) ≤ ENNReal.ofReal (4 * 4 ^ K.upsilon α) := by
  refine eventuallyDim_mono (fun K E hK => ?_) h0
  intro α hα1 hαd
  filter_upwards [hK α hα1 hαd] with m₀ hm₀ S hS
  obtain ⟨C, c, C₀, hc, hη⟩ := hm₀ S hS
  refine ⟨C, c, C₀, hc, ?_⟩
  filter_upwards [hη] with η hη Lam hL1 hL2 Ω _ P _ a bs b henv hstat hell hscale hsym hdrift
  have hd1 : 1 ≤ d := by omega
  obtain ⟨Z, hZm, hZ0, hZg⟩ := exists_measurable_null_good (P := P) (hell.and hdrift)
  obtain ⟨Ω₁, _, π, a₁, bs₁, Z', hπ, hsurj, h₁, ha, hb, hZ'm, hZZ'⟩ :=
    exists_environment_factorization henv hZm
  have key := hη Lam hL1 hL2 Ω₁ (P.map π) a₁ bs₁ (driftOn hsurj b) h₁ (stationarity_map hπ ha hb h₁ hstat)
    (ellipticity_map hπ hsurj ha hZZ' hZ'm hZ0 fun ω hω => (hZg ω hω).1)
    (scaleDecomposition_map hd1 hπ ha hb h₁ hscale)
    (signedPermutationSymmetry_map hπ ha hb h₁ hsym)
    (driftLimit_map hπ hsurj hb hZZ' hZ'm hZ0 fun ω hω => (hZg ω hω).2)
  exact structureConclusion_comap hd1 hπ hsurj ha hb h₁ hZZ' hZ0 (fun ω hω => (hZg ω hω).2) key

end IsotropicDrift.UniverseTransfer

end
