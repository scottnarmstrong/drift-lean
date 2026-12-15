/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
public import IsotropicDrift.Frozen.Defs.Label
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
public import IsotropicDrift.Frozen.Defs.DimensionalConstants
public import PDEFoundation.Sobolev.H1.Basic
public import PDEFoundation.Sobolev.W1p.Basic
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Frozen.Defs.ShiftField
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.SealMain.TheoremAExplicit
import IsotropicDrift.Proofs.ClosingFinal.HomogenizationInternal

/-!
# The explicit form of Theorem A from `update_a`, `update_c`, `update_d`

`thmAexplicit_of_update_acd` has exactly the conclusion of the statement; it is the
`SealMain` reduction applied to `homogenization_internal_of_update_acd`.

Source: Section 1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.ClosingFinal

open IsotropicDrift.Construction

/-- The theorem `quantitative_dirichlet_homogenization_explicit` from `update_a`, `update_c`, `update_d`. -/
theorem thmAexplicit_of_update_acd (d : ℕ) (hd : 3 ≤ d)
    -- `update_a`
    (h_update_a :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
      (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
        (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
      (∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
          (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) ∧
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
        let jj' : PDE.Vec d → PDE.Mat d := fun x =>
          (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
        IsW1pLocWithGrad (2 * d : ℕ) (run.upd n ω).rho (run.upd n ω).drho ∧
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.upd n ω).h x i j)
          ((run.upd n ω).dh i j)) ∧
        (∀ x, IsSkew ((run.upd n ω).h x)) ∧
        (∀ x, 0 < χ x) ∧
        (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
          (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels → OpNormLe (jj' x) B) ∧
          A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
        (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
          |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
          OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
            (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
              |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
        (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
          OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)))
    -- `update_c`
    (h_update_c :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
        good p kit run (n + 1) z ω →
        (∀ D : Hole d, IsSelectedHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D →
          (D.carrier ∩ cube (latticePoint z) (34 * p.S.r (n + 1))).Nonempty →
          IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω D) ∧
        ∀ x : PDE.Vec d, cube x (p.S.r (n + 1)) ⊆ cube (latticePoint z) (34 * p.S.r (n + 1)) →
          ENNReal.ofReal (p.S.r (n + 1)) *
              avgLpNorm (2 * d : ℕ) (cube x (p.S.r (n + 1)))
                (((RepairCtx.ofRun p (good p kit run) run ω).mask n)ᶜ.indicator fun y => PDE.vecEuclideanNorm
                  (gaugedDrift ω.a (ω.b (p.S.m (n + 1))) (run.upd n ω).rho (run.upd n ω).drho
                    (run.upd n ω).dh y)) ≤
            ENNReal.ofReal (1 / 2 * p.S.eps (n + 1) * p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ))))
    -- `update_d`
    (h_update_d :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      IsStepReferenceScalar p P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      IsLocalEvents p.Lam (p.S.m n) (29 * p.S.r (n + 1)) (stageTest p kit run n) ∧
      IsCovariantEvents (fun z ω => InRealizationSpace p.Lam ω ∧ stageTest p kit run n z ω) ∧
      ((∀ ω, ¬ InRealizationSpace p.Lam ω → ∀ ν, run.subResid n ω ν =ᵐ[volume] 0) →
        IsCovariantEvents (stageTest p kit run n)) ∧
      ∀ z : Fin d → ℤ, P {ω | ¬ stageTest p kit run n z (X ω)} ≤
        ENNReal.ofReal (Real.exp (-(p.S.r n ^ (1.8 * p.K.delta1 p.α))))) :
    ∃ K : DimensionalConstants d,
    ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    ∃ η₀ c C₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < c ∧
    ∃ C : ℝ → ℝ → ℝ,
    ∀ lam Lam η : ℝ, 0 < lam → lam ≤ Lam → 0 < η → η ≤ η₀ → Lam ≤ (1 + η) * lam →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (b : Ω → PDE.Vec d → PDE.Vec d),
      IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P lam Lam a →
      ScaleDecomposition P lam η α a bs → SignedPermutationSymmetry P a bs →
      IsDriftLimit P bs b →
    ∃ ahom : ℝ, lam / 4 ≤ ahom ∧ ahom ≤ 4 * Lam ∧
    ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧ (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
      (∀ R : ℝ, 1 ≤ R →
        P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
      ∀ g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p),
        (∀ f : PDE.Vec d → ℝ,
          holderSeminorm (closure (triadicCube d m)) s f < ⊤ →
          UniquelySolvable (fun u => HasBoundaryValues u g ∧
            IsWeakSolution (triadicCube d m) (a ω) (b ω) f u) ∧
          UniquelySolvable (fun u => HasBoundaryValues u g ∧
            IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f u) ∧
          ∀ u uhom : PDE.H1Function (triadicCube d m),
            HasBoundaryValues u g → IsWeakSolution (triadicCube d m) (a ω) (b ω) f u →
            HasBoundaryValues uhom g →
            IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f uhom →
            (Xbd ω ≤ 3 ^ m → (∀ x ∈ closure (triadicCube d m), f x = 0) →
              ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                  avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
                ENNReal.ofReal (C p 1 * (3 : ℝ) ^
                    (-(min (K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) * m))) *
                  avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                    (fun x => PDE.vecEuclideanNorm (g.grad x))) ∧
            (X ω ≤ 3 ^ m →
              ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                  avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
                ENNReal.ofReal (C p s * (3 : ℝ) ^
                    (-(min (s * K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) * m))) *
                  (avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                      (fun x => PDE.vecEuclideanNorm (g.grad x)) +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ ((1 + s) * m)) *
                      holderSeminorm (triadicCube d m) s f))) ∧
        ∀ f : PDE.H1Function (triadicCube d m),
          UniquelySolvable (fun u => HasBoundaryValues u g ∧
            IsWeakSolution (triadicCube d m) (a ω) (b ω) f.toFun u) ∧
          UniquelySolvable (fun u => HasBoundaryValues u g ∧
            IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f.toFun u) ∧
          ∀ u uhom : PDE.H1Function (triadicCube d m),
            HasBoundaryValues u g → IsWeakSolution (triadicCube d m) (a ω) (b ω) f.toFun u →
            HasBoundaryValues uhom g →
            IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f.toFun uhom →
            X ω ≤ 3 ^ m →
              ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                  avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
                ENNReal.ofReal (C p 1 * (3 : ℝ) ^
                    (-(min (K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) * m))) *
                  (avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                      (fun x => PDE.vecEuclideanNorm (g.grad x)) +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f.toFun +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ (2 * m)) *
                      avgLpNorm 2 (triadicCube d m)
                        (fun x => PDE.vecEuclideanNorm (f.grad x))) :=
  IsotropicDrift.SealMain.thmAexplicit_of_internal.{u} d hd
    (homogenization_internal_of_update_acd.{u} d hd h_update_a h_update_c h_update_d)

end IsotropicDrift.ClosingFinal

end
