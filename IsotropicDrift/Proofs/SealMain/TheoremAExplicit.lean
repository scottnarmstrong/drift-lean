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
import IsotropicDrift.Construction.NonVacuity
import IsotropicDrift.Foundations.MainDeduction.EnvironmentScale
import IsotropicDrift.Foundations.MainDeduction.EquationScale
import IsotropicDrift.Foundations.MainDeduction.Restoration
import IsotropicDrift.Foundations.MainDeduction.Main
import IsotropicDrift.Foundations.MainDeduction.Realization
import IsotropicDrift.Proofs.SealMain.Solvable
import IsotropicDrift.Proofs.SealMain.Eventual

/-!
# The explicit Theorem A from the internal Theorem A (`e.main.rate`, Section 1)

The theorem `quantitative_dirichlet_homogenization_explicit` follows from the statement
`homogenization_internal` (taken as the hypothesis `hHom`, written out verbatim) by dividing by `λ`
as for Theorem A (Section 5).  The statement states the `H¹` clause under `X ω ≤ 3^m`
including the solvability; the `Frozen` clause asserts solvability for every `m`, which holds almost
surely for the realization of the environment (Section 6, Lemma `l.rough`(i);
`sealMain_h1_solvable`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.SealMain

open IsotropicDrift.Construction PDE

/-- The explicit Theorem A (`e.main.rate`) from the internal Theorem A. -/
theorem thmAexplicit_of_internal (d : ℕ) (hd : 3 ≤ d)
    (hHom :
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
                  avgLpNorm 2 U (fun x => PDE.vecEuclideanNorm (f.grad x)))) :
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
                        (fun x => PDE.vecEuclideanNorm (f.grad x)))

  := by
  obtain ⟨K, E, hK⟩ := EventuallyDim.exists hHom
  refine ⟨K, fun α hα hαd => ?_⟩
  obtain ⟨m₀, hm₀, hm₁⟩ := ((hK α hα hαd).and (eventually_ge_atTop 1)).exists
  let S : ScaleParameters K α := ⟨hα, m₀, hm₁⟩
  obtain ⟨c, C₀, hc, C, hη⟩ := hm₀ S rfl
  obtain ⟨η₀, hη₀, hη₀1, hη₀'⟩ := sealMain_exists_threshold hη one_pos
  refine ⟨η₀, c, C₀, hη₀, hη₀1, hc, C, ?_⟩
  intro lam Lam η hlam hlamLam hη hηle hLam Ω _ P _ a bs b hEnv hStat hEll hScale hSymm hLim
  have hL : 1 ≤ Lam / lam := (le_div_iff₀ hlam).mpr (by rwa [one_mul])
  have hL' : Lam / lam ≤ 1 + η := (div_le_iff₀ hlam).mpr hLam
  obtain ⟨hEnv', hStat', hEll', hScale', hSymm', hLim'⟩ :=
    MainDeduction.environment_normalized hlam hlamLam hEnv hStat hEll hScale hSymm hLim
  obtain ⟨ā, ha₁, ha₂, Xbd, X, hmb, hmX, hord, htail, hRest⟩ :=
    hη₀' η hη hηle (Lam / lam) hL hL' Ω P _ _ _ hEnv' hStat' hEll' hScale' hSymm' hLim'
  have ha₁' : lam / 4 ≤ lam * ā := by
    simpa only [mul_one_div, mul_one] using mul_le_mul_of_nonneg_left ha₁ hlam.le
  have ha₂' : lam * ā ≤ 4 * Lam :=
    (mul_le_mul_of_nonneg_left ha₂ hlam.le).trans (by
      rw [mul_comm lam 4]
      exact mul_le_mul_of_nonneg_left hlamLam (by norm_num))
  refine ⟨lam * ā, ha₁', ha₂', Xbd, X, hmb, hmX, hord, htail, ?_⟩
  intro p s hp hs hs₁
  filter_upwards [hRest p s hp hs hs₁,
    MainDeduction.ae_limiting_realization hd hα hη hEnv' hEll' hScale' hLim'] with ω hω hReal
  intro m hm g
  have h := hω m hm g
  dsimp only at h
  have hp₂ : 2 ≤ ENNReal.ofReal p := by
    have hdd : (3 : ℝ) ≤ d := by exact_mod_cast hd
    exact_mod_cast ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ p by linarith only [hdd, hp])
  have hfac : 0 ≤ lam⁻¹ := (inv_pos.mpr hlam).le
  have hn (V : Set (Vec d)) (f : Vec d → ℝ) :
      avgLpNorm 2 V (fun x => lam⁻¹ * f x) = ENNReal.ofReal lam⁻¹ * avgLpNorm 2 V f := by
    rw [MainDeduction.avgLpNorm_const_mul, abs_of_nonneg hfac]
  have hsemin (V : Set (Vec d)) (f : Vec d → ℝ) :
      holderSeminorm V s (fun x => lam⁻¹ * f x) =
        ENNReal.ofReal lam⁻¹ * holderSeminorm V s f := by
    rw [MainDeduction.holderSeminorm_const_mul, abs_of_nonneg hfac]
  have hcombine (v : ℝ) (F : ℝ≥0∞) :
      ENNReal.ofReal v * (ENNReal.ofReal lam⁻¹ * F) = ENNReal.ofReal (lam⁻¹ * v) * F := by
    rw [← mul_assoc, mul_comm (ENNReal.ofReal v), ← ENNReal.ofReal_mul hfac]
  have hr1 : mainRate d (K.tau α) p 1 =
      min (K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) := by
    simp only [mainRate, one_mul]
  have hpow (m : ℕ) : (3 : ℝ) ^ (2 * (m : ℝ)) = (3 : ℝ) ^ (2 * m) := by
    rw [show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · intro f hf
    let f' := fun x => lam⁻¹ * f x
    have hf' : holderSeminorm (closure (triadicCube d m)) s f' < ⊤ := by
      change holderSeminorm (closure (triadicCube d m)) s (fun x => lam⁻¹ * f x) < ⊤
      rw [hsemin]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
    obtain ⟨_, _, eA, eH, esA, esH⟩ :=
      MainDeduction.dirichlet_normalized hlam hlamLam ha₁ ha₂ (a ω) (b ω) g f
    obtain ⟨hsA, hsH, hEst⟩ := h.1 f' hf'
    refine ⟨esA.mpr hsA, esH.mpr hsH, fun u v hu₁ hu₂ hv₁ hv₂ => ?_⟩
    obtain ⟨hbd, hsrc⟩ := hEst u v ((eA u).mp ⟨hu₁, hu₂⟩) ((eH v).mp ⟨hv₁, hv₂⟩)
    refine ⟨fun hsc hzero => ?_, fun hsc => ?_⟩
    · have := hbd hsc (fun x hx => by simp only [f', hzero x hx, mul_zero])
      rwa [hr1] at this
    · have he := hsrc hsc
      simp only [f', hn, hsemin, hcombine] at he
      exact he
  · intro f
    let F : H1Function (triadicCube d m) := lam⁻¹ • f
    obtain ⟨hsA, hsH⟩ := sealMain_h1_solvable hd m hlam hlamLam hL ha₁ ha₂ hReal hp₂ g f
    refine ⟨hsA, hsH, fun u v hu₁ hu₂ hv₁ hv₂ hsc => ?_⟩
    obtain ⟨-, -, eA, eH, -, -⟩ :=
      MainDeduction.dirichlet_normalized hlam hlamLam ha₁ ha₂ (a ω) (b ω) g f.toFun
    have he := (h.2 F hsc).2.2 u v ((eA u).mp ⟨hu₁, hu₂⟩) ((eH v).mp ⟨hv₁, hv₂⟩)
    obtain ⟨-, -, hF, hgrad⟩ := MainDeduction.source_norms_normalized hlam (triadicCube d m) 1
      f.toFun f
    change F.toFun = _ at hF
    change avgLpNorm 2 (triadicCube d m) (fun x => vecEuclideanNorm (F.grad x)) = _ at hgrad
    rw [hr1, hpow] at he
    simp only [hF, hgrad, hn, hcombine] at he
    exact he

end IsotropicDrift.SealMain

end
