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
import IsotropicDrift.Construction.NonVacuity
import IsotropicDrift.Foundations.MainDeduction.EnvironmentScale
import IsotropicDrift.Foundations.MainDeduction.EquationScale
import IsotropicDrift.Foundations.MainDeduction.Restoration
import IsotropicDrift.Foundations.MainDeduction.Main
import IsotropicDrift.Proofs.SealMain.Compare
import IsotropicDrift.Proofs.SealMain.Eventual

/-!
# Theorem A from the internal Theorem A (`t.main`, Section 1)

The theorem `quantitative_dirichlet_homogenization` for general `λ` follows from the statement
`homogenization_internal` (the case `λ = 1`, taken as the hypothesis `hHom`, written out verbatim)
by dividing the environment, the source and the homogenized scalar by `λ`
(Section 5): `(A1)`-`(A5)` transfer (`environment_normalized`), both Dirichlet
problems and their unique solvability transfer (`dirichlet_normalized`), the source norms are
multiplied by `λ⁻¹` (`source_norms_normalized`), and `λ/4 ≤ λ ā ≤ 4Λ`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.SealMain

open IsotropicDrift.Construction PDE

/-- Theorem A (`t.main`) from the internal Theorem A. -/
theorem thmA_of_internal (d : ℕ) (hd : 3 ≤ d) (α : ℝ) (hα : 1 < α)
    (hαd : α ≤ d / 2)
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
    ∃ η₀ c C₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < c ∧
    ∃ γ C : ℝ → ℝ → ℝ,
      (∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 → 0 < γ p s) ∧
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
      ∀ (g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p)) (f : PDE.Vec d → ℝ),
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
              ENNReal.ofReal (C p s * (3 : ℝ) ^ (-(γ p s * m))) *
                avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                  (fun x => PDE.vecEuclideanNorm (g.grad x))) ∧
          (X ω ≤ 3 ^ m →
            ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
              ENNReal.ofReal (C p s * (3 : ℝ) ^ (-(γ p s * m))) *
                (avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                    (fun x => PDE.vecEuclideanNorm (g.grad x)) +
                  ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f +
                  ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ ((1 + s) * m)) *
                    holderSeminorm (triadicCube d m) s f))

  := by
  obtain ⟨K, E, hK⟩ := EventuallyDim.exists hHom
  obtain ⟨m₀, hm₀, hm₁⟩ := ((hK α hα hαd).and (eventually_ge_atTop 1)).exists
  let S : ScaleParameters K α := ⟨hα, m₀, hm₁⟩
  obtain ⟨c, C₀, hc, C, hη⟩ := hm₀ S rfl
  obtain ⟨η₀, hη₀, hη₀1, hη₀'⟩ := sealMain_exists_threshold hη one_pos
  refine ⟨η₀, c, C₀, hη₀, hη₀1, hc, fun p s => mainRate d (K.tau α) p s,
    fun p s => max (max (C p s) (C p 1)) 0, ?_, ?_⟩
  · intro p s hp hs _
    exact MainDeduction.mainRate_pos hd hα hp hs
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
  filter_upwards [hRest p s hp hs hs₁] with ω hω
  intro m hm g f hf
  have h := hω m hm g
  dsimp only at h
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
  have hcmp := sealMain_rate_compare (C₁ := C p 1) (Cs := C p s)
    (C' := max (max (C p s) (C p 1)) 0) (MainDeduction.mainRate_le_at_one d (K.tau α) p s hs₁)
    ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _))
    (le_max_right _ _) m
  refine ⟨fun hsc hzero => ?_, fun hsc => ?_⟩
  · exact (hbd hsc (fun x hx => by simp only [f', hzero x hx, mul_zero])).trans
      (mul_le_mul_left hcmp.1 _)
  · have he := hsrc hsc
    simp only [f', hn, hsemin, hcombine] at he
    exact he.trans (mul_le_mul_left hcmp.2 _)

end IsotropicDrift.SealMain

end
