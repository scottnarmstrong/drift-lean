/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.IsCovariantField
public import IsotropicDrift.Frozen.Defs.IsCovariantHierarchy
public import IsotropicDrift.Frozen.Defs.DensityMoment
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Density.DensityScales
import IsotropicDrift.Proofs.Structure.Core
import IsotropicDrift.Proofs.Structure.ClauseIII
import IsotropicDrift.Proofs.Structure.StateFacts
import IsotropicDrift.Proofs.Cover.ScaleFacts

/-!
# `t.structure` without (iv), from the inputs of Section 15, with the choice of constants

The statement of `structure_internal` up to clause (iii) (the stage
data, (i), (ii), (iii)), under the hypotheses `exists_run`, `induction`, `mean_density`,
`minimal_scales` and `kit_exists`, each stated as in its statement. The universe is `0`, because the
prefixes `ForConstructionsK` quantify over `Ω : Type`. `local_factor` is not used: `p.factor`
follows `t.structure`(iv) in the paper. Clause (iv) is not derived: it needs the convergence of
`ρ_n`, which is not a consequence of the five statements.

The constants are `C = max (C_B, C_d)`, `c` and `C₀` of `p.cover` at `R_D = 27`, chosen after the
scales and before `η` (the order of `ForConstructionsScaleConstK`). The constant `C_d` of (iii)
depends on `d` only.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.StructureInternal

variable {d : ℕ}

/-- `t.structure`, the stage data and clauses (i), (ii), (iii), from the inputs of Section 15;
clause (iv) is not included. -/
theorem structure_internal_without_iv_of_inputs (d : ℕ) (hd : 3 ≤ d)
    (hrunE : ForConstructionsK fun p kit _ _ P X =>
      ∃ run : Run d, IsRun p kit P X run)
    (hindE : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      IsRun p kit P X run →
      ∀ n, InductionHypothesis p kit P X run n)
    (hdensE : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      IsRun p kit P X run →
      (∀ n, Integrable (fun ω => ∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x) P ∧
        1 / 2 ≤ meanDensity P X run n ∧ meanDensity P X run n ≤ 2) ∧
      ∃ ρbar σbar : ℝ, Tendsto (meanDensity P X run) atTop (𝓝 ρbar) ∧
        Tendsto run.sigma atTop (𝓝 σbar) ∧
        1 / 4 ≤ σbar / ρbar ∧ σbar / ρbar ≤ 4 ∧
        ∀ n, |meanDensity P X run n - ρbar| ≤
              2 * p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α) ∧
          |Real.log (run.sigma n / σbar)| ≤ 8 * p.S.eps n)
    (hscaleE : ForConstructionsScaleConstK (ℝ × (ℝ → ℝ × ℝ × ℝ))
      fun cst p kit _ _ P X =>
      ∀ b, IsDriftLimit P (fun m ω => (X ω).b m) b →
      ∀ run : Run d, IsRun p kit P X run →
      ∀ RD R₀ c C : ℝ, cst.2 RD = (R₀, c, C) →
      RD ≤ R₀ ∧ 1 ≤ R₀ ∧ 0 < c ∧
      ∃ Xbd Xs : _ → ℝ≥0∞, Measurable Xbd ∧ Measurable Xs ∧
        (∀ ω, ENNReal.ofReal R₀ ≤ Xbd ω ∧ Xbd ω ≤ Xs ω) ∧
        -- (i)
        (∀ R : ℝ, 1 ≤ R →
          P {ω | ENNReal.ofReal R < Xbd ω} ≤
              ENNReal.ofReal (C * Real.exp (-c * Real.log R ^ 2)) ∧
            P {ω | ENNReal.ofReal R < Xs ω} ≤
              ENNReal.ofReal (C * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
        -- (ii)
        ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
          let st := run.state (p.S.stage m) (X ω)
          (Xbd ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) →
            StructureBoundsAt p.S cst.1 (X ω).a (b ω) (run.sigma (p.S.stage m)) st.fields.rho
              st.fields.drho st.fields.h st.fields.dh st.labels m) ∧
          (Xs ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) →
            StructureBounds p.S cst.1 (X ω).a (b ω) (p.S.stage m) (run.sigma (p.S.stage m))
              st.fields.rho st.fields.drho st.fields.h st.fields.dh st.labels m ∅ ∧
            ∃ l : ℕ, (3 : ℝ) ^ l ≤ 2 * (3 : ℝ) ^ (p.K.tau p.α * m / 2) ∧ l ≤ m ∧
              ∀ z : Fin d → ℤ,
                let Q := cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l)
                Q ⊆ triadicCube d m →
                |(⨍ x in Q, st.fields.rho x) - meanDensity P X run (p.S.stage m)| ≤
                    (3 : ℝ) ^ (-(p.K.tau p.α ^ 2 * m / 4)) ∧
                  (⨍ x in Q, st.fields.rho x ^ 2) ≤ 9))
    (hkitE : ∃ κ : KitConstants d, ∃ kit : Kit d, ∀ p, KitSpec κ p kit) :
    EventuallyDim d fun K _ => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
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
          (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) ρbar m) := by
  obtain ⟨Cn, hCn, hsrc⟩ := exists_source_const hd
  obtain ⟨κ, kit, hkit⟩ := hkitE
  have h := (((EventuallyDim.and (hrunE κ) (hindE κ)).and (hdensE κ)).and (hscaleE κ))
  unfold EventuallyDim at h ⊢
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ := h K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃
  have hA' := hA α hα hαd
  have hB' := hB α hα hαd
  have hC' := hC α hα hαd
  have hD' := hD α hα hαd
  unfold EventuallyScales at hA' hB' hC'
  unfold EventuallyScalesConst at hD'
  obtain ⟨M, hM⟩ := Cover.exists_largeBase hd K E α hα
  filter_upwards [hA', hB', hC', hD', eventually_densityScales K E hd hα,
    eventually_ge_atTop M] with m hAm hBm hCm hDm hDS hMm
  intro S hS
  have hMS : M ≤ S.mBase := by rw [hS]; exact hMm
  obtain ⟨cst, hcst⟩ := hDm S hS
  rcases hRD : cst.2 27 with ⟨R₀, c, C⟩
  refine ⟨max cst.1 Cn, if 0 < c then c else 1, C, by split_ifs with hc <;> first | exact hc | exact one_pos, ?_⟩
  filter_upwards [hAm, hBm, hCm, hcst] with η hAη hBη hCη hDη
  intro Lam hL1 hL2 Ω _ P _ a bs b henv hst hell hsd hsym hdl
  obtain ⟨run, hrun⟩ := hAη S hS Lam hL1 hL2 Ω P a bs henv hst hell hsd hsym kit (hkit _)
  have hI := hBη S hS Lam hL1 hL2 Ω P a bs henv hst hell hsd hsym kit (hkit _) run hrun
  have hdens := hCη S hS Lam hL1 hL2 Ω P a bs henv hst hell hsd hsym kit (hkit _) run hrun
  obtain ⟨h27, hR₀, hcpos, hexists⟩ :=
    hDη Lam hL1 hL2 Ω P a bs henv hst hell hsd hsym kit (hkit _) b hdl run hrun 27 R₀ c C hRD
  have hc' : (if 0 < c then c else 1) = c := by simp only [hcpos, ite_true]
  rw [hc']
  obtain ⟨ρbar, ahom, h1, h2, h3, h4, _, hmean, Xbd, X, hmb, hmx, hbx, htl, hstage, hi, hii, hiii⟩ :=
    structure_core (p := ⟨K, E, α, S, η, Lam⟩) hd (hDS S hS η Lam) henv hrun hI hdens hR₀ h27
      hexists
  refine ⟨ρbar, ahom, h1, h2, h3, h4, Xbd, X, hmb, hmx, hbx, htl, run.sigma,
    fun n ω => (run.state n (realize a bs ω)).fields.rho,
    fun n ω => (run.state n (realize a bs ω)).fields.drho,
    fun n ω => (run.state n (realize a bs ω)).fields.h,
    fun n ω => (run.state n (realize a bs ω)).fields.dh,
    fun n ω => (run.state n (realize a bs ω)).labels, hstage, hi, ?_, ?_⟩
  · filter_upwards [hii] with ω hω m hm hX
    exact structureBoundsAt_mono_C (le_max_left _ _) (hω m hm hX)
  · filter_upwards [hiii] with ω hω m hm hX
    obtain ⟨hm3, hSB, l, hl3, hlm, htile⟩ := hω m hm hX
    exact hsrc (le_max_left _ _) (le_max_right _ _) S (hM S hMS).growth_upper m hm3 (a ω) (b ω)
      (run.sigma (S.stage m)) _ _ _ _ _ (meanDensity P (realize a bs) run (S.stage m)) ρbar l
      (hrun.representative _ _).1.1 (rho_pos hrun (hI _) _) hSB
      ((hdens.1 _).2.1) ((hdens.1 _).2.2) (hmean _) hl3 hlm htile

end IsotropicDrift.Construction.StructureInternal

end
