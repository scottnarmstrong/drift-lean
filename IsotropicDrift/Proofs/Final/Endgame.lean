/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.StructureBounds
public import IsotropicDrift.Frozen.Defs.IsBigOGammaOne
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
public import IsotropicDrift.Construction.StageBounds
import IsotropicDrift.Proofs.Final.Update
import IsotropicDrift.Proofs.Final.Records
import IsotropicDrift.Proofs.Final.Install
import IsotropicDrift.Proofs.Final.Probability
import IsotropicDrift.Proofs.Closing2.MeanDensity
import IsotropicDrift.Proofs.Closing2.MinimalScales
import IsotropicDrift.Proofs.Closing2.LocalFactor
import IsotropicDrift.Proofs.UpdateAMeas.Main

/-!
# The statements `mean_density`, `minimal_scales`, `local_factor` (Section 15)

The statements on this part of the construction, from `update_a`, `update_d` and the library statements.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Proposition `p.density` (Section 15). -/
theorem mean_density (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      IsRun p kit P X run →
      (∀ n, Integrable (fun ω => ∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x) P ∧
        1 / 2 ≤ meanDensity P X run n ∧ meanDensity P X run n ≤ 2) ∧
      ∃ ρbar σbar : ℝ, Tendsto (meanDensity P X run) atTop (𝓝 ρbar) ∧
        Tendsto run.sigma atTop (𝓝 σbar) ∧
        1 / 4 ≤ σbar / ρbar ∧ σbar / ρbar ≤ 4 ∧
        ∀ n, |meanDensity P X run n - ρbar| ≤
              2 * p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α) ∧
          |Real.log (run.sigma n / σbar)| ≤ 8 * p.S.eps n :=
  mean_density_of_core hd
    (h_update_a := update_a hd)
    (h_update_d := update_d hd)
    (h_records_and_sealing := records_and_sealing hd)
    (h_records_measurable := records_measurable hd)
    (h_installed_fields := installed_fields hd)
    (h_moments := moments hd)

/-- Proposition `p.cover` (Section 15). The constant `C_B` of the bounds of (ii) is
chosen first; then, for every threshold `R_D` (that of `t.dirichlet`, which depends on `C_B`),
there are constants `(R₀, c, C) = k R_D` of the scales and tails with `R₀ ≥ R_D`. All depend only
on `d`, `α` and the scales. The random scales take values in `[R₀, ∞]`. "Bounds on measurable
fields hold a.e." (Section 15), and the realizations are quantified almost surely, as in
Theorem B. -/
-- NOTE: the paper writes one `C(d,α)`; `C_B` must not depend on `R_D` (Section 15).
theorem minimal_scales (hd : 3 ≤ d) :
    ForConstructionsScaleConstK (ℝ × (ℝ → ℝ × ℝ × ℝ))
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
                  (⨍ x in Q, st.fields.rho x ^ 2) ≤ 9) :=
  minimal_scales_of_core hd
    (h_update_a := update_a hd)
    (h_update_d := update_d hd)
    (h_records_and_sealing := records_and_sealing hd)
    (h_records_measurable := records_measurable hd)
    (h_installed_fields := installed_fields hd)
    (h_moments := moments hd)

/-- Proposition `p.factor` (Section 15), with `B_z = B_{√d}(z)`. The invariant
density `ρ` is any continuous positive field with `ρ_n → ρ̄ ρ` locally uniformly, `ρ̄ = lim ρ̄_n`
(Section 15). `H z ω` is the continuous representative of `h_z`. The two boundary
bounds are stated by points of `∂B_z`. The constant precedes the dimensional parameters
(Section 15). -/
theorem local_factor (hd : 3 ≤ d) :
    ForConstructionsKC fun C p kit _ _ P X =>
      ∀ b, IsDriftLimit P (fun m ω => (X ω).b m) b →
      ∀ run : Run d, IsRun p kit P X run →
      ∀ ρbar : ℝ, Tendsto (meanDensity P X run) atTop (𝓝 ρbar) →
      ∀ ρ : _ → PDE.Vec d → ℝ,
        (∀ᵐ ω ∂P, Continuous (ρ ω) ∧ (∀ x, 0 < ρ ω x) ∧
          TendstoLocallyUniformly (fun n => (run.state n (X ω)).fields.rho)
            (fun x => ρbar * ρ ω x) atTop) →
      ∀ z : Fin d → ℤ,
        let B := eBall (latticePoint z) (Real.sqrt d)
        (∀ᵐ ω ∂P, UniquelySolvable (IsUnitAdjointSolution B (X ω).a (b ω))) ∧
        ∃ Hz : _ → PDE.Vec d → ℝ, (∀ x, Measurable fun ω => Hz ω x) ∧
          (∀ᵐ ω ∂P, ContinuousOn (Hz ω) B ∧ (∀ x ∈ B, 0 < Hz ω x) ∧
            ∀ u, IsUnitAdjointSolution B (X ω).a (b ω) u →
              u.toFun =ᵐ[volume.restrict B] Hz ω) ∧
          IsBigOGammaOne P (fun ω => ⨆ x ∈ B, ENNReal.ofReal |Real.log (Hz ω x)|)
            (C * p.η) ∧
          ∀ᵐ ω ∂P, ∀ x ∈ B,
            (∃ y, PDE.vecEuclideanNorm (y - latticePoint z) = Real.sqrt d ∧
                ρ ω y ≤ ρ ω x / Hz ω x) ∧
              ∃ y, PDE.vecEuclideanNorm (y - latticePoint z) = Real.sqrt d ∧
                ρ ω x / Hz ω x ≤ ρ ω y :=
  local_factor_of_core hd
    (h_update_a := update_a hd)
    (h_update_d := update_d hd)
    (h_records_and_sealing := records_and_sealing hd)
    (h_records_measurable := records_measurable hd)
    (h_installed_fields := installed_fields hd)
    (h_moments := moments hd)

end IsotropicDrift.Construction
