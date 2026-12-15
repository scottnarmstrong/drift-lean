/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Frozen.Defs.StructureBounds
public import IsotropicDrift.Frozen.Defs.DensityMoment
public import IsotropicDrift.Proofs.Density.DensityScales
public import IsotropicDrift.Frozen.Defs.IsCovariantField
public import IsotropicDrift.Frozen.Defs.IsCovariantHierarchy
import IsotropicDrift.Proofs.Structure.StateFacts
import IsotropicDrift.Proofs.Structure.Covariance
import IsotropicDrift.Proofs.Structure.LocalMeasurable
import IsotropicDrift.Proofs.Structure.ClauseI
import IsotropicDrift.Proofs.Structure.ClauseII

/-!
# The deterministic core of `t.structure`, clauses (i) and (ii) (Section 15)

For one set of parameters, kit and environment, the run of the construction, `𝒮(n)` for all `n`,
the conclusion of `p.density` and the conclusion of `p.cover` give the stage data, (i), (ii) and the
data of (iii) of `t.structure`, with the stage fields `ρ_n = ` rho of the state of `realize a bs`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.StructureInternal

variable {d : ℕ}

/-- The deterministic core of `t.structure`, clauses (i), (ii) and the stage data, with the data
of (iii). The stage fields are the fields of the state of `realize a bs`; all other objects are
the outputs of `p.density` and `p.cover`. -/
theorem structure_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
    {b : Ω → PDE.Vec d → PDE.Vec d} {p : ConstructionParams d} {kit : Kit d} {run : Run d}
    {Cb R₀ c C : ℝ} (hd : 3 ≤ d) (hsc : DensityScales p) (henv : IsRandomEnvironment a bs)
    (hrun : IsRun p kit P (realize a bs) run)
    (hI : ∀ n, InductionHypothesis p kit P (realize a bs) run n)
    (hdens : (∀ n, Integrable (fun ω => ∫ x in triadicCube d 0,
          (run.state n (realize a bs ω)).fields.rho x) P ∧
        1 / 2 ≤ meanDensity P (realize a bs) run n ∧ meanDensity P (realize a bs) run n ≤ 2) ∧
      ∃ ρbar σbar : ℝ, Tendsto (meanDensity P (realize a bs) run) atTop (𝓝 ρbar) ∧
        Tendsto run.sigma atTop (𝓝 σbar) ∧
        1 / 4 ≤ σbar / ρbar ∧ σbar / ρbar ≤ 4 ∧
        ∀ n, |meanDensity P (realize a bs) run n - ρbar| ≤
              2 * p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α) ∧
          |Real.log (run.sigma n / σbar)| ≤ 8 * p.S.eps n)
    (hR₀ : 1 ≤ R₀) (h27 : 27 ≤ R₀)
    (hscale : ∃ Xbd Xs : Ω → ℝ≥0∞, Measurable Xbd ∧ Measurable Xs ∧
      (∀ ω, ENNReal.ofReal R₀ ≤ Xbd ω ∧ Xbd ω ≤ Xs ω) ∧
      (∀ R : ℝ, 1 ≤ R →
        P {ω | ENNReal.ofReal R < Xbd ω} ≤
            ENNReal.ofReal (C * Real.exp (-c * Real.log R ^ 2)) ∧
          P {ω | ENNReal.ofReal R < Xs ω} ≤
            ENNReal.ofReal (C * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
        let st := run.state (p.S.stage m) (realize a bs ω)
        (Xbd ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) →
          StructureBoundsAt p.S Cb (a ω) (b ω) (run.sigma (p.S.stage m)) st.fields.rho
            st.fields.drho st.fields.h st.fields.dh st.labels m) ∧
        (Xs ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) →
          StructureBounds p.S Cb (a ω) (b ω) (p.S.stage m) (run.sigma (p.S.stage m))
            st.fields.rho st.fields.drho st.fields.h st.fields.dh st.labels m ∅ ∧
          ∃ l : ℕ, (3 : ℝ) ^ l ≤ 2 * (3 : ℝ) ^ (p.K.tau p.α * m / 2) ∧ l ≤ m ∧
            ∀ z : Fin d → ℤ,
              let Q := cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l)
              Q ⊆ triadicCube d m →
              |(⨍ x in Q, st.fields.rho x) - meanDensity P (realize a bs) run (p.S.stage m)| ≤
                  (3 : ℝ) ^ (-(p.K.tau p.α ^ 2 * m / 4)) ∧
                (⨍ x in Q, st.fields.rho x ^ 2) ≤ 9)) :
    ∃ ρbar ahom : ℝ, 1 / 2 ≤ ρbar ∧ ρbar ≤ 2 ∧ 1 / 4 ≤ ahom ∧ ahom ≤ 4 ∧
      Tendsto (meanDensity P (realize a bs) run) atTop (𝓝 ρbar) ∧
      (∀ n, |meanDensity P (realize a bs) run n - ρbar| ≤
        2 * p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α)) ∧
      ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧ (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
        (∀ R : ℝ, 1 ≤ R →
          P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C * Real.exp (-c * Real.log R ^ 2)) ∧
          P {ω | R < X ω} ≤ ENNReal.ofReal (C * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
        (∀ n : ℕ,
          Measurable (Function.uncurry fun ω x => (run.state n (realize a bs ω)).fields.rho x) ∧
          Measurable (Function.uncurry fun ω x => (run.state n (realize a bs ω)).fields.h x) ∧
          IsCovariantField a bs (fun ω => (run.state n (realize a bs ω)).fields.rho) ∧
          IsCovariantField a bs (fun ω => (run.state n (realize a bs ω)).fields.h) ∧
          IsCovariantHierarchy a bs (fun ω => (run.state n (realize a bs ω)).labels) ∧
          ∀ ω, IsStageData p.S n (run.sigma n) (run.state n (realize a bs ω)).fields.rho
            (run.state n (realize a bs ω)).fields.drho (run.state n (realize a bs ω)).fields.h
            (run.state n (realize a bs ω)).fields.dh (run.state n (realize a bs ω)).labels) ∧
        (∀ n : ℕ, densityMoment P (fun ω => (run.state n (realize a bs ω)).fields.rho)
              (p.K.upsilon p.α) ≤ ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α) ∧
          |(∫⁻ ω, (∫⁻ x in triadicCube d 0,
              ENNReal.ofReal ((run.state n (realize a bs ω)).fields.rho x)) ∂P).toReal - ρbar| +
            |run.sigma n / (ρbar * ahom) - 1| ≤ p.S.r n ^ (-(p.K.tau p.α / 2))) ∧
        (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → Xbd ω ≤ (3 : ℝ) ^ m →
          StructureBoundsAt p.S Cb (a ω) (b ω) (run.sigma (p.S.stage m))
            (run.state (p.S.stage m) (realize a bs ω)).fields.rho
            (run.state (p.S.stage m) (realize a bs ω)).fields.drho
            (run.state (p.S.stage m) (realize a bs ω)).fields.h
            (run.state (p.S.stage m) (realize a bs ω)).fields.dh
            (run.state (p.S.stage m) (realize a bs ω)).labels m) ∧
        (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → X ω ≤ (3 : ℝ) ^ m → 3 ≤ m ∧
          let st := run.state (p.S.stage m) (realize a bs ω)
          StructureBounds p.S Cb (a ω) (b ω) (p.S.stage m) (run.sigma (p.S.stage m))
            st.fields.rho st.fields.drho st.fields.h st.fields.dh st.labels m ∅ ∧
          ∃ l : ℕ, (3 : ℝ) ^ l ≤ 2 * (3 : ℝ) ^ (p.K.tau p.α * m / 2) ∧ l ≤ m ∧
            ∀ z : Fin d → ℤ,
              let Q := cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l)
              Q ⊆ triadicCube d m →
              |(⨍ x in Q, st.fields.rho x) - meanDensity P (realize a bs) run (p.S.stage m)| ≤
                  (3 : ℝ) ^ (-(p.K.tau p.α ^ 2 * m / 4)) ∧
                (⨍ x in Q, st.fields.rho x ^ 2) ≤ 9) := by
  obtain ⟨ρbar, ahom, h1, h2, h3, h4, hlim, hmean, hi⟩ := clause_i hd hsc hrun hI hdens
  obtain ⟨Xbd, Xs, hXb, hXs, hle, htail, hP⟩ := hscale
  have hdpos : 0 < d := by omega
  obtain ⟨Xbd', X', hmb, hmx, hbx, htl, hii, hiii⟩ := real_scales
    (e := (10 : ℝ) ^ 4 * d) hR₀ (by positivity) rfl hXb hXs hle htail
    (fun m ω => StructureBoundsAt p.S Cb (a ω) (b ω) (run.sigma (p.S.stage m))
      (run.state (p.S.stage m) (realize a bs ω)).fields.rho
      (run.state (p.S.stage m) (realize a bs ω)).fields.drho
      (run.state (p.S.stage m) (realize a bs ω)).fields.h
      (run.state (p.S.stage m) (realize a bs ω)).fields.dh
      (run.state (p.S.stage m) (realize a bs ω)).labels m)
    (fun m ω => 3 ≤ m ∧ let st := run.state (p.S.stage m) (realize a bs ω)
      StructureBounds p.S Cb (a ω) (b ω) (p.S.stage m) (run.sigma (p.S.stage m))
        st.fields.rho st.fields.drho st.fields.h st.fields.dh st.labels m ∅ ∧
      ∃ l : ℕ, (3 : ℝ) ^ l ≤ 2 * (3 : ℝ) ^ (p.K.tau p.α * m / 2) ∧ l ≤ m ∧
        ∀ z : Fin d → ℤ,
          let Q := cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l)
          Q ⊆ triadicCube d m →
          |(⨍ x in Q, st.fields.rho x) - meanDensity P (realize a bs) run (p.S.stage m)| ≤
              (3 : ℝ) ^ (-(p.K.tau p.α ^ 2 * m / 4)) ∧
            (⨍ x in Q, st.fields.rho x ^ 2) ≤ 9)
    (by
      filter_upwards [hP] with ω hω m hm
      refine ⟨(hω m hm).1, fun hXs => ⟨?_, (hω m hm).2 hXs⟩⟩
      have h1 : ENNReal.ofReal 27 ≤ ENNReal.ofReal ((3 : ℝ) ^ m) :=
        (ENNReal.ofReal_le_ofReal h27).trans ((hle ω).1.trans ((hle ω).2.trans hXs))
      have h2 : (27 : ℝ) ≤ 3 ^ m := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      by_contra hcon
      have : (3 : ℝ) ^ m ≤ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this
      linarith only [h2, this])
  refine ⟨ρbar, ahom, h1, h2, h3, h4, hlim, hmean, Xbd', X', hmb, hmx, hbx, htl,
    fun n => ⟨measurable_uncurry_rho hdpos henv hrun (hI n),
      measurable_uncurry_h hdpos henv hrun (hI n),
      isCovariantField_rho (hI n).h1_state.2.1, isCovariantField_h (hI n).h1_state.2.1,
      isCovariantHierarchy_labels (hI n).h1_state.2.1,
      fun ω => isStageData hrun (hI n) (realize a bs ω)⟩, hi, hii, hiii⟩

end IsotropicDrift.Construction.StructureInternal

end
