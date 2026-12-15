/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Proofs.Density.DensityScales
import IsotropicDrift.Proofs.Density.CellMoments
import IsotropicDrift.Proofs.Density.Increment
import IsotropicDrift.Proofs.Density.SeqLimit

/-!
# The mean density and the scalar limits

Given the one-step estimate and the contraction of the reference scalar, the means
`ρ̄_n` and the scalars `σ_n` converge, with the bounds of Section 15.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : Ω → Realization d} {p : ConstructionParams d} {kit : Kit d} {run : Run d}

/-- The mean density sequence and the reference scalars converge (Section 15). -/
theorem mean_density_core [IsProbabilityMeasure P] (hrun : IsRun p kit P X run)
    (hI : ∀ n, InductionHypothesis p kit P X run n) (hsc : DensityScales p)
    (hmeas : ∀ n, AEMeasurable
      (fun ω => ∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x) P)
    (hstep : ∀ k, |meanDensity P X run (k + 1) - meanDensity P X run k| ≤
      p.S.r k ^ (p.K.delta1 p.α - p.K.tau p.α))
    (hσ : ∀ n, |Real.log (run.sigma (n + 1) / run.sigma n)| ≤ 4 * p.S.eps n) :
    (∀ n, Integrable (fun ω => ∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x) P ∧
      1 / 2 ≤ meanDensity P X run n ∧ meanDensity P X run n ≤ 2) ∧
    ∃ ρbar σbar : ℝ, Tendsto (meanDensity P X run) atTop (𝓝 ρbar) ∧
      Tendsto run.sigma atTop (𝓝 σbar) ∧
      1 / 4 ≤ σbar / ρbar ∧ σbar / ρbar ≤ 4 ∧
      ∀ n, |meanDensity P X run n - ρbar| ≤
            2 * p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α) ∧
        |Real.log (run.sigma n / σbar)| ≤ 8 * p.S.eps n := by
  obtain ⟨-, hU2, -, hhalf, hc0, heps, -⟩ := hsc
  let c : ℕ → ℝ := fun n => p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α)
  have hcpos : ∀ n, 0 ≤ c n := fun n =>
    Real.rpow_nonneg (by unfold ScaleParameters.r; positivity) _
  -- the means
  have hmean0 : meanDensity P X run 0 = 1 := by
    have h1 : ∀ ω, ∫ x in triadicCube d 0, (run.state 0 (X ω)).fields.rho x = 1 := by
      intro ω
      rw [hrun.state_zero]
      change ∫ x in triadicCube d 0, (1 : ℝ) = 1
      simp only [setIntegral_const, measureReal_def, volume_triadicCube_zero, ENNReal.toReal_one,
        smul_eq_mul, mul_one]
    unfold meanDensity
    simp only [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]
  obtain ⟨ρbar, hρ, hρb⟩ := exists_limit_of_halving_steps (m := meanDensity P X run) (c := c)
    hcpos hhalf hstep
  have hmono : ∀ n, c n ≤ c 0 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (hhalf n).trans (by linarith only [ih, hcpos n])
  have hmn : ∀ n, |meanDensity P X run n - 1| ≤ 1 / 2 := by
    intro n
    have h1 := hρb n
    have h2 := hρb 0
    rw [hmean0] at h2
    have h3 : |meanDensity P X run n - 1| ≤ |meanDensity P X run n - ρbar| + |ρbar - 1| := by
      calc
        _ = |(meanDensity P X run n - ρbar) + (ρbar - 1)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_sub_comm ρbar 1] at h3
    have := hmono n
    linarith only [h1, h2, h3, this, hc0, (show c 0 = p.S.r 0 ^ (p.K.delta1 p.α - p.K.tau p.α) from rfl)]
  have hρbar : |ρbar - 1| ≤ 1 / 2 := by
    have h2 := hρb 0
    rw [hmean0, abs_sub_comm] at h2
    linarith only [h2, hc0, (show c 0 = p.S.r 0 ^ (p.K.delta1 p.α - p.K.tau p.α) from rfl)]
  -- the scalars
  have hsig : ∀ n, 7 / 8 ≤ run.sigma n ∧ run.sigma n ≤ 9 / 8 := by
    intro n
    have h := (hI n).h3_sigma
    have hc := p.K.cEff_le
    rw [abs_le] at h
    constructor <;> linarith only [h.1, h.2, hc]
  have hpos : ∀ n, 0 < run.sigma n := fun n => by linarith only [(hsig n).1]
  let ℓ : ℕ → ℝ := fun n => Real.log (run.sigma n)
  have hℓstep : ∀ n, |ℓ (n + 1) - ℓ n| ≤ 4 * p.S.eps n := by
    intro n
    have := hσ n
    rwa [Real.log_div (hpos _).ne' (hpos _).ne'] at this
  have heps0 : ∀ n, 0 ≤ p.S.eps n := fun n => by
    unfold ScaleParameters.eps
    exact div_nonneg (Real.rpow_nonneg (by unfold ScaleParameters.r; positivity) _) (by norm_num)
  obtain ⟨L, hL, hLb⟩ := exists_limit_of_halving_steps (m := ℓ) (c := fun n => 4 * p.S.eps n)
    (fun n => by have := heps0 n; positivity) (fun n => by have := heps n; linarith only [this]) hℓstep
  have hσlim : Tendsto run.sigma atTop (𝓝 (Real.exp L)) := by
    have := (Real.continuous_exp.tendsto L).comp hL
    refine this.congr fun n => ?_
    simp only [Function.comp, ℓ, Real.exp_log (hpos n)]
  have hσbar : 7 / 8 ≤ Real.exp L ∧ Real.exp L ≤ 9 / 8 :=
    ⟨ge_of_tendsto' hσlim fun n => (hsig n).1, le_of_tendsto' hσlim fun n => (hsig n).2⟩
  have hρ12 : 1 / 2 ≤ ρbar ∧ ρbar ≤ 2 := by
    rw [abs_le] at hρbar
    constructor <;> linarith only [hρbar.1, hρbar.2]
  refine ⟨fun n => ⟨((cell_density_sq_le hrun hI hU2 hmeas n).1).integrable one_le_two, ?_, ?_⟩,
    ρbar, Real.exp L, hρ, hσlim, ?_, ?_, fun n => ⟨?_, ?_⟩⟩
  · have := (abs_le.mp (hmn n)).1
    linarith only [this]
  · have := (abs_le.mp (hmn n)).2
    linarith only [this]
  · rw [le_div_iff₀ (by linarith only [hρ12.1])]
    nlinarith only [hσbar.1, hρ12.2]
  · rw [div_le_iff₀ (by linarith only [hρ12.1])]
    nlinarith only [hσbar.2, hρ12.1]
  · exact hρb n
  · have hE : 0 < Real.exp L := Real.exp_pos L
    rw [Real.log_div (hpos n).ne' hE.ne', Real.log_exp]
    exact (hLb n).trans (by linarith only)

end IsotropicDrift.Construction

end
