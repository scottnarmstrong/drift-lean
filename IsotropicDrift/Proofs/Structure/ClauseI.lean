/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Frozen.Defs.DensityMoment
public import IsotropicDrift.Proofs.Density.DensityScales
import IsotropicDrift.Proofs.Structure.StateFacts
import IsotropicDrift.Proofs.Density.CellMoments
import IsotropicDrift.Foundations.Params.Exponents

/-!
# `t.structure`(i) from the mean density (Section 3, Section 15)

The moment bound is (H6). The ratio estimate follows from `p.density`, `ρ̄ = lim ρ̄_n` and
`ahom = σ̄ / ρ̄`: the sum of the two errors is at most `2 r_n^{δ₁-τ} + 16 ε_n ≤ 3 r_n^{δ₁-τ} ≤
r_n^{-τ/2}`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.StructureInternal

variable {d : ℕ}

/-- The elementary scale estimates `3 r^{δ₁-τ} ≤ r^{-τ/2}`, `16 ε ≤ r^{δ₁-τ}` and `ε ≤ 10⁻⁴`. -/
theorem scale_estimates {p : ConstructionParams d} (hd : 3 ≤ d) (hsc : DensityScales p) (n : ℕ) :
    3 * p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α) ≤ p.S.r n ^ (-(p.K.tau p.α / 2)) ∧
    16 * p.S.eps n ≤ p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α) ∧ p.S.eps n ≤ 1 / 10000 := by
  have hα := p.S.one_lt_alpha
  have ht := p.K.tau_pos hα
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ : p.K.delta1 p.α ≤ p.K.tau p.α / 4 := by
    rw [p.K.delta1_eq]
    exact div_le_div_of_nonneg_left ht.le (by norm_num) (by linarith only [hdr])
  have hr1 : 1 ≤ p.S.r n := one_le_pow₀ (by norm_num)
  have hr0 : 0 < p.S.r n := by linarith only [hr1]
  have h60 := hsc.2.2.1 n
  have hy : (3 : ℝ) ≤ p.S.r n ^ (p.K.tau p.α / 4) := by
    have hsq : p.S.r n ^ (p.K.tau p.α / 4) * p.S.r n ^ (p.K.tau p.α / 4) = p.S.r n ^ (p.K.tau p.α / 2) := by
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    by_contra hcon
    have hy0 : 0 < p.S.r n ^ (p.K.tau p.α / 4) := Real.rpow_pos_of_pos hr0 _
    nlinarith only [hsq, h60, hy0, not_le.mp hcon]
  have hs : p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α) =
      p.S.r n ^ (-(p.K.tau p.α / 2)) * p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α / 2) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  have hle : p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α / 2) ≤ (p.S.r n ^ (p.K.tau p.α / 4))⁻¹ := by
    rw [← Real.rpow_neg hr0.le]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hδ])
  have hinv : (p.S.r n ^ (p.K.tau p.α / 4))⁻¹ ≤ 1 / 3 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hy
  have hpos : 0 < p.S.r n ^ (-(p.K.tau p.α / 2)) := Real.rpow_pos_of_pos hr0 _
  have hτ1 : p.S.r n ^ (-p.K.tau p.α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith only [ht])
  have hτ0 : 0 < p.S.r n ^ (-p.K.tau p.α) := Real.rpow_pos_of_pos hr0 _
  have hδ1 : 1 ≤ p.S.r n ^ p.K.delta1 p.α :=
    Real.one_le_rpow hr1 (by have := delta1_le_half (K := p.K) hd hα; linarith only [this.1])
  have hrs : p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α) =
      p.S.r n ^ p.K.delta1 p.α * p.S.r n ^ (-p.K.tau p.α) := by
    rw [← Real.rpow_add hr0, sub_eq_add_neg]
  have heps : p.S.eps n = p.S.r n ^ (-p.K.tau p.α) / 10 ^ 4 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hs]
    nlinarith only [hle, hinv, hpos]
  · rw [hrs, heps]
    nlinarith only [hδ1, hτ0]
  · rw [heps]
    linarith only [hτ1]

/-- The unit cell is the cube of side one at the lattice point `0`. -/
theorem triadicCube_zero_eq : triadicCube d 0 = cube (latticePoint (0 : Fin d → ℤ)) 1 := by
  simp only [triadicCube, pow_zero, cube, latticePoint]
  simp

/-- The moment in `t.structure`(i) is the moment (H6) at the lattice point `0`. -/
theorem densityMoment_le_of_densityMomentAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ : Ω → PDE.Vec d → ℝ} {Υ : ℕ} {B : ℝ≥0∞} (h : densityMomentAt P ρ Υ 0 ≤ B) :
    densityMoment P ρ Υ ≤ B := by
  refine le_trans (lintegral_mono fun ω => add_le_add ?_ ?_) h
  · exact iSup₂_mono' fun x hx => ⟨x, by rwa [← triadicCube_zero_eq], le_rfl⟩
  · exact iSup₂_mono' fun x hx => ⟨x, by rwa [← triadicCube_zero_eq], le_rfl⟩

/-- The cell mean in the form of `t.structure`(i) equals `meanDensity`. -/
theorem lintegral_cell_toReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → PDE.Vec d → ℝ}
    (hc : ∀ ω, Continuous (f ω)) (hpos : ∀ ω x, 0 < f ω x)
    (hint : Integrable (fun ω => ∫ x in triadicCube d 0, f ω x) P) :
    (∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (f ω x)) ∂P).toReal =
      ∫ ω, (∫ x in triadicCube d 0, f ω x) ∂P := by
  have h1 : ∀ ω, ∫⁻ x in triadicCube d 0, ENNReal.ofReal (f ω x) =
      ENNReal.ofReal (∫ x in triadicCube d 0, f ω x) := fun ω =>
    (ofReal_integral_eq_lintegral_ofReal (integrableOn_unitCell_of_continuous (hc ω))
      (Eventually.of_forall fun x => (hpos ω x).le)).symm
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ω => integral_nonneg fun x => (hpos ω x).le)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun ω => integral_nonneg fun x => (hpos ω x).le)

/-- `t.structure`(i), for the data of a run, from `p.density` (Section 15) and
`𝒮(n)` for all `n`. The constants `ρ̄` and `ahom` are those of `p.density`. -/
theorem clause_i {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ConstructionParams d}
    {kit : Kit d} {X : Ω → Realization d} {run : Run d} (hd : 3 ≤ d) (hsc : DensityScales p)
    (hrun : IsRun p kit P X run) (hI : ∀ n, InductionHypothesis p kit P X run n)
    (hdens : (∀ n, Integrable (fun ω => ∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x) P ∧
        1 / 2 ≤ meanDensity P X run n ∧ meanDensity P X run n ≤ 2) ∧
      ∃ ρbar σbar : ℝ, Tendsto (meanDensity P X run) atTop (𝓝 ρbar) ∧
        Tendsto run.sigma atTop (𝓝 σbar) ∧
        1 / 4 ≤ σbar / ρbar ∧ σbar / ρbar ≤ 4 ∧
        ∀ n, |meanDensity P X run n - ρbar| ≤
              2 * p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α) ∧
          |Real.log (run.sigma n / σbar)| ≤ 8 * p.S.eps n) :
    ∃ ρbar ahom : ℝ, 1 / 2 ≤ ρbar ∧ ρbar ≤ 2 ∧ 1 / 4 ≤ ahom ∧ ahom ≤ 4 ∧
      Tendsto (meanDensity P X run) atTop (𝓝 ρbar) ∧
      (∀ n, |meanDensity P X run n - ρbar| ≤ 2 * p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α)) ∧
      ∀ n : ℕ, densityMoment P (fun ω => (run.state n (X ω)).fields.rho) (p.K.upsilon p.α) ≤
          ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α) ∧
        |(∫⁻ ω, (∫⁻ x in triadicCube d 0,
            ENNReal.ofReal ((run.state n (X ω)).fields.rho x)) ∂P).toReal - ρbar| +
          |run.sigma n / (ρbar * ahom) - 1| ≤ p.S.r n ^ (-(p.K.tau p.α / 2)) := by
  obtain ⟨hmean, ρbar, σbar, hρ, _, h14, h4, hb⟩ := hdens
  have hρ1 : 1 / 2 ≤ ρbar := ge_of_tendsto' hρ fun n => (hmean n).2.1
  have hρ2 : ρbar ≤ 2 := le_of_tendsto' hρ fun n => (hmean n).2.2
  have hρ0 : 0 < ρbar := by linarith only [hρ1]
  refine ⟨ρbar, σbar / ρbar, hρ1, hρ2, h14, h4, hρ, fun n => (hb n).1, fun n => ⟨?_, ?_⟩⟩
  · exact densityMoment_le_of_densityMomentAt ((hI n).h6 0)
  · have hcell := lintegral_cell_toReal (P := P)
      (f := fun ω => (run.state n (X ω)).fields.rho)
      (fun ω => (hrun.representative n (X ω)).1.1) (fun ω x => rho_pos hrun (hI n) (X ω) x)
      (hmean n).1
    have hmd : meanDensity P X run n = ∫ ω, (∫ x in triadicCube d 0,
        (run.state n (X ω)).fields.rho x) ∂P := rfl
    rw [hcell, ← hmd]
    obtain ⟨hs1, hs2, hs3⟩ := scale_estimates hd hsc n
    have hσ := sigma_mem (hI n)
    have hσ0 : 0 < run.sigma n := by linarith only [hσ.1]
    have hσbar : 0 < σbar := by
      have := (le_div_iff₀ hρ0).1 h14
      linarith only [this, hρ1]
    have hmul : ρbar * (σbar / ρbar) = σbar := mul_div_cancel₀ _ hρ0.ne'
    rw [hmul]
    have hlog := (hb n).2
    have hε : 8 * p.S.eps n ≤ 1 := by linarith only [hs3]
    have hexp : |run.sigma n / σbar - 1| ≤ 2 * (8 * p.S.eps n) := by
      have hx : run.sigma n / σbar = Real.exp (Real.log (run.sigma n / σbar)) :=
        (Real.exp_log (div_pos hσ0 hσbar)).symm
      rw [hx]
      exact (Real.abs_exp_sub_one_le (hlog.trans hε)).trans (by linarith only [hlog])
    have hm := (hb n).1
    nlinarith only [hm, hexp, hs1, hs2]

end IsotropicDrift.Construction.StructureInternal

end
