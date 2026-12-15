/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Proofs.UpdateSolve.TrialBounded
import IsotropicDrift.Foundations.HarnackCore.BallTools
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds

/-!
# The trial coefficient near a point off the closure of the mask (Section 11)

Off `closure 𝒫_n^-` the trial coefficient is `a_n`; its transpose is `ρ aᵗ + h`, and by
continuity of `ρ_n, h_n` and `|a - Id| ≤ ¼ c_eff` (`e.ellipticity.sk`) it is within `c₂ κ` of
`κ (Id + k₀)` with `(κ, k₀) = (ρ_n, h_n/ρ_n)(x₀)` on a small ball.
-/

public section

open MeasureTheory Filter Topology
open PDE IsotropicDrift.Foundations
open scoped Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Every neighbourhood of a point contains a round ball. -/
theorem exists_euclideanBall_subset {x : Vec d} {U : Set (Vec d)} (hU : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ euclideanBall x r ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨ε, hε, (euclideanBall_subset_supBall hε).trans hball⟩

/-- Off the mask, the transposed trial coefficient is `ρ aᵗ + h`. -/
theorem trialCoeff_transpose_of_notMem {σ : ℝ} {Pm : Set (Vec d)} {st : State d}
    {ω : Realization d} (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x) {y : Vec d}
    (hy : y ∉ Pm) :
    (trialCoeff σ Pm st ω y).transpose =
      st.fields.rho y • (ω.a y).transpose + st.fields.h y := by
  classical
  rw [trialCoeff, ite_eq_right hy, State.coeff, gaugedCoeff, Matrix.transpose_sub,
    Matrix.transpose_smul, hskew, sub_neg_eq_add]

/-- `|aᵗ - Id| ≤ c_eff / 8` for the realization (`e.ellipticity.sk`). -/
theorem ae_opNormLe_transpose_sub_one {p : ConstructionParams d} {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0) :
    ∀ᵐ y ∂(volume : Measure (Vec d)),
      OpNormLe ((ω.a y).transpose - 1) (p.K.cEff / 8) := by
  filter_upwards [hω.ae_isEllipticMatrix hΛ1] with y hy
  have h1 : OpNormLe (ω.a y - 1) (p.K.cEff / 8) := by
    refine opNormLe_sub_one_of_isEllipticMatrix hy hΛ (p.K.c0_le.trans (by norm_num))
      (by have := p.K.cEff_pos; positivity) ?_
    have := p.K.c0_le_cEff
    nlinarith [p.K.cEff_pos]
  have h2 := h1.transpose (by have := p.K.cEff_pos; positivity)
  rwa [Matrix.transpose_sub, Matrix.transpose_one] at h2

/-- Closeness to `κ (Id + k₀)` near a point off the closure of the mask. -/
theorem close_of_notMem_closure {p : ConstructionParams d} {σ : ℝ} {Pm : Set (Vec d)}
    {st : State d} {ω : Realization d} {c₂ : ℝ} (hc₂ : 0 < c₂) (hc₂1 : c₂ ≤ 1 / 2)
    (hcE : 4 * p.K.cEff ≤ c₂) (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam)
    (hΛ : p.Lam ≤ 1 + p.K.c0) (hρc : Continuous st.fields.rho)
    (hhc : Continuous st.fields.h) (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x) {x : Vec d}
    (hx : x ∉ closure Pm) :
    ∃ r : ℝ, 0 < r ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ k : Mat d, k.transpose = -k ∧
      ∀ᵐ y ∂volume.restrict (euclideanBall x r),
        OpNormLe ((trialCoeff σ Pm st ω y).transpose - κ • (1 + k)) (c₂ * κ) := by
  set ρ := st.fields.rho with hρdef
  set h := st.fields.h with hhdef
  have hρx := hρ x
  set η := c₂ * ρ x / 4 with hη
  have hηpos : 0 < η := by positivity
  have hN1 : (closure Pm)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
  have hN2 : {y | |ρ y - ρ x| < η} ∈ 𝓝 x :=
    (hρc.continuousAt.eventually (Metric.ball_mem_nhds (ρ x) hηpos))
  have hN3 := eventually_opNormLe_sub_of_continuous hhc x hηpos
  obtain ⟨r, hr, hball⟩ := exists_euclideanBall_subset
    (Filter.inter_mem hN1 (Filter.inter_mem hN2 hN3))
  refine ⟨r, hr, ρ x, hρx, (ρ x)⁻¹ • h x, ?_, ?_⟩
  · rw [Matrix.transpose_smul, hskew, smul_neg]
  · have hell := ae_opNormLe_transpose_sub_one hω hΛ1 hΛ
    rw [ae_restrict_iff' (isOpen_euclideanBall _ _).measurableSet]
    filter_upwards [hell] with y hy hyb
    obtain ⟨h1, h2', h3⟩ := hball hyb
    have h2 : |ρ y - ρ x| < η := h2'
    have hnm : y ∉ Pm := fun hm => h1 (subset_closure hm)
    have hid : (trialCoeff σ Pm st ω y).transpose - ρ x • (1 + (ρ x)⁻¹ • h x) =
        ρ y • ((ω.a y).transpose - 1) + (ρ y - ρ x) • (1 : Mat d) + (h y - h x) := by
      rw [trialCoeff_transpose_of_notMem hskew hnm]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hid]
    have hρy : ρ y ≤ 2 * ρ x := by
      have := abs_lt.mp h2
      nlinarith [hηpos, hc₂1, hρx]
    have hb1 : OpNormLe (ρ y • ((ω.a y).transpose - 1)) (ρ y * (p.K.cEff / 8)) := by
      have := hy.smul (ρ y)
      rwa [abs_of_pos (hρ y)] at this
    have hb2 : OpNormLe ((ρ y - ρ x) • (1 : Mat d)) η :=
      (opNormLe_smul_one _).mono h2.le
    refine ((hb1.add hb2).add h3).mono ?_
    have hE : p.K.cEff / 8 ≤ c₂ / 32 := by linarith only [hcE]
    have hρ1 : ρ y * (p.K.cEff / 8) ≤ 2 * ρ x * (c₂ / 32) :=
      mul_le_mul hρy hE (by have := p.K.cEff_pos; positivity) (by positivity)
    have : η = c₂ * ρ x / 4 := hη
    nlinarith [mul_pos hc₂ hρx]

end IsotropicDrift.Construction

end
