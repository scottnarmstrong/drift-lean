/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Construction.GeometryInterface
import IsotropicDrift.Proofs.UpdateSolve.CloseOffMask
import IsotropicDrift.Proofs.UpdateSolve.MaskGeometry

/-!
# The trial coefficient near a point of the closure of the mask (Section 11)

Near `x₀ ∈ closure 𝒫_n^-` the trial coefficient is `σ_n Id` on the mask and `a_n` off it, and off
the mask the point is off the removed set, where (H3) and `e.ellipticity.sk` give
`|a_n - Id| ≤ c_eff`; with `|σ_n - 1| ≤ 2 c_eff` and `4 c_eff ≤ c₂` the coefficient is within
`3 c_eff ≤ c₂ σ_n` of `σ_n Id`.
-/

public section

open MeasureTheory Filter Topology
open PDE
open scoped Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (H3) and `e.ellipticity.sk`: off the removed set and the mask, `|(a_n)ᵗ - Id| ≤ c_eff`. -/
theorem ae_opNormLe_transpose_coeff_sub_one {p : ConstructionParams d} {n : ℕ} {σ : ℝ}
    {Pm : Set (Vec d)} {st : State d} {ω : Realization d} (hd : 0 < d)
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ) :
    ∀ᵐ y ∂(volume : Measure (Vec d)), y ∉ removedSet p n st.labels → y ∉ Pm →
      OpNormLe ((trialCoeff σ Pm st ω y).transpose - 1) p.K.cEff := by
  filter_upwards [ae_opNormLe_transpose_sub_one hω hΛ1 hΛ, hH3] with y hy hh hyr hym
  have hE := p.K.cEff_pos
  have hE1 := p.K.cEff_le
  set C := p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho y - 1| with hC
  have hhy : OpNormLe (st.fields.h y) C := hh hyr
  have hC0 : 0 ≤ C := by
    have H := (vecEuclideanNorm_nonneg _).trans (hhy (basisVec (⟨0, hd⟩ : Fin d)))
    rwa [vecEuclideanNorm_basisVec, mul_one] at H
  have hsize : p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) ≤ p.K.cEff / 2 :=
    mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have hCe : |st.fields.rho y - 1| + C = p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) := by
    rw [hC]; ring
  have hρ1 : |st.fields.rho y - 1| ≤ p.K.cEff / 2 := by linarith only [hsize, hC0, hCe]
  have hρy : st.fields.rho y ≤ 17 / 16 := by
    have := le_abs_self (st.fields.rho y - 1)
    linarith only [this, hρ1, hE1]
  have hid : (trialCoeff σ Pm st ω y).transpose - 1 =
      st.fields.rho y • ((ω.a y).transpose - 1) + (st.fields.rho y - 1) • (1 : Mat d) +
        st.fields.h y := by
    rw [trialCoeff_transpose_of_notMem hskew hym]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hid]
  have hb1 : OpNormLe (st.fields.rho y • ((ω.a y).transpose - 1))
      (st.fields.rho y * (p.K.cEff / 8)) := by
    have := hy.smul (st.fields.rho y)
    rwa [abs_of_pos (hρ y)] at this
  have hb2 : OpNormLe ((st.fields.rho y - 1) • (1 : Mat d)) |st.fields.rho y - 1| :=
    opNormLe_smul_one _
  refine ((hb1.add hb2).add hhy).mono ?_
  have : st.fields.rho y * (p.K.cEff / 8) ≤ 17 / 16 * (p.K.cEff / 8) :=
    mul_le_mul_of_nonneg_right hρy (by positivity)
  linarith only [this, hCe, hsize, hE]

/-- Closeness to `σ_n Id` near a point of the closure of the mask. -/
theorem close_of_mem_closure {p : ConstructionParams d} {n : ℕ} {σ : ℝ} {Pm : Set (Vec d)}
    {st : State d} {ω : Realization d} {c₂ : ℝ} (hd : 0 < d) (hcE : 4 * p.K.cEff ≤ c₂)
    (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hσ : |σ - 1| ≤ 2 * p.K.cEff) (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ)
    (hrem : removedSet p n st.labels ⊆ holeUnion p st)
    (hG1 : ∀ D ∈ holes p st.labels, ¬ Disjoint D.carrier Pm → D.carrier ⊆ Pm)
    (hG2 : LocallyFinite (fun D : ↥(holes p st.labels) => D.1.carrier))
    (hG3 : ∀ D ∈ holes p st.labels, Disjoint D.carrier Pm → ∀ z ∈ closure Pm,
      z ∉ closure D.carrier)
    {x : Vec d} (hx : x ∈ closure Pm) :
    ∃ r : ℝ, 0 < r ∧ ∀ᵐ y ∂volume.restrict (euclideanBall x r),
      OpNormLe ((trialCoeff σ Pm st ω y).transpose - σ • (1 + (0 : Mat d))) (c₂ * σ) := by
  classical
  obtain ⟨r, hr, hsub⟩ := exists_ball_sets_subset_mask (S := fun D : ↥(holes p st.labels) => D.1.carrier)
    hG2 (fun D hD => hG1 D.1 D.2 hD) (fun D hD => hG3 D.1 D.2 hD) hx
  refine ⟨r, hr, ?_⟩
  rw [ae_restrict_iff' (isOpen_euclideanBall _ _).measurableSet]
  filter_upwards [ae_opNormLe_transpose_coeff_sub_one (σ := σ) (Pm := Pm) hd hω hΛ1 hΛ hρ
    hskew hH3] with y hy hyb
  have hE := p.K.cEff_pos
  have hE1 := p.K.cEff_le
  have hσ1 : 7 / 8 ≤ σ := by linarith only [(abs_le.mp hσ).1, hE1]
  rw [add_zero]
  by_cases hm : y ∈ Pm
  · classical
    have h0 : (trialCoeff σ Pm st ω y).transpose - σ • (1 : Mat d) = 0 := by
      rw [trialCoeff, ite_eq_left hm, Matrix.transpose_smul, Matrix.transpose_one, sub_self]
    rw [h0]
    intro ξ
    have : matVecMul (0 : Mat d) ξ = 0 := by
      change (0 : Mat d).mulVec ξ = 0
      rw [Matrix.zero_mulVec]
    rw [this]
    have h00 : vecEuclideanNorm (0 : Vec d) = 0 := vecEuclideanNorm_eq_zero_iff.mpr rfl
    rw [h00]
    exact mul_nonneg (mul_nonneg (by linarith only [hcE, hE]) (by linarith only [hσ1]))
      (vecEuclideanNorm_nonneg _)
  · have hnr : y ∉ removedSet p n st.labels := by
      intro hyr
      obtain ⟨D, hD, hyD⟩ := Set.mem_iUnion₂.mp (hrem hyr)
      exact hm (hsub ⟨D, hD⟩ ⟨y, hyD, hyb⟩ hyD)
    have h1 := hy hnr hm
    have h2 : OpNormLe ((1 - σ) • (1 : Mat d)) |1 - σ| := opNormLe_smul_one _
    have hid : (trialCoeff σ Pm st ω y).transpose - σ • (1 : Mat d) =
        ((trialCoeff σ Pm st ω y).transpose - 1) + (1 - σ) • (1 : Mat d) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hid]
    refine (h1.add h2).mono ?_
    have habs : |1 - σ| ≤ 2 * p.K.cEff := by rwa [abs_sub_comm]
    have : 4 * p.K.cEff * (7 / 8) ≤ c₂ * σ :=
      mul_le_mul hcE hσ1 (by norm_num) (by linarith only [hcE, hE])
    linarith only [habs, this, hE]

end IsotropicDrift.Construction

end
