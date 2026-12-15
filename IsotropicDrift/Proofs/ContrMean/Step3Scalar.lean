/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Foundations.LABlocks.Deficits
public import IsotropicDrift.Foundations.LABlocks.SigmaStar
import IsotropicDrift.Proofs.Contraction.Iteration
import IsotropicDrift.Foundations.CoarseGrainedMore.Excess
import IsotropicDrift.Foundations.Deficit.Diagonalization

/-! # Scalar part of Step 3 of `p.contraction.step` (Section 10)

The deterministic arithmetic between the Claim, the gluing comparison and the final Loewner bound:
the deficit is monotone for the Loewner order and raised by `δ (σ_n/σ + σ/σ_n)/2` by adding
`δ B_{σ_n}`; one step of the recurrence `d_{K_A R} ≤ (1-2ν) d_R + 4δ`; its iteration with an
additive error; and the passage from the deficits to the Loewner bound `E A_H ≤ (1+x) B_σ`.
-/

public section

open Matrix
open scoped MatrixOrder

namespace IsotropicDrift.Construction.ContrMean

open Foundations

variable {d : ℕ}

/-- The test vector `(p, q) = (e/√(2σ), ι √(σ/2) e)` of the balanced direction `ι = ±1`. -/
private theorem deficit_quad_identity (hd : 0 < d) {σ ι : ℝ} (hσ : 0 < σ) (hι : ι ^ 2 = 1)
    :
    ∃ p q : Fin d → ℝ, ∀ a b μ : ℝ,
      Sum.elim p q ⬝ᵥ scalarBlocks a b μ *ᵥ Sum.elim p q = deficit a b μ σ ι + 1 := by
  let i : Fin d := ⟨0, hd⟩
  let e : Fin d → ℝ := Pi.single i 1
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  let s₁ := Real.sqrt (1 / (2 * σ))
  let s₂ := ι * Real.sqrt (σ / 2)
  have h1 : s₁ ^ 2 = 1 / (2 * σ) := Real.sq_sqrt (by positivity)
  have h2 : s₂ ^ 2 = σ / 2 := by
    rw [mul_pow, hι, one_mul]
    exact Real.sq_sqrt (by positivity)
  have h12 : s₁ * s₂ = ι / 2 := by
    have : Real.sqrt (1 / (2 * σ)) * Real.sqrt (σ / 2) = 1 / 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      rw [show 1 / (2 * σ) * (σ / 2) = (1 / 2) ^ 2 by field_simp]
      exact Real.sqrt_sq (by norm_num)
    simp only [s₁, s₂]
    rw [mul_left_comm, this]
    ring
  refine ⟨s₁ • e, s₂ • e, fun a b μ => ?_⟩
  rw [quad_scalarBlocks]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hee, mul_one]
  have : s₁ * s₁ = 1 / (2 * σ) := by rw [← sq]; exact h1
  have h3 : s₂ * s₂ = σ / 2 := by rw [← sq]; exact h2
  rw [this, h3, mul_comm s₂ s₁, h12]
  unfold deficit
  field_simp
  ring

/-- The Loewner order of two scalar-block matrices bounds the deficits. -/
theorem deficit_le_of_loewnerLE (hd : 0 < d) {σ ι : ℝ} (hσ : 0 < σ) (hι : ι ^ 2 = 1)
    {a b μ a' b' μ' : ℝ}
    (h : LoewnerLE (scalarBlocks (d := d) a b μ) (scalarBlocks a' b' μ')) :
    deficit a b μ σ ι ≤ deficit a' b' μ' σ ι := by
  obtain ⟨p, q, hq⟩ := deficit_quad_identity hd hσ hι
  have := h (Sum.elim p q)
  rw [hq, hq] at this
  linarith only [this]

theorem scalarBlocks_add_smul_bSigma {a b μ δ σn : ℝ} :
    scalarBlocks (d := d) a b μ + δ • bSigma σn =
      scalarBlocks (a + δ * σn) (b + δ * σn⁻¹) μ := by
  unfold scalarBlocks bSigma
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply, Matrix.fromBlocks] <;> split_ifs <;> ring

/-- Adding `δ B_{σ_n}` raises the deficit at `σ` by `δ (σ_n/σ + σ/σ_n)/2` (Section 10, the first
inequality of `e.glue`). -/
theorem deficit_le_of_loewnerLE_add_bSigma (hd : 0 < d) {σ σn ι δ : ℝ} (hσ : 0 < σ)
    (hσn : 0 < σn) (hι : ι ^ 2 = 1) {a b μ a' b' μ' : ℝ}
    (h : LoewnerLE (scalarBlocks (d := d) a b μ)
      (scalarBlocks a' b' μ' + δ • bSigma σn)) :
    deficit a b μ σ ι ≤ deficit a' b' μ' σ ι + δ * ((σn / σ + σ / σn) / 2) := by
  rw [scalarBlocks_add_smul_bSigma] at h
  have := deficit_le_of_loewnerLE hd hσ hι h
  refine this.trans (le_of_eq ?_)
  have := hσn.ne'
  unfold deficit
  field_simp
  ring

/-- If `σ_n/σ ∈ [1/2, 2]` the correction is at most `2δ`: the deficit is raised by `≤ 2δ`. -/
theorem deficit_le_of_loewnerLE_add_bSigma' (hd : 0 < d) {σ σn ι δ : ℝ} (hσ : 0 < σ)
    (hσn : 0 < σn) (hδ : 0 ≤ δ) (hι : ι ^ 2 = 1) (hr : σn / σ ≤ 2) (hr' : σ / σn ≤ 2)
    {a b μ a' b' μ' : ℝ}
    (h : LoewnerLE (scalarBlocks (d := d) a b μ)
      (scalarBlocks a' b' μ' + δ • bSigma σn)) :
    deficit a b μ σ ι ≤ deficit a' b' μ' σ ι + 2 * δ := by
  have := deficit_le_of_loewnerLE_add_bSigma hd hσ hσn hι h
  have h2 : δ * ((σn / σ + σ / σn) / 2) ≤ 2 * δ := by nlinarith only [hr, hr', hδ]
  linarith only [this, h2]

/-- One step of the recurrence of Step 3 (Section 10): the Claim (`E ≤ (1-2ν) D + 2 (T-D)²`), the
quadratic error `(T-D)² ≤ δ` of Step 2 and the gluing correction `2δ` give
`d_{K_A R} ≤ (1-2ν) d_R + 4δ`. -/
theorem deficit_step_recurrence {Dparent Eglued D T ν δ : ℝ}
    (hglue : Dparent ≤ Eglued + 2 * δ) (hclaim : Eglued ≤ (1 - 2 * ν) * D + 2 * (T - D) ^ 2)
    (hquad : (T - D) ^ 2 ≤ δ) :
    Dparent ≤ (1 - 2 * ν) * D + 4 * δ := by
  linarith only [hglue, hclaim, hquad]

/-- Iteration of `F_{j+k} ≤ q F_j + δ'` (Section 10): the decay rate is the one of
`exists_deficit_decay_rate`, with the additive error `δ'/(1-q)` (stated as `δ'/(2ν)`). -/
theorem exists_additive_decay_rate (k : ℕ) (hk : 0 < k) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1 / 4) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 32 ∧
      ∀ (F : ℕ → ℝ) (B δ : ℝ), 0 ≤ B → 0 ≤ δ →
      ∀ M, (∀ j ≤ M, F j ≤ B) →
      (∀ j, j + k ≤ M → F (j + k) ≤ (1 - 2 * ν) * F j + δ) →
      ∀ m ≤ M, F m ≤ δ / (2 * ν) + 2 * (3 : ℝ) ^ (-(γ * m)) * B := by
  obtain ⟨γ, hγ, hγ', hdec⟩ := Proofs.Contraction.exists_deficit_decay_rate k hk
    (q := 1 - 2 * ν) (by linarith only [hν₁]) (by linarith only [hν₀])
  refine ⟨γ, hγ, hγ', fun F B δ hB hδ M hF hstep m hm => ?_⟩
  have hc : 0 ≤ δ / (2 * ν) := by positivity
  have hcq : δ / (2 * ν) * (2 * ν) = δ := by field_simp
  have := hdec (fun j => F j - δ / (2 * ν)) B hB M
    (fun j hj => by linarith only [hF j hj, hc])
    (fun j hj => by
      have := hstep j hj
      nlinarith only [this, hcq])
    m hm
  linarith only [this]

/-- From the deficits to the Loewner bound (Section 10): if `B_σ^{-1/2} M B_σ^{-1/2} ≥ (1-z) I`
and `d⁺ + d⁻ + z ≤ x` then `M ≤ (1+x) B_σ`. -/
theorem loewnerLE_of_deficits (hd : 0 < d) {σ a b μ z x : ℝ} (hσ : 0 < σ)
    (hPD : (scalarBlocks (d := d) a b μ).PosDef) (hz : 0 ≤ z)
    (hM : (1 - z) • (1 : Mat2 d) ≤
      bSigmaInvSqrt σ * scalarBlocks a b μ * bSigmaInvSqrt σ)
    (hx : deficit a b μ σ 1 + deficit a b μ σ (-1) + z ≤ x) (hx0 : 0 ≤ x) :
    LoewnerLE (scalarBlocks (d := d) a b μ) ((1 + x) • bSigma σ) := by
  obtain ⟨-, hex⟩ := balanced_deficits_matrixExcess hd hσ hPD hz hM
  have hex' : matrixExcess (scalarBlocks (d := d) a b μ) σ ≤ x :=
    hex.trans (max_le hx hx0)
  have hsymm : (scalarBlocks (d := d) a b μ).IsSymm := by
    simp [Matrix.IsSymm, scalarBlocks, fromBlocks_transpose]
  have hpsd := (matrixExcess_le_iff hsymm hσ hx0).mp hex'
  intro v
  have := hpsd.dotProduct_mulVec_nonneg v
  simp only [Matrix.sub_mulVec, dotProduct_sub] at this
  exact sub_nonneg.mp this

end IsotropicDrift.Construction.ContrMean

end
