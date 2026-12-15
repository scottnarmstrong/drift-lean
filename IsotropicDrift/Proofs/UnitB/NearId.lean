/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateSolve.CloseOffMask
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds

/-!
# The coefficient `a'_t` is close to a constant `κ (Id + k)` near every point (Section 13)

Near a point `x₀`, with `κ = ρ'(x₀)` and `k = -h'(x₀)/κ` skew, the coefficient
`a' = ρ' a - h'` satisfies `|a' - κ (Id + k)| ≤ (c_eff / 2) κ` on a small ball: the term
`ρ' (a - Id)` is at most `ρ' c_eff / 8 ≤ κ c_eff / 4` by `e.ellipticity.sk`, and the other two
terms are small by continuity of `ρ'` and `h'`.
-/

public section

open MeasureTheory Filter Topology Set
open PDE IsotropicDrift.Foundations
open scoped Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The local near-constant form of `a'_t` required by the local Harnack input. -/
theorem aNew_near_const (c : RepairCtx d) (n : ℕ) {W : Set (Vec d)} (hW : IsOpen W)
    (hω : InRealizationSpace c.p.Lam c.ω) (hΛ1 : 1 ≤ c.p.Lam) (hΛ : c.p.Lam ≤ 1 + c.p.K.c0)
    (hρc : Continuous (c.upd n).rho) (hhc : Continuous (c.upd n).h)
    (hρpos : ∀ x, 0 < (c.upd n).rho x) (hskew : ∀ x, IsSkew ((c.upd n).h x)) :
    ∀ x ∈ W, ∃ s b : ℝ, 0 < s ∧ 0 < b ∧ euclideanBall x s ⊆ W ∧
      ∃ k : Mat d, k.transpose = -k ∧
        ∀ᵐ w ∂volumeOn (euclideanBall x s), ∀ ξ,
          vecEuclideanNorm (matVecMul (c.aNew n w - b • (1 + k)) ξ) ≤
            (c.p.K.cEff / 2) * b * vecEuclideanNorm ξ := by
  intro x hx
  set ρ := (c.upd n).rho with hρdef
  set h := (c.upd n).h with hhdef
  have hE := c.p.K.cEff_pos
  have hE1 := c.p.K.cEff_le
  have hρx := hρpos x
  set η := c.p.K.cEff * ρ x / 8 with hη
  have hηpos : 0 < η := by positivity
  have hN1 : W ∈ 𝓝 x := hW.mem_nhds hx
  have hN2 : {y | |ρ y - ρ x| < η} ∈ 𝓝 x :=
    hρc.continuousAt.eventually (Metric.ball_mem_nhds (ρ x) hηpos)
  have hN3 := eventually_opNormLe_sub_of_continuous hhc x hηpos
  obtain ⟨r, hr, hball⟩ := exists_euclideanBall_subset
    (Filter.inter_mem hN1 (Filter.inter_mem hN2 hN3))
  refine ⟨r, ρ x, hr, hρx, fun y hy => (hball hy).1, (ρ x)⁻¹ • -h x, ?_, ?_⟩
  · have hs : (h x).transpose = -h x := hskew x
    rw [Matrix.transpose_smul, Matrix.transpose_neg, hs, smul_neg]
  · have hell : ∀ᵐ y ∂(volume : Measure (Vec d)), OpNormLe (c.ω.a y - 1) (c.p.K.cEff / 8) := by
      filter_upwards [hω.ae_isEllipticMatrix hΛ1] with y hy
      refine opNormLe_sub_one_of_isEllipticMatrix hy hΛ (c.p.K.c0_le.trans (by norm_num))
        (by positivity) ?_
      have := c.p.K.c0_le_cEff
      nlinarith [c.p.K.cEff_pos]
    rw [ae_restrict_iff' (isOpen_euclideanBall _ _).measurableSet]
    filter_upwards [hell] with y hy hyb
    obtain ⟨_, h2', h3⟩ := hball hyb
    have h2 : |ρ y - ρ x| < η := h2'
    have hid : c.aNew n y - ρ x • (1 + (ρ x)⁻¹ • -h x) =
        ρ y • (c.ω.a y - 1) + (ρ y - ρ x) • (1 : Mat d) + -(h y - h x) := by
      simp only [RepairCtx.aNew, gaugedCoeff]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.neg_apply, Matrix.one_apply]
      field_simp
      ring
    rw [hid]
    have hρy : ρ y ≤ 2 * ρ x := by
      have := abs_lt.mp h2
      nlinarith [hηpos, hE1, hρx]
    have hb1 : OpNormLe (ρ y • (c.ω.a y - 1)) (ρ y * (c.p.K.cEff / 8)) := by
      have := hy.smul (ρ y)
      rwa [abs_of_pos (hρpos y)] at this
    have hb2 : OpNormLe ((ρ y - ρ x) • (1 : Mat d)) η :=
      (opNormLe_smul_one _).mono h2.le
    refine ((hb1.add hb2).add h3.neg).mono ?_
    have hρ1 : ρ y * (c.p.K.cEff / 8) ≤ 2 * ρ x * (c.p.K.cEff / 8) :=
      mul_le_mul_of_nonneg_right hρy (by positivity)
    have : η = c.p.K.cEff * ρ x / 8 := hη
    nlinarith [mul_pos hE hρx]

end IsotropicDrift.Construction

end
