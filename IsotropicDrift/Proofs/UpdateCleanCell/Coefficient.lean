/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Frozen.Defs.BallUnion
public import IsotropicDrift.Construction.Run
public import PDEFoundation.Ambient.CoefficientField
import PDEFoundation.Ambient.EllipticNormalization
import IsotropicDrift.Proofs.UpdateSolve.CloseOnMask
import IsotropicDrift.Proofs.UpdateSolve.MatrixBounds
import IsotropicDrift.Proofs.UpdateSolve.TrialBounded

/-!
# The coefficient `a_n` on a cell: floor and closeness

The paper, Section 11.  For a state with `ρ_n > 0` and `h_n`
skew and a realization of `λ = 1`, the symmetric part of `a_n = ρ_n a - h_n` is `ρ_n` times that
of `a`, so a lower bound of `ρ_n` is a coercivity floor; and off the removed set the coefficient
is within `2 c_eff` of `Id` (`(H3)` and `e.ellipticity.sk`).
-/

public section

open MeasureTheory PDE
open scoped Matrix

namespace IsotropicDrift.UpdateCleanCell

open IsotropicDrift.Construction

variable {d : ℕ}

private theorem symmPart_gaugedCoeff_eq' {a h : Mat d} {ρ : ℝ} (hh : hᵀ = -h) :
    symmPart (ρ • a - h) = ρ • symmPart a := by
  ext i j
  have hij := congr_fun (congr_fun hh i) j
  change h j i = -h i j at hij
  simp only [symmPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hij]
  ring

/-- Pointwise: `λ |ξ|² ≤ ξ · (symm (ρ a - h)) ξ` when `λ ≤ ρ`, `h` skew, `symm a ≥ 1`. -/
theorem floor_pointwise {a h : Mat d} {ρ lam : ℝ} (hh : hᵀ = -h) (hlam : lam ≤ ρ)
    (hlam0 : 0 ≤ lam) {Lam : ℝ} (ha : IsEllipticMatrix 1 Lam a) (ξ : Vec d) :
    lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (ρ • a - h)) ξ) := by
  rw [symmPart_gaugedCoeff_eq' hh]
  change lam * vecNormSq ξ ≤ ξ ⬝ᵥ ((ρ • symmPart a) *ᵥ ξ)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hlam (vecNormSq_nonneg _)).trans
  apply mul_le_mul_of_nonneg_left _ (hlam0.trans hlam)
  rw [show (ξ ⬝ᵥ (symmPart a *ᵥ ξ)) = vecDot ξ (matVecMul (symmPart a) ξ) from rfl,
    vecDot_symmPart_matVecMul]
  simpa only [one_mul] using ha.2.2.1 ξ

/-- **Floor on a set**: if `ρ_n ≥ λ` a.e. on `U`, then `a_n` has symmetric part at least `λ` there. -/
theorem coeff_floor_ae {p : ConstructionParams d} {st : State d} {ω : Realization d}
    (hω : InRealizationSpace p.Lam ω) (hΛ : 1 ≤ p.Lam)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x) {U : Set (Vec d)} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hρ : ∀ᵐ x ∂volume.restrict U, lam ≤ st.fields.rho x) :
    ∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      lam * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (st.coeff ω x)) ξ) := by
  have hell : ∀ᵐ x ∂volume.restrict U, IsEllipticMatrix 1 p.Lam (ω.a x) :=
    ae_restrict_of_ae (hω.ae_isEllipticMatrix hΛ)
  filter_upwards [hρ, hell] with x hx ha ξ
  exact floor_pointwise (hskew x) hx hlam0 ha ξ

/-- **Closeness off the removed set**: `|a_n - Id| ≤ 2 c_eff` a.e. on `U ∖ B_{1.60}[ℋ_n]`,
given `𝒰_n ⊆ B_{1.60}[ℋ_n]`. -/
theorem coeff_close_ae {p : ConstructionParams d} {n : ℕ} {st : State d} {ω : Realization d}
    (hd : 0 < d) (hω : InRealizationSpace p.Lam ω) (hΛ1 : 1 ≤ p.Lam) (hΛ : p.Lam ≤ 1 + p.K.c0)
    (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x)
    (hH3 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ removedSet p n st.labels → ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (st.fields.h x) ξ) ≤
        (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |st.fields.rho x - 1|) *
          vecEuclideanNorm ξ)
    (hrem : removedSet p n st.labels ⊆ ballUnion 1.60 st.labels) {U : Set (Vec d)}
    (hU : MeasurableSet U) :
    ∀ᵐ x ∂volume.restrict (U \ ballUnion 1.60 st.labels),
      OpNormLe (st.coeff ω x - 1) (2 * p.K.cEff) := by
  have h := ae_opNormLe_transpose_coeff_sub_one (σ := 1) (Pm := (∅ : Set (Vec d))) (st := st)
    hd hω hΛ1 hΛ hρ hskew hH3
  have hmB : MeasurableSet (ballUnion 1.60 st.labels) := by
    have ho : IsOpen (ballUnion 1.60 st.labels) :=
      isOpen_biUnion fun β _ => isOpen_lt
        (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const
    exact ho.measurableSet
  rw [ae_restrict_iff' (hU.diff hmB)]
  filter_upwards [h] with x hx hxm
  have hxr : x ∉ removedSet p n st.labels := fun hr => hxm.2 (hrem hr)
  have h1 := hx hxr (Set.notMem_empty x)
  have e : trialCoeff 1 (∅ : Set (Vec d)) st ω x = st.coeff ω x := by
    simp [trialCoeff]
  rw [e] at h1
  have h2 := OpNormLe.transpose p.K.cEff_pos.le h1
  rw [Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_one] at h2
  exact h2.mono (by linarith only [p.K.cEff_pos])

end IsotropicDrift.UpdateCleanCell

end
