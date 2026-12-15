/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import IsotropicDrift.Proofs.UpdateSolve.Gauged
import IsotropicDrift.Foundations.RoughGradient.Algebra
import IsotropicDrift.Foundations.HarnackCore.BallTools

/-!
# The trial coefficient is bounded and coercive on a bounded set (Section 11)

By (H3), `a_n = ρ_n a - h_n` has `ρ_n, h_n` continuous, `ρ_n > 0`, `h_n` skew, and `a` is
elliptic with `λ = 1`, `Λ`; so `a_n^Z`, equal to `σ Id` on the mask and to `a_n` elsewhere, is
bounded with `ξ · a_n^Z ξ ≥ min{σ, ρ_n} |ξ|²`. On a bounded set both bounds are uniform.
-/

public section

open MeasureTheory Filter Topology
open PDE IsotropicDrift.Foundations IsotropicDrift.Foundations.RoughDrift
open scoped Matrix

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem vecDot_matVecMul_transpose (M : Mat d) (ξ : Vec d) :
    vecDot ξ (matVecMul M.transpose ξ) = vecDot ξ (matVecMul M ξ) := by
  change ξ ⬝ᵥ M.transpose.mulVec ξ = ξ ⬝ᵥ M.mulVec ξ
  rw [Matrix.mulVec_transpose, dotProduct_comm ξ (ξ ᵥ* M), Matrix.dotProduct_mulVec]

/-- The ellipticity of the realization, as `IsEllipticMatrix 1 Λ`. -/
theorem InRealizationSpace.ae_isEllipticMatrix {Λ : ℝ} {ω : Realization d}
    (hω : InRealizationSpace Λ ω) (hΛ : 1 ≤ Λ) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), IsEllipticMatrix 1 Λ (ω.a x) := by
  filter_upwards [hω.2.1] with x ha
  refine ⟨zero_lt_one, hΛ, fun ξ => ?_, fun ξ => (ha ξ).2⟩
  rw [one_mul]
  exact (ha ξ).1

private theorem matVecMul_smul_one (σ : ℝ) (ξ : Vec d) :
    matVecMul (σ • (1 : Mat d)) ξ = σ • ξ := by
  change (σ • (1 : Mat d)).mulVec ξ = σ • ξ
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The entries of the trial coefficient are measurable. -/
theorem trialCoeff_entry_aestronglyMeasurable {p : ConstructionParams d} {σ : ℝ}
    {Pm : Set (Vec d)} {st : State d} {ω : Realization d} (hω : InRealizationSpace p.Lam ω)
    (hPm : MeasurableSet Pm) (hρc : Continuous st.fields.rho) (hhc : Continuous st.fields.h)
    (i j : Fin d) : AEStronglyMeasurable (fun x => trialCoeff σ Pm st ω x i j) volume := by
  classical
  have h1 : AEStronglyMeasurable (fun x => ω.a x i j) volume :=
    (continuous_id.matrix_elem i j).comp_aestronglyMeasurable hω.1
  have h2 : AEStronglyMeasurable (fun x => st.fields.rho x * ω.a x i j - st.fields.h x i j)
      volume :=
    ((hρc.aestronglyMeasurable.mul h1).sub (hhc.matrix_elem i j).aestronglyMeasurable)
  have he : (fun x => trialCoeff σ Pm st ω x i j) =
      fun x => if x ∈ Pm then σ * (1 : Mat d) i j else
        st.fields.rho x * ω.a x i j - st.fields.h x i j := by
    funext x
    unfold trialCoeff
    split_ifs <;> simp [State.coeff, gaugedCoeff]
  have hind : (fun x => trialCoeff σ Pm st ω x i j) =
      fun x => Pm.indicator (fun _ => σ * (1 : Mat d) i j) x +
        Pmᶜ.indicator (fun x => st.fields.rho x * ω.a x i j - st.fields.h x i j) x := by
    rw [he]
    funext x
    by_cases hx : x ∈ Pm <;> simp [hx]
  rw [hind]
  exact aestronglyMeasurable_iff_aemeasurable.mpr
    ((aemeasurable_const.indicator hPm).add (h2.aemeasurable.indicator hPm.compl))

/-- Uniform bounds of the trial coefficient on a bounded open set `B`. -/
theorem trialCoeff_isBoundedCoercive {p : ConstructionParams d} {σ : ℝ} {Pm : Set (Vec d)}
    {st : State d} {ω : Realization d} (hω : InRealizationSpace p.Lam ω) (hΛ : 1 ≤ p.Lam)
    (hσ : 0 < σ) (hPm : MeasurableSet Pm) (hρc : Continuous st.fields.rho)
    (hhc : Continuous st.fields.h) (hρ : ∀ x, 0 < st.fields.rho x)
    (hskew : ∀ x, (st.fields.h x).transpose = -st.fields.h x) {B : Set (Vec d)}
    (hBo : IsOpen B) (hB : Bornology.IsBounded B) :
    ∃ μ M : ℝ, 0 < μ ∧
      IsBoundedCoercive (fun x => (trialCoeff σ Pm st ω x).transpose) B μ M := by
  classical
  have hK := hB.isCompact_closure
  obtain ⟨Ci, hCi⟩ := hK.exists_bound_of_continuousOn
    (hρc.inv₀ fun x => (hρ x).ne').continuousOn
  obtain ⟨Cr, hCr⟩ := hK.exists_bound_of_continuousOn hρc.continuousOn
  obtain ⟨Ch, hCh0, hCh⟩ := exists_opNormLe_of_continuous hK hhc
  have hCi' : ∀ y ∈ closure B, (st.fields.rho y)⁻¹ ≤ max Ci 1 := fun y hy => by
    have := hCi y hy
    simp only [Pi.inv_apply, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hCr' : ∀ y ∈ closure B, st.fields.rho y ≤ max Cr 0 := fun y hy => by
    have := hCr y hy
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  have hC1 : 0 < max Ci 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hρlow : ∀ y ∈ closure B, (max Ci 1)⁻¹ ≤ st.fields.rho y := fun y hy => by
    rw [inv_le_comm₀ hC1 (hρ y)]
    exact hCi' y hy
  have hΛ0 : 0 < p.Lam := lt_of_lt_of_le one_pos hΛ
  refine ⟨min σ (max Ci 1)⁻¹, max σ (max Cr 0 * p.Lam + Ch), lt_min hσ (inv_pos.mpr hC1),
    ⟨fun i j => ?_, (hσ.le).trans (le_max_left _ _), ?_, ?_⟩⟩
  · have h := (trialCoeff_entry_aestronglyMeasurable (σ := σ) hω hPm hρc hhc j i).mono_measure
      (Measure.restrict_le_self (μ := volume) (s := B))
    simpa [Matrix.transpose_apply] using h
  · have hell := hω.ae_isEllipticMatrix hΛ
    have hell' : ∀ᵐ x ∂volumeOn B, IsEllipticMatrix 1 p.Lam (ω.a x) := ae_restrict_of_ae hell
    filter_upwards [hell', ae_restrict_mem hBo.measurableSet] with x ha hx
    have hx' := subset_closure hx
    have hop : OpNormLe (trialCoeff σ Pm st ω x) (max σ (max Cr 0 * p.Lam + Ch)) := by
      by_cases hm : x ∈ Pm
      · intro ξ
        rw [trialCoeff, ite_eq_left hm, matVecMul_smul_one, vecEuclideanNorm_smul,
          abs_of_pos hσ]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (vecEuclideanNorm_nonneg _)
      · rw [trialCoeff, ite_eq_right hm]
        intro ξ
        refine ((gauged_opNormLe (hρ x) ha (hCh x hx')) ξ).trans
          (mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg _))
        exact (add_le_add_left (mul_le_mul (hCr' x hx') le_rfl hΛ0.le (le_max_right _ _)) _).trans
          (le_max_right _ _)
    exact fun ξ => RoughGradient.vecEuclideanNorm_matVecMul_transpose_le
      ((hσ.le).trans (le_max_left _ _)) hop ξ
  · have hell := hω.ae_isEllipticMatrix hΛ
    have hell' : ∀ᵐ x ∂volumeOn B, IsEllipticMatrix 1 p.Lam (ω.a x) := ae_restrict_of_ae hell
    filter_upwards [hell', ae_restrict_mem hBo.measurableSet] with x ha hx ξ
    have hx' := subset_closure hx
    rw [vecDot_matVecMul_transpose]
    by_cases hm : x ∈ Pm
    · rw [trialCoeff, ite_eq_left hm, matVecMul_smul_one]
      change _ ≤ ξ ⬝ᵥ σ • ξ
      rw [dotProduct_smul, smul_eq_mul]
      change _ ≤ σ * vecNormSq ξ
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (vecNormSq_nonneg ξ)
    · rw [trialCoeff, ite_eq_right hm]
      refine le_trans ?_ (gauged_coercive (hρ x) (by
        have := ha.coercive ξ
        rwa [one_mul] at this) (hskew x))
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (hρlow x hx')) (vecNormSq_nonneg ξ)


end IsotropicDrift.Construction

end
