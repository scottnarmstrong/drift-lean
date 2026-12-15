/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.State
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Proofs.Moments3.RatioBounds
public import IsotropicDrift.Proofs.MomentsGlue.Facts
import PDEFoundation.Ambient.EllipticNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The coefficient `a_hᵗ` on `V` (Section 14)

"the coefficient `a_h^t`, bounded on `V` with symmetric part `ρ_h σ ≥ min_{V̄} ρ_h Id`". The
ellipticity (A2) holds almost everywhere, while the truncation lemma is stated with a pointwise
lower bound on `V`. `momGlue_coeff` gives a representative `aT` of `a_hᵗ` (equal a.e.) with the
pointwise bounds on `V`: where (A2) fails, `aT` is `ρ_h Id`.
-/

public section

open MeasureTheory Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

private theorem momGlue_quad_smul_one (ρ : ℝ) (ξ : Vec d) :
    vecDot ξ (matVecMul (ρ • (1 : Mat d)) ξ) = ρ * vecNormSq ξ := by
  have : matVecMul (ρ • (1 : Mat d)) ξ = ρ • ξ := by
    change (ρ • (1 : Mat d)).mulVec ξ = ρ • ξ
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [this]
  simp only [vecDot, vecNormSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem momGlue_norm_smul_one (ρ : ℝ) (ξ : Vec d) :
    vecEuclideanNorm (matVecMul (ρ • (1 : Mat d)) ξ) = |ρ| * vecEuclideanNorm ξ := by
  have : matVecMul (ρ • (1 : Mat d)) ξ = ρ • ξ := by
    change (ρ • (1 : Mat d)).mulVec ξ = ρ • ξ
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [this, vecEuclideanNorm_smul]

/-- **A representative of `a_hᵗ` with pointwise bounds on `V`.** For `a` measurable with
(A2) almost everywhere (contrast at most `3/2`), `ρ` continuous and positive, `h` continuous and
skew, and `V` with compact closure, there is `aT`, a.e. equal to `(ρ a - h)ᵗ`, with
`|aT ξ| ≤ B |ξ|` and `ρ |ξ|² ≤ ξ · sym(aT) ξ` at every point of `V`. -/
theorem momGlue_coeff {a : Vec d → Mat d} {ρ : Vec d → ℝ} {h : Vec d → Mat d} {V : Set (Vec d)}
    (hV : IsCompact (closure V)) (ha : AEStronglyMeasurable a volume)
    (hA2 : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
      vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
        vecEuclideanNorm (matVecMul (a x) ξ) ≤ 3 / 2 * vecEuclideanNorm ξ)
    (hρc : Continuous ρ) (hρp : ∀ x, 0 < ρ x) (hhc : Continuous h)
    (hsk : ∀ x, (h x).transpose = -h x) :
    ∃ aT : Vec d → Mat d,
      (∀ᵐ x ∂(volume : Measure (Vec d)), aT x = (gaugedCoeff a ρ h x).transpose) ∧
      AEStronglyMeasurable aT volume ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ V, ∀ ξ : Vec d,
        vecEuclideanNorm (matVecMul (aT x) ξ) ≤ B * vecEuclideanNorm ξ) ∧
      (∀ x ∈ V, ∀ ξ : Vec d, ρ x * vecNormSq ξ ≤ vecDot ξ (matVecMul (symmPart (aT x)) ξ)) := by
  classical
  let P : Vec d → Prop := fun x => ∀ ξ : Vec d, vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ) ∧
    vecEuclideanNorm (matVecMul (a x) ξ) ≤ 3 / 2 * vecEuclideanNorm ξ
  let aT : Vec d → Mat d := fun x => if P x then (gaugedCoeff a ρ h x).transpose else ρ x • 1
  obtain ⟨T, hT⟩ := hV.exists_bound_of_continuousOn (f := ρ) hρc.continuousOn
  obtain ⟨Mh, hMh0, hMh⟩ := momRatio_bounded_matrix hhc hV
  have hρT : ∀ x ∈ closure V, ρ x ≤ max T 0 := fun x hx =>
    ((le_abs_self (ρ x)).trans_eq (Real.norm_eq_abs _).symm).trans ((hT x hx).trans (le_max_left _ _))
  have hT0 : 0 ≤ max T 0 := le_max_right _ _
  have hPaT : ∀ x, P x → aT x = (gaugedCoeff a ρ h x).transpose := fun x hx => ite_eq_left hx
  have hnPaT : ∀ x, ¬ P x → aT x = ρ x • 1 := fun x hx => ite_eq_right hx
  refine ⟨aT, ?_, ?_, ⟨(max T 0 * (3 / 2) + Mh) + max T 0, by positivity, ?_⟩, ?_⟩
  · filter_upwards [hA2] with x hx using hPaT x hx
  · have h1 : AEStronglyMeasurable (β := Fin d → Fin d → ℝ) a volume := ha
    have h2 : Continuous (Y := Fin d → Fin d → ℝ) h := hhc
    have h3 : AEStronglyMeasurable (β := Fin d → Fin d → ℝ) (gaugedCoeff a ρ h) volume :=
      (hρc.aestronglyMeasurable.smul h1).sub h2.aestronglyMeasurable
    have h4 : Continuous (fun M : Fin d → Fin d → ℝ => fun i j => M j i) :=
      continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (continuous_apply j)
    have h5 : AEStronglyMeasurable (fun x => (gaugedCoeff a ρ h x).transpose) volume :=
      h4.comp_aestronglyMeasurable h3
    refine h5.congr ?_
    filter_upwards [hA2] with x hx using (hPaT x hx).symm
  · intro x hx ξ
    have hxc : x ∈ closure V := subset_closure hx
    by_cases hP : P x
    · rw [hPaT x hP]
      have hbd : ∀ ζ : Vec d, vecEuclideanNorm (matVecMul (gaugedCoeff a ρ h x) ζ) ≤
          (ρ x * (3 / 2) + Mh) * vecEuclideanNorm ζ := by
        intro ζ
        rw [momRatio_matVecMul_gauged, sub_eq_add_neg]
        refine (vecEuclideanNorm_add_le _ _).trans ?_
        have e1 : vecEuclideanNorm (ρ x • matVecMul (a x) ζ) ≤
            ρ x * (3 / 2 * vecEuclideanNorm ζ) := by
          rw [vecEuclideanNorm_smul, abs_of_pos (hρp x)]
          exact mul_le_mul_of_nonneg_left (hP ζ).2 (hρp x).le
        have e2 : vecEuclideanNorm (-matVecMul (h x) ζ) ≤ Mh * vecEuclideanNorm ζ := by
          rw [← neg_one_smul ℝ, vecEuclideanNorm_smul, abs_neg, abs_one, one_mul]
          exact hMh x hxc ζ
        exact (add_le_add e1 e2).trans_eq (by ring)
      have hB0 : 0 ≤ ρ x * (3 / 2) + Mh := by
        have := hρp x; positivity
      refine (momGlue_transpose_bound hB0 hbd ξ).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg _)
      have := hρT x hxc
      linarith only [this, hT0]
    · rw [hnPaT x hP, momGlue_norm_smul_one, abs_of_pos (hρp x)]
      refine mul_le_mul_of_nonneg_right ?_ (vecEuclideanNorm_nonneg _)
      have := hρT x hxc
      have h5 : 0 ≤ max T 0 * (3 / 2) + Mh := by positivity
      linarith only [this, h5]
  · intro x hx ξ
    rw [vecDot_symmPart_matVecMul]
    by_cases hP : P x
    · rw [hPaT x hP, momGlue_quad_transpose, momRatio_gauged_form a ρ (hsk x)]
      exact mul_le_mul_of_nonneg_left (hP ξ).1 (hρp x).le
    · rw [hnPaT x hP, momGlue_quad_smul_one]

end IsotropicDrift.Construction

end
