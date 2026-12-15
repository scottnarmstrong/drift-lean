/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel
import IsotropicDrift.Proofs.UpdateLinear.CoeffBound

/-!
# The initial residual `f_0 ∈ L^{2d}_loc`

`f_0 = 1_{ℝ^d ∖ (𝒫_n^- ∪ ⋃𝒟_n)} e_n` (Section 11). The residual `e_n = aᵗ∇ρ_n + ρ_n b_{m_n} - ∇·h_n`
of a state with continuous representatives `(ρ_n, h_n)` of `W^{1,2d}_loc` regularity is in
`L^{2d}_loc` on the realization space, and so is its restriction to any measurable set.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The residual `e_n` is in `L^{2d}` on compact sets. -/
theorem residual_vecMemLp {Λ : ℝ} (hΛ : 1 ≤ Λ) {ω : Realization d}
    (hω : InRealizationSpace Λ ω) {st : State d} (hrep : st.fields.IsRepresentative) (m : ℕ)
    {K : Set (Vec d)} (hK : IsCompact K) : VecMemLp (2 * d : ℕ) K (st.residual ω m) := by
  intro j
  have hKb := hK.isBounded
  have hdρ := (hrep.2.2.2.2 K hKb).1
  have hdh := (hrep.2.2.2.2 K hKb).2
  have hb := hω.2.2 m K hK j
  have hamp : ∀ k j', AEStronglyMeasurable (fun x => ω.a x k j') (volume.restrict K) := fun k j' =>
    ((continuous_apply j').comp_aestronglyMeasurable
      ((continuous_apply k).comp_aestronglyMeasurable hω.1)).mono_measure Measure.restrict_le_self
  have hell : ∀ᵐ x ∂(volume.restrict K), ∀ k j', |ω.a x k j'| ≤ Λ := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hω.2.1] with x hx k j'
    exact abs_entry_le_of_isElliptic
      ⟨zero_lt_one, hΛ, fun ξ => by rw [one_mul]; exact (hx ξ).1, fun ξ => (hx ξ).2⟩ k j'
  obtain ⟨Mρ, hMρ⟩ := hK.exists_bound_of_continuousOn hrep.1.continuousOn
  have h1 : MemLp (fun x => matVecMul (ω.a x).transpose (st.fields.drho x) j) (2 * d : ℕ)
      (volume.restrict K) := by
    have : (fun x => matVecMul (ω.a x).transpose (st.fields.drho x) j) =
        fun x => ∑ k, ω.a x k j * st.fields.drho x k := by
      funext x; simp [matVecMul_apply, Matrix.transpose_apply]
    rw [this]
    refine memLp_finsetSum _ fun k _ => ?_
    refine (hdρ k).of_le_mul (c := Λ) ((hamp k j).mul (hdρ k).aestronglyMeasurable) ?_
    filter_upwards [hell] with x hx
    rw [norm_mul, Real.norm_eq_abs (ω.a x k j)]
    exact mul_le_mul_of_nonneg_right (hx k j) (norm_nonneg _)
  have h2 : MemLp (fun x => st.fields.rho x * ω.b m x j) (2 * d : ℕ) (volume.restrict K) := by
    refine hb.of_le_mul (c := |Mρ|) (hrep.1.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self |>.mul hb.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem hK.measurableSet fun x hx => ?_
    rw [norm_mul, Real.norm_eq_abs (st.fields.rho x)]
    have := hMρ x hx
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_right (this.trans (le_abs_self _)) (norm_nonneg _)
  have h3 : MemLp (fun x => ∑ i, st.fields.dh i j x i) (2 * d : ℕ) (volume.restrict K) :=
    memLp_finsetSum _ fun i _ => hdh i j i
  have := (h1.add h2).sub h3
  exact this

/-- Restricting a vector field of `L^q(K)` to a measurable set keeps it in `L^q(K)`. -/
theorem vecIndicator_vecMemLp {q : ℝ≥0∞} {K U : Set (Vec d)} (hU : MeasurableSet U)
    {F : Vec d → Vec d} (hF : VecMemLp q K F) : VecMemLp q K (vecIndicator U F) := by
  intro j
  have : (fun x => vecIndicator U F x j) = U.indicator (fun x => F x j) := by
    funext x
    by_cases hx : x ∈ U <;> simp [vecIndicator, hx]
  rw [this]
  refine (hF j).of_le_mul (c := 1) ((hF j).aestronglyMeasurable.indicator hU) ?_
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ U <;> simp [hx]

/-- **`f_0 ∈ L^{2d}_loc`** (Section 11). -/
theorem initial_vecMemLp {Λ : ℝ} (hΛ : 1 ≤ Λ) {ω : Realization d}
    (hω : InRealizationSpace Λ ω) {st : State d} (hrep : st.fields.IsRepresentative) (m : ℕ)
    {U : Set (Vec d)} (hU : MeasurableSet U) {K : Set (Vec d)} (hK : IsCompact K) :
    VecMemLp (2 * d : ℕ) K (vecIndicator U (st.residual ω m)) :=
  vecIndicator_vecMemLp hU (residual_vecMemLp hΛ hω hrep m hK)

end IsotropicDrift.Construction

end
