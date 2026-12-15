/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBounds.EnergyBound

/-!
# The energy of the correction `m_i` (Section 11)

`m_i ∈ H¹₀(D_i)` solves `-∇·A∇m_i = ∇·A h`, `h = k_i + ∇d̃_i`, i.e. `IsDirichletSolution` with flux
`F = A h`.  Testing with `m_i` gives `∫_{D∖Z} |∇m_i|² ≤ 16 ∫_{D∖Z} |h|²` when `h = 0` on `Z`
(here `Z = 𝒦_n`, where `k_i = 0` and `∇d̃_i = 0`) and `A` is `2c_eff`-close to `Id` off `Z`:
`ξ·Aξ ≥ ½|ξ|²`, `|Aξ| ≤ 2|ξ|`.  The print's `C(‖k_i‖₂ + ‖∇d̃_i‖₂)` is `4 ‖h‖_{L²(D∖Z)}`.
-/

public section

open MeasureTheory PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ} {B Z : Set (Vec d)} {A : Vec d → Mat d}

/-- **The energy bound for `m_i`.** -/
theorem m_step_bound (hB : IsOpen B) (hZ : MeasurableSet Z) {h : Vec d → Vec d}
    {m : Vec d → ℝ} {Dm : Vec d → Vec d}
    (hsol : IsDirichletSolution B A (fun x => matVecMul (A x) (h x)) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) m Dm)
    (hh : VecMemLp 2 B h) (hF : VecMemLp 2 B (fun x => matVecMul (A x) (h x)))
    (hnn : ∀ᵐ x ∂volume.restrict B, ∀ ξ, 0 ≤ vecDot ξ (matVecMul (A x) ξ))
    (hhalf : ∀ᵐ x ∂volume.restrict B, x ∉ Z → ∀ ξ,
      vecNormSq ξ / 2 ≤ vecDot ξ (matVecMul (A x) ξ))
    (hbd : ∀ᵐ x ∂volume.restrict B, x ∉ Z → ∀ ξ,
      vecEuclideanNorm (matVecMul (A x) ξ) ≤ 2 * vecEuclideanNorm ξ)
    (hz : ∀ᵐ x ∂volume.restrict B, x ∈ Z → h x = 0) :
    ∫ x in B \ Z, vecNormSq (Dm x) ≤ 16 * ∫ x in B \ Z, vecNormSq (h x) := by
  have hzero : ∀ᵐ x ∂volume.restrict B, x ∈ Z → matVecMul (A x) (h x) = 0 := by
    filter_upwards [hz] with x hx hxZ
    rw [hx hxZ]
    funext i
    simp [matVecMul]
  have h1 := dirichlet_energy_sq_le hB hZ hsol hF hnn hhalf hzero
  have hsq : ∀ v : Vec d, vecEuclideanNorm v ^ 2 = vecNormSq v := fun v => by
    rw [vecEuclideanNorm, Real.sq_sqrt (vecNormSq_nonneg _)]
  have hFi : IntegrableOn (fun x => vecNormSq (matVecMul (A x) (h x))) B := by
    simp only [vecNormSq_eq_sum_sq]
    exact integrable_finsetSum _ fun i _ => (hF i).integrable_sq
  have hhi : IntegrableOn (fun x => vecNormSq (h x)) B := by
    simp only [vecNormSq_eq_sum_sq]
    exact integrable_finsetSum _ fun i _ => (hh i).integrable_sq
  have h2 : ∫ x in B \ Z, vecNormSq (matVecMul (A x) (h x)) ≤
      4 * ∫ x in B \ Z, vecNormSq (h x) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hFi.mono_set Set.sdiff_subset)
      ((hhi.mono_set Set.sdiff_subset).const_mul 4) ?_
    have hae : ∀ᵐ x ∂volume.restrict (B \ Z), x ∉ Z → ∀ ξ,
        vecEuclideanNorm (matVecMul (A x) ξ) ≤ 2 * vecEuclideanNorm ξ := by
      have := ae_restrict_of_ae_restrict_of_subset (Set.sdiff_subset (s := B) (t := Z)) hbd
      exact this
    filter_upwards [hae, ae_restrict_mem (hB.measurableSet.diff hZ)] with x hx hxm
    have h3 := hx hxm.2 (h x)
    rw [← hsq, ← hsq]
    nlinarith only [pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) h3 2, vecEuclideanNorm_nonneg (h x)]
  linarith only [h1, h2]

end IsotropicDrift.UpdateStage2

end
