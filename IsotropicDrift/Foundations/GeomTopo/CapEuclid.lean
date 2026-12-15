/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Geometry.EuclideanBall
public import PDEFoundation.Analysis.HilbertDictionary
public import IsotropicDrift.Foundations.GeomTopo.Cap

/-! # Spherical caps of native vectors are connected (Section 9)

For `d ≥ 3`, `x₀ ∈ Vec d`, `w > 0`, `ρ ≥ 0`, the cap `∂B_w(x₀) ∩ B̄_ρ(0)` (native round
sphere and closed ball) is preconnected. It is transported from `Cap` through the internal Hilbert
realization `PDE.Internal.toHilbert`.
-/

public section

open PDE Set

namespace IsotropicDrift.Foundations

variable {d : ℕ}

theorem mem_euclideanSphere_iff_norm {x₀ x : Vec d} {w : ℝ} (hw : 0 ≤ w) :
    x ∈ euclideanSphere x₀ w ↔ vecEuclideanNorm (x - x₀) = w := by
  change vecNormSq (x - x₀) = w ^ 2 ↔ Real.sqrt (vecNormSq (x - x₀)) = w
  rw [Real.sqrt_eq_iff_eq_sq (vecNormSq_nonneg _) hw]

theorem isPreconnected_euclideanSphere_inter_closedBall (hd : 3 ≤ d) (x₀ : Vec d) {w : ℝ}
    (hw : 0 < w) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsPreconnected (euclideanSphere x₀ w ∩ euclideanClosedBall (0 : Vec d) ρ) := by
  let L : Vec d ≃L[ℝ] HilbertVec d := Internal.toHilbert (d := d)
  let T : Vec d ≃ₜ HilbertVec d := L.toHomeomorph
  set c : HilbertVec d := L x₀ with hc
  have hrank : 3 ≤ Module.finrank ℝ (HilbertVec d) := by
    have : Module.finrank ℝ (Vec d) = Module.finrank ℝ (HilbertVec d) :=
      (Internal.toHilbert (d := d)).toLinearEquiv.finrank_eq
    rw [← this]
    simpa [Vec] using hd
  have hnorm : ∀ x : Vec d, ‖L x‖ = vecEuclideanNorm x := fun x => by
    rw [Vec.vecEuclideanNorm_eq_norm_toHilbertVec]; rfl
  let K : Set (HilbertVec d) := {z | ‖z - c‖ = w ∧ ‖z‖ ≤ ρ}
  have hpre : euclideanSphere x₀ w ∩ euclideanClosedBall (0 : Vec d) ρ = T ⁻¹' K := by
    ext x
    simp only [mem_inter_iff, preimage_ofPred_eq, Set.mem_ofPred_eq, K]
    rw [mem_euclideanSphere_iff_norm hw.le, mem_euclideanClosedBall_iff_vecEuclideanNorm_le hρ,
      sub_zero]
    show _ ↔ ‖L x - L x₀‖ = w ∧ ‖L x‖ ≤ ρ
    rw [← map_sub, hnorm, hnorm]
  rw [hpre, T.isPreconnected_preimage]
  -- `K` is a translate of a cap
  set τ : ℝ := (ρ ^ 2 - ‖c‖ ^ 2 - w ^ 2) / 2 with hτ
  have hK : K = (fun z' => c + z') '' {z' : HilbertVec d | ‖z'‖ = w ∧ inner ℝ c z' ≤ τ} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨z - c, ⟨h1, ?_⟩, by simp⟩
      have h3 : ‖c + (z - c)‖ ^ 2 ≤ ρ ^ 2 := by
        rw [add_sub_cancel]
        exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [norm_add_sq_real, h1] at h3
      rw [hτ]
      linarith
    · rintro ⟨z', ⟨h1, h2⟩, rfl⟩
      refine ⟨by simpa using h1, ?_⟩
      have h3 : ‖c + z'‖ ^ 2 ≤ ρ ^ 2 := by
        rw [norm_add_sq_real, h1]
        rw [hτ] at h2
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ (by norm_num)).mp h3
  rw [hK]
  exact (isPreconnected_cap hrank c hw τ).image _ (continuous_const.add continuous_id).continuousOn

end IsotropicDrift.Foundations
