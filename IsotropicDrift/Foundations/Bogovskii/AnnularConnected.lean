/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AnnularSectors
import PDEFoundation.Analysis.HilbertDictionary
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Connectedness of a round annulus

In dimensions at least two the annulus is the continuous image of a
radial interval times the sphere of directions. The Hilbert carrier is
used only at the interface to the sphere connectedness theorem.
-/

public section

open Set

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem isPathConnected_unitDirections {d : ℕ} (hd : 1 < d) :
    IsPathConnected {x : Vec d | vecEuclideanNorm x = 1} := by
  let e : Vec d ≃L[ℝ] HilbertVec d := PDE.Internal.toHilbert
  have hdim : Module.finrank ℝ (HilbertVec d) = d := by
    rw [← e.toLinearEquiv.finrank_eq]
    simp [Vec]
  have hdim' : 1 < Module.finrank ℝ (HilbertVec d) := by rwa [hdim]
  have hs : IsPathConnected (Metric.sphere (0 : HilbertVec d) 1) :=
    isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank hdim') 0 zero_le_one
  have he : Set.image e.symm (Metric.sphere (0 : HilbertVec d) 1) =
      {x : Vec d | vecEuclideanNorm x = 1} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change vecEuclideanNorm y.toVec = 1
      rw [← HilbertVec.norm_eq_vecEuclideanNorm]
      simpa only [Metric.mem_sphere, dist_zero_right] using hy
    · intro hx
      refine ⟨e x, ?_, e.symm_apply_apply x⟩
      rw [Metric.mem_sphere, dist_zero_right, HilbertVec.norm_eq_vecEuclideanNorm]
      exact hx
  rw [← he]
  exact hs.image e.symm.continuous

/-- Spherical shells with a nonnegative inner radius are path connected
whenever the ambient dimension is at least two. -/
theorem isPathConnected_roundAnnulus {d : ℕ} (hd : 1 < d) (c : Vec d) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) : IsPathConnected (roundAnnulus c r R) := by
  let S : Set (Vec d) := {x | vecEuclideanNorm x = 1}
  let F (p : ℝ × Vec d) := p.1 • p.2 + c
  have hF : Continuous F := (continuous_fst.smul continuous_snd).add continuous_const
  have hs : IsPathConnected (Ioo r R ×ˢ S) :=
    ((convex_Ioo r R).isPathConnected (nonempty_Ioo.mpr hrR)).prod (isPathConnected_unitDirections hd)
  have hImage : Set.image F (Ioo r R ×ˢ S) = roundAnnulus c r R := by
    ext x
    constructor
    · rintro ⟨⟨t, n⟩, ⟨ht, hn⟩, rfl⟩
      have ht' : 0 ≤ t := hr.trans ht.1.le
      change r < vecEuclideanNorm (t • n + c - c) ∧ vecEuclideanNorm (t • n + c - c) < R
      rwa [add_sub_cancel_right, vecEuclideanNorm_smul, abs_of_nonneg ht',
        show vecEuclideanNorm n = 1 from hn, mul_one]
    · intro hx
      let q := vecEuclideanNorm (x - c)
      have hq : 0 < q := hr.trans_lt hx.1
      refine ⟨(q, q⁻¹ • (x - c)), ⟨hx, ?_⟩, ?_⟩
      · change vecEuclideanNorm (q⁻¹ • (x - c)) = 1
        rw [vecEuclideanNorm_smul, abs_of_nonneg (inv_nonneg.mpr hq.le)]
        exact inv_mul_cancel₀ hq.ne'
      · change q • (q⁻¹ • (x - c)) + c = x
        rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul, sub_add_cancel]
  rw [← hImage]
  exact hs.image hF

end IsotropicDrift.Foundations.Bogovskii
