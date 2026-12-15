/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
public import PDEFoundation.Sobolev.Ch4.Lipschitz
import IsotropicDrift.Proofs.UpdateCompetitor.Tools

/-!
# The boundary cutoff `η_∂` and the cut-off potential `η_∂ Ψ̄` (Section 11)

`η_∂` takes values in `[0,1]`, equals `1` on `B_{6S-4H}(z₀)`, vanishes outside
`B_{6S-3H}(z₀)` and is `1/H`-Lipschitz.  For a `K`-Lipschitz `g` vanishing off
`U = B_{6S}(z₀)`, `|g| ≤ K dist(·, ∂U)` on `U`, so `|g| ≤ 4KH` in the transition region
(this is `|Ψ̄| ≤ C H S^{1-d}` where `∇η_∂ ≠ 0`), and `η_∂ g` is `5K`-Lipschitz.
-/

public section

open Set Filter PDE PDE.Ch4Infra
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompetitor

variable {d : ℕ} {H S : ℝ} {z0 : Vec d}

theorem cmpEta_mem_Icc (H S : ℝ) (z0 y : Vec d) : cmpEta H S z0 y ∈ Icc (0 : ℝ) 1 :=
  cmp_ramp_mem _ _ _

/-- `η_∂ = 1` on `B̄_{6S-4H}(z₀)`. -/
theorem cmpEta_eq_one (hH : 0 < H) {y : Vec d}
    (hy : vecEuclideanNorm (y - z0) ≤ 6 * S - 4 * H) : cmpEta H S z0 y = 1 :=
  cmp_ramp_eq_one (by linarith only [hH]) hy

/-- `η_∂ = 0` outside `B_{6S-3H}(z₀)`. -/
theorem cmpEta_eq_zero (hH : 0 < H) {y : Vec d}
    (hy : 6 * S - 3 * H ≤ vecEuclideanNorm (y - z0)) : cmpEta H S z0 y = 0 :=
  cmp_ramp_eq_zero (by linarith only [hH]) hy

private theorem cmp_abs_norm_sub_le (x y : Vec d) :
    |vecEuclideanNorm (x - z0) - vecEuclideanNorm (y - z0)| ≤ vecEuclideanNorm (x - y) := by
  have h1 := vecEuclideanNorm_add_le (x - y) (y - z0)
  have h2 := vecEuclideanNorm_add_le (y - x) (x - z0)
  rw [sub_add_sub_cancel] at h1 h2
  rw [vecEuclideanNorm_sub_comm y x] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith only [h1], by linarith only [h2]⟩

/-- `|∇η_∂| ≤ 1/H`, in Lipschitz form. -/
theorem cmpEta_eucLip (hH : 0 < H) (S : ℝ) (z0 : Vec d) : EucLip H⁻¹ (cmpEta H S z0) := by
  intro x y
  refine (cmp_abs_ramp_sub_le (by linarith only [hH]) _ _).trans ?_
  rw [show 6 * S - 3 * H - (6 * S - 4 * H) = H by ring]
  exact mul_le_mul_of_nonneg_left (cmp_abs_norm_sub_le x y) (inv_nonneg.mpr hH.le)

/-- `∇η_∂ ≠ 0` only in the transition region `6S - 4H < |y - z₀| < 6S - 3H`. -/
theorem cmpEta_transition (hH : 0 < H) {y : Vec d}
    (hy : fderiv ℝ (cmpEta H S z0) y ≠ 0) :
    6 * S - 4 * H < vecEuclideanNorm (y - z0) ∧
      vecEuclideanNorm (y - z0) < 6 * S - 3 * H := by
  constructor
  · refine lt_of_not_ge fun h => hy ?_
    refine IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
    rw [cmpEta_eq_one hH h]
    exact (cmpEta_mem_Icc H S z0 x).2
  · refine lt_of_not_ge fun h => hy ?_
    refine IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
    rw [cmpEta_eq_zero hH h]
    exact (cmpEta_mem_Icc H S z0 x).1

/-- A Lipschitz function vanishing off `B_R(z₀)` is bounded by `K` times the distance to the
sphere. -/
theorem cmp_abs_le_dist_boundary (hd : 0 < d) {g : Vec d → ℝ} {K R : ℝ} (hg : EucLip K g)
    (hg0 : ∀ y ∉ eBall z0 R, g y = 0) (hR : 0 ≤ R) {y : Vec d}
    (hy : vecEuclideanNorm (y - z0) ≤ R) : |g y| ≤ K * (R - vecEuclideanNorm (y - z0)) := by
  obtain ⟨e, he, hye⟩ : ∃ e : Vec d, vecEuclideanNorm e = 1 ∧
      vecEuclideanNorm (y - z0) • e = y - z0 := by
    by_cases h0 : vecEuclideanNorm (y - z0) = 0
    · refine ⟨basisVec ⟨0, hd⟩, vecEuclideanNorm_basisVec _, ?_⟩
      rw [h0, zero_smul, vecEuclideanNorm_eq_zero_iff.mp h0]
    · refine ⟨(vecEuclideanNorm (y - z0))⁻¹ • (y - z0), ?_, ?_⟩
      · rw [vecEuclideanNorm_smul, abs_inv, abs_of_nonneg (vecEuclideanNorm_nonneg _),
          inv_mul_cancel₀ h0]
      · rw [smul_inv_smul₀ h0]
  set q := z0 + R • e with hq
  have hqz : vecEuclideanNorm (q - z0) = R := by
    rw [hq, add_sub_cancel_left, vecEuclideanNorm_smul, abs_of_nonneg hR, he, mul_one]
  have hq0 : g q = 0 := by
    refine hg0 q fun h => ?_
    have h' : vecEuclideanNorm (q - z0) < R := h
    linarith only [h', hqz]
  have hyq : vecEuclideanNorm (y - q) = R - vecEuclideanNorm (y - z0) := by
    have h : y - q = -((R - vecEuclideanNorm (y - z0)) • e) := by
      rw [sub_smul, hye, hq]
      abel
    rw [h, vecEuclideanNorm_neg, vecEuclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr hy),
      he, mul_one]
  have h := hg y q
  rwa [hq0, sub_zero, hyq] at h

/-- `|g| ≤ 4KH` outside `B_{6S-4H}(z₀)`: the bound `|Ψ̄| ≤ C H S^{1-d}` where `∇η_∂ ≠ 0`
(Section 11). -/
theorem cmp_abs_le_near_boundary (hd : 0 < d) {g : Vec d → ℝ} {K : ℝ} (hg : EucLip K g)
    (hK : 0 ≤ K) (hg0 : ∀ y ∉ eBall z0 (6 * S), g y = 0) (hH : 0 < H) (hS : 0 ≤ S)
    {y : Vec d} (hy : 6 * S - 4 * H ≤ vecEuclideanNorm (y - z0)) :
    |g y| ≤ 4 * K * H := by
  rcases le_or_gt (vecEuclideanNorm (y - z0)) (6 * S) with h | h
  · refine (cmp_abs_le_dist_boundary hd hg hg0 (by linarith only [hS]) h).trans ?_
    have h' : 6 * S - vecEuclideanNorm (y - z0) ≤ 4 * H := by linarith only [hy]
    refine (mul_le_mul_of_nonneg_left h' hK).trans_eq (by ring)
  · rw [hg0 y fun h' => lt_asymm h h', abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hK) hH.le

/-- `η_∂ g` is `5K`-Lipschitz. -/
theorem cmpEta_mul_eucLip (hd : 0 < d) {g : Vec d → ℝ} {K : ℝ} (hg : EucLip K g)
    (hK : 0 ≤ K) (hg0 : ∀ y ∉ eBall z0 (6 * S), g y = 0) (hH : 0 < H) (hS : 0 ≤ S) :
    EucLip (5 * K) (fun y => cmpEta H S z0 y * g y) := by
  -- the estimate when the second point is outside `B_{6S-4H}`
  have key : ∀ v w : Vec d, 6 * S - 4 * H ≤ vecEuclideanNorm (w - z0) →
      |cmpEta H S z0 v * g v - cmpEta H S z0 w * g w| ≤ 5 * K * vecEuclideanNorm (v - w) := by
    intro v w hw
    have hsplit : cmpEta H S z0 v * g v - cmpEta H S z0 w * g w =
        cmpEta H S z0 v * (g v - g w) + g w * (cmpEta H S z0 v - cmpEta H S z0 w) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h1 : |cmpEta H S z0 v * (g v - g w)| ≤ K * vecEuclideanNorm (v - w) := by
      rw [abs_mul, abs_of_nonneg (cmpEta_mem_Icc H S z0 v).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cmpEta_mem_Icc H S z0 v).2).trans (hg v w)
    have h2 : |g w * (cmpEta H S z0 v - cmpEta H S z0 w)| ≤
        (4 * K * H) * (H⁻¹ * vecEuclideanNorm (v - w)) := by
      rw [abs_mul]
      exact mul_le_mul (cmp_abs_le_near_boundary hd hg hK hg0 hH hS hw)
        (cmpEta_eucLip hH S z0 v w) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hK) hH.le)
    have h3 : (4 * K * H) * (H⁻¹ * vecEuclideanNorm (v - w)) =
        4 * K * vecEuclideanNorm (v - w) := by
      field_simp
    linarith only [h1, h2, h3]
  intro x y
  by_cases hy : 6 * S - 4 * H ≤ vecEuclideanNorm (y - z0)
  · exact key x y hy
  by_cases hx : 6 * S - 4 * H ≤ vecEuclideanNorm (x - z0)
  · rw [abs_sub_comm, vecEuclideanNorm_sub_comm]
    exact key y x hx
  dsimp only
  rw [cmpEta_eq_one hH (not_le.mp hx).le, cmpEta_eq_one hH (not_le.mp hy).le, one_mul, one_mul]
  exact (hg x y).trans (mul_le_mul_of_nonneg_right (by linarith only [hK])
    (vecEuclideanNorm_nonneg _))

end IsotropicDrift.UpdateCompetitor
