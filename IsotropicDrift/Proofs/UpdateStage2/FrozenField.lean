/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2.Defs
import IsotropicDrift.Proofs.UpdateCompetitor.Bounds
import IsotropicDrift.Proofs.UpdateCompetitor.Indices
import IsotropicDrift.Proofs.UpdateCompetitor.Remainder
import IsotropicDrift.Proofs.UpdateCompetitor.Tools

/-!
# The frozen field on a cell (Section 11, first term)

On `U ∖ Σ_H` one has `Σ_W π_W = 1`, so `F - Σ_W π_W p_W = Σ_W π_W (F - p_W)` and, with the Hölder
bound of the test pair and the cells `3W/2 ⊆ U` of `𝒮'`, `|F(y) - p_W| ≤ L (√d · 1.5 H)^{1/2}` on
`3W/2`.  This gives `|F - Σ_W π_W p_W| ≤ 2^d C_π L (1.5 √d H)^{1/2}` (the factor
`(H/S)^{1/2}` of Section 11).
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ}

/-- The cube of side `1.5 H` about the centre of a cell of `𝒮'` lies in `U = B_{6S}(z₀)`. -/
theorem cube_cmpCells_subset (p : ConstructionParams d) (n ν : ℕ) (z z0 : Fin d → ℤ)
    (Pm : Set (Vec d)) {k : Fin d → ℤ} (hk : k ∈ cmpCells p n ν z z0 Pm) :
    cube (cellCenter p n z k) (2 * p.rShifted (n + 1)) ⊆
      eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) := by
  intro y hy
  have h := hk.1 hy
  have hH : 0 < p.rShifted (n + 1) := by
    unfold ConstructionParams.rShifted
    positivity
  change vecEuclideanNorm (y - latticePoint z0) < _ at h ⊢
  linarith only [h, hH]

/-- `|F(y) - p_W| ≤ L (1.5 √d H)^{1/2}` for `y ∈ 3W/2`, `3W/2 ⊆ U`, `F` Hölder-`1/2` on `U`. -/
theorem frozen_field_near {U : Set (Vec d)} {F : Vec d → Vec d} {B L : ℝ} (hL : 0 ≤ L)
    (hB : ∀ y ∈ U, vecEuclideanNorm (F y) ≤ B)
    (hHol : ∀ y ∈ U, ∀ y' ∈ U, vecEuclideanNorm (F y - F y') ≤
      L * Real.sqrt (vecEuclideanNorm (y - y')))
    {H : ℝ} (hH : 0 < H) {xW : Vec d} (hQ : cube xW (1.5 * H) ⊆ U) {y : Vec d}
    (hy : y ∈ cube xW (1.5 * H)) :
    vecEuclideanNorm (F y - cmpSlope H F xW) ≤ L * Real.sqrt (Real.sqrt d * (1.5 * H)) := by
  rw [vecEuclideanNorm_sub_comm]
  refine cmp_slope_near (cmp_continuousOn_of_sqrt hHol) hB hH hQ (a := F y) (fun x hx => ?_)
  have h1 := cmp_norm_sub_le_of_mem_cube hy hx (by linarith only [hH])
  have h2 : vecEuclideanNorm (x - y) ≤ Real.sqrt d * (1.5 * H) := by
    refine h1.trans_eq ?_
    ring
  have h3 := hHol x (hQ hx) y (hQ hy)
  refine h3.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) hL)

/-- **The first term of Section 11**: on `U ∖ Σ_H`,
`|F - Σ_{W ∈ 𝒮'} π_W p_W| ≤ 2^d C_π L (1.5 √d H)^{1/2}`. -/
theorem frozen_field_bound (hd : 0 < d) {π : Vec d → ℝ} (hπ : PartitionSpec π) {Cπ : ℝ}
    (hCπ : ∀ x, |π x| ≤ Cπ) (p : ConstructionParams d) (n ν : ℕ) (z z0 : Fin d → ℤ)
    (Pm : Set (Vec d)) {F : Vec d → Vec d} {B L : ℝ} (hL : 0 ≤ L)
    (hB : ∀ y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
      vecEuclideanNorm (F y) ≤ B)
    (hHol : ∀ y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
      ∀ y' ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)),
      vecEuclideanNorm (F y - F y') ≤ L * Real.sqrt (vecEuclideanNorm (y - y')))
    {y : Vec d} (hyU : y ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)))
    (hy : y ∉ cmpSigmaH (eBall (latticePoint z0) (6 * substepScale p n (ν + 1))) Pm
      (p.rShifted (n + 1))) :
    vecEuclideanNorm (F y - ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
        cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
          cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ≤
      2 ^ d * Cπ * (L * Real.sqrt (Real.sqrt d * (1.5 * p.rShifted (n + 1)))) := by
  classical
  have hH : 0 < p.rShifted (n + 1) := by
    unfold ConstructionParams.rShifted
    positivity
  have hfin := finite_cmpCells p n ν z z0 Pm
  have h1 := finsum_cmpCells_eq_one hd hπ p n ν z z0 Pm hyU hy
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h1 ⊢
  have heq : F y - ∑ k ∈ hfin.toFinset, cmpCellWeight π (p.rShifted (n + 1))
        (cellCenter p n z k) y • cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k) =
      ∑ k ∈ hfin.toFinset, cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
        (F y - cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
  rw [heq]
  refine cmp_norm_weighted_sum_le _ _ _ (mul_nonneg hL (Real.sqrt_nonneg _))
    (sum_abs_cmpCellWeight_le hπ hH hCπ (latticePoint z) y _) fun k hk hne => ?_
  have hk' := (hfin.mem_toFinset).mp hk
  have hyk : y ∈ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) := by
    have h := cmp_mem_cube.mp (mem_cube_of_cmpCellWeight_ne_zero hπ hH hne)
    exact cmp_mem_cube.mpr fun i => (h i).trans_le (by linarith only [hH])
  have hQ : cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) ⊆
      eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) := by
    intro w hw
    refine cube_cmpCells_subset p n ν z z0 Pm hk' (cmp_mem_cube.mpr fun i => ?_)
    exact (cmp_mem_cube.mp hw i).trans_le (by linarith only [hH])
  exact frozen_field_near hL hB hHol hH hQ hyk

end IsotropicDrift.UpdateStage2

end
