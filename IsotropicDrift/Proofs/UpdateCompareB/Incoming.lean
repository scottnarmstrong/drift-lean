/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Proofs.UpdateCompareB.CellTest
public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
import IsotropicDrift.Proofs.UpdateConcentration.ScaleFacts
import IsotropicDrift.Proofs.GaugeSensClose.FillFixes
import IsotropicDrift.Proofs.UpdateStage2.FrozenField
import IsotropicDrift.Proofs.UpdateCompareB.MassData
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The cell test and the `L²` bound from `e.upd.incoming` (Section 11)

For the run of `d.update` with the incoming bound on the cubes `Q_s(y) ⊆ Q_{R'}`,

* `cmpb_cell_test_of_incoming`: a cell centre `x_W ∈ ℤ^d` in `B_{6S}(z_c)` passes the cell test with
  the constant `C_0 = 7^d` of `IsCellMass`;
* `cmpb_substep_scales`: `s_ν = 3^a`, `s_{ν+1} = 3^b = m s_ν` with `m = l_ν` a natural number.

The cubes of the tiling lie in `Q_{R'}` because `R' ≥ R_ν + 19 S`, the centre `z_c` is within
sup-distance `R_ν/2 + 2.7 S` of `z` (Section 11) and `7 s ≤ S`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCompareB

variable {d : ℕ}

/-- The substep scales are powers of three, and `l_ν = m` is a natural number. -/
theorem cmpb_substep_scales (p : ConstructionParams d) (n ν : ℕ) :
    ∃ a b : ℕ, a ≤ b ∧ substepScale p n ν = (3 : ℝ) ^ a ∧ substepScale p n (ν + 1) = (3 : ℝ) ^ b ∧
      substepRatio p n ν = (3 : ℝ) ^ (b - a) := by
  set Δ := p.S.m (n + 1) - p.S.m n with hΔ
  have hmono : ν * Δ / nSub d ≤ (ν + 1) * Δ / nSub d :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
  refine ⟨p.S.m n + ν * Δ / nSub d, p.S.m n + (ν + 1) * Δ / nSub d, by omega, ?_, ?_, ?_⟩
  · unfold substepScale
    rw [← hΔ, pow_add]
    rfl
  · unfold substepScale
    rw [← hΔ, pow_add]
    rfl
  · have h1 : substepScale p n ν = (3 : ℝ) ^ (p.S.m n + ν * Δ / nSub d) := by
      unfold substepScale
      rw [← hΔ, pow_add]
      rfl
    have h2 : substepScale p n (ν + 1) = (3 : ℝ) ^ (p.S.m n + (ν + 1) * Δ / nSub d) := by
      unfold substepScale
      rw [← hΔ, pow_add]
      rfl
    unfold substepRatio
    rw [h1, h2, pow_sub₀ _ (by norm_num) (by omega), div_eq_mul_inv]

/-- A cube inside a cube. -/
theorem cmpb_cube_subset_cube {y y' : Vec d} {a b : ℝ} (h : ∀ i, |y i - y' i| + a / 2 ≤ b / 2) :
    cube y a ⊆ cube y' b := by
  intro t ht i _
  have h1 := ht i (mem_univ i)
  have h2 := h i
  have h3 := abs_le.mp (show |y i - y' i| ≤ b / 2 - a / 2 by linarith only [h2])
  simp only [mem_Ioo] at h1 ⊢
  constructor <;> linarith only [h1.1, h1.2, h3.1, h3.2]

/-- `L^q` on every cube from `L^q` on compact sets. -/
theorem cmpb_vecMemLp_cube {q : ℝ≥0∞} {f : Vec d → Vec d}
    (hf : ∀ K : Set (Vec d), IsCompact K → VecMemLp q K f) (c : Vec d) (R : ℝ) :
    VecMemLp q (cube c R) f := fun i =>
  ((hf _ (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube c R).isBoundedDomain.isBounded.isCompact_closure) i).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)

/-- `L²` on every cube from `L^{2d}` on compact sets (the hypothesis `f_ν ∈ L^{2d}_loc` of
`IsUpdateData`). -/
theorem cmpb_vecMemLp_two_cube (hd : 1 ≤ d) {f : Vec d → Vec d}
    (hf : ∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K f) (c : Vec d) (R : ℝ) :
    VecMemLp 2 (cube c R) f :=
  vecMemLp_mono_exponent
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube c R).isBoundedDomain.isBounded.measure_lt_top.ne
    (by exact_mod_cast (by omega : 2 ≤ 2 * d)) (cmpb_vecMemLp_cube hf c R)

/-- **The cell test from `e.upd.incoming`** (Section 11): a cell centre `x_W = xi ∈ ℤ^d`, in
`B_{6S}(z_c)` with `z_c` within sup-distance `R_ν/2 + 2.7 S` of `z` and `R' ≥ R_ν + 19 S`, passes
the cell test of `IsCellMass`, with `C_0 = 7^d`, if `s ‖f‖_{L̲^{2d}(Q)} ≤ d_ν` on the cubes of side
`s` in `Q_{R'}` and `7 s ≤ S`. -/
theorem cmpb_cell_test_of_incoming (hd : 0 < d) (p : ConstructionParams d) (n ν : ℕ)
    (z zc xi : Fin d → ℤ) (R' : ℝ) {f : Vec d → Vec d}
    (hR : workSide p n ν + 19 * substepScale p n (ν + 1) ≤ R')
    (hzc : ∀ i, |(zc i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 2.7 * substepScale p n (ν + 1))
    (hxW : latticePoint xi ∈ eBall (latticePoint zc) (6 * substepScale p n (ν + 1)))
    (h7 : 7 * substepScale p n ν ≤ substepScale p n (ν + 1))
    (hf : ∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K f)
    (hinc : ∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z) R' →
      ENNReal.ofReal (substepScale p n ν) *
          vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) f ≤
        ENNReal.ofReal (substepD p n ν)) :
    ENNReal.ofReal (substepScale p n ν) *
        vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint xi) (3 * substepScale p n ν)) f ≤
      ENNReal.ofReal (7 ^ d * substepD p n ν) := by
  obtain ⟨a, b, hab, hsa, hSb, -⟩ := cmpb_substep_scales p n ν
  have hD := (UpdateConcentration.substepD_pos p n ν).le
  have hs0 := UpdateConcentration.substepScale_pos p n ν
  rw [hsa]
  rw [hsa] at hinc h7 hs0
  refine cmpb_cell_test_of_tiles hd xi a hD (cmpb_vecMemLp_cube hf _ _) fun j => ?_
  refine hinc _ (cmpb_cube_subset_cube fun i => ?_)
  have h1 : |latticePoint (DriftLimit.tileCenter xi a 3 j) i - latticePoint xi i| ≤
      3 * (3 : ℝ) ^ a := by
    have hj : ((j i : ℕ) : ℝ) ≤ 6 := by
      have := (j i).isLt
      exact_mod_cast Nat.lt_succ_iff.mp this
    simp only [latticePoint, DriftLimit.tileCenter, Int.cast_add, Int.cast_mul, Int.cast_sub,
      Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Nat.cast_ofNat, add_sub_cancel_left]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ a)]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by positivity)
    · have : (0 : ℝ) ≤ ((j i : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith only [this]
    · linarith only [hj]
  have h2 : |latticePoint xi i - latticePoint zc i| < 6 * substepScale p n (ν + 1) :=
    ((norm_le_pi_norm (latticePoint xi - latticePoint zc) i).trans
      (norm_le_vecEuclideanNorm _)).trans_lt hxW
  have h3 := hzc i
  have h4 : |latticePoint (DriftLimit.tileCenter xi a 3 j) i - latticePoint z i| ≤
      |latticePoint (DriftLimit.tileCenter xi a 3 j) i - latticePoint xi i| +
        |latticePoint xi i - latticePoint zc i| + |(zc i : ℝ) - (z i : ℝ)| := by
    have := abs_sub_le (latticePoint (DriftLimit.tileCenter xi a 3 j) i) (latticePoint xi i)
      (latticePoint z i)
    have h5 := abs_sub_le (latticePoint xi i) (latticePoint zc i) (latticePoint z i)
    simp only [latticePoint] at this h5 ⊢
    linarith only [this, h5]
  linarith only [h1, h2.le, h3, h4, hR, h7, hs0]

/-- The centre of a cell is an integer point (`H = 3^{m_{n-1}}`). -/
theorem cmpb_cellCenter_lattice (p : ConstructionParams d) (n : ℕ) (z k : Fin d → ℤ) :
    ∃ xi : Fin d → ℤ, latticePoint xi = cellCenter p n z k :=
  ⟨fun i => z i + ((3 : ℤ) ^ p.S.mShifted (n + 1)) * k i, by
    funext i
    simp [latticePoint, cellCenter, ConstructionParams.rShifted]⟩

/-- The centre `z_c` is within sup-distance `R_ν/2 + 2.7 S` of `z` when `z₀ ∈ z + (R_ν + 1.2 S) □₀`
and `|z_c - z₀| ≤ 2.1 S` (Section 11, the centres of `overlap_dual_bound`). -/
theorem cmpb_zc_sup_bound {z z0 zc : Fin d → ℤ} {R S : ℝ}
    (h1 : latticePoint z0 ∈ cube (latticePoint z) (R + 1.2 * S))
    (h2 : vecEuclideanNorm (latticePoint zc - latticePoint z0) ≤ 2.1 * S) (i : Fin d) :
    |(zc i : ℝ) - (z i : ℝ)| ≤ R / 2 + 2.7 * S := by
  have h3 := h1 i (mem_univ i)
  simp only [mem_Ioo, latticePoint] at h3
  have h4 : |(zc i : ℝ) - (z0 i : ℝ)| ≤ 2.1 * S :=
    ((norm_le_pi_norm (latticePoint zc - latticePoint z0) i).trans
      (norm_le_vecEuclideanNorm _)).trans h2
  have h5 := abs_le.mp h4
  rw [abs_le]
  constructor <;> linarith only [h3.1, h3.2, h5.1, h5.2]

/-- **The cell test for the cells of `𝒮'`** (Section 11): every cell of `cmpCells` passes the
cell test of `IsCellMass`, with `C_0 = 7^d`, under `e.upd.incoming`. -/
theorem cmpb_cell_test_cmpCells (hd : 0 < d) (p : ConstructionParams d) (n ν : ℕ)
    (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (R' : ℝ) {f : Vec d → Vec d}
    {k : Fin d → ℤ} (hk : k ∈ UpdateCompetitor.cmpCells p n ν z z0 Pm)
    (hR : workSide p n ν + 19 * substepScale p n (ν + 1) ≤ R')
    (hzc : ∀ i, |(z0 i : ℝ) - (z i : ℝ)| ≤ workSide p n ν / 2 + 2.7 * substepScale p n (ν + 1))
    (h7 : 7 * substepScale p n ν ≤ substepScale p n (ν + 1))
    (hf : ∀ K : Set (Vec d), IsCompact K → VecMemLp (2 * d : ℕ) K f)
    (hinc : ∀ y : Vec d, cube y (substepScale p n ν) ⊆ cube (latticePoint z) R' →
      ENNReal.ofReal (substepScale p n ν) *
          vecAvgLpNorm (2 * d : ℕ) (cube y (substepScale p n ν)) f ≤
        ENNReal.ofReal (substepD p n ν)) :
    ENNReal.ofReal (substepScale p n ν) *
        vecAvgLpNorm (2 * d : ℕ) (eBall (cellCenter p n z k) (3 * substepScale p n ν)) f ≤
      ENNReal.ofReal (7 ^ d * substepD p n ν) := by
  obtain ⟨xi, hxi⟩ := cmpb_cellCenter_lattice p n z k
  have hH : 0 < p.rShifted (n + 1) := by
    unfold ConstructionParams.rShifted
    positivity
  have hmem : cellCenter p n z k ∈ eBall (latticePoint z0) (6 * substepScale p n (ν + 1)) :=
    UpdateStage2.cube_cmpCells_subset p n ν z z0 Pm hk
      (cmpb_mem_cube_self _ (by linarith only [hH]))
  rw [← hxi] at hmem ⊢
  exact cmpb_cell_test_of_incoming hd p n ν z z0 xi R' hR hzc hmem h7 hf hinc

end IsotropicDrift.UpdateCompareB

end
