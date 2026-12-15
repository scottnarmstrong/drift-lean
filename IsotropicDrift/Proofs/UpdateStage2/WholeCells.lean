/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2.WholeL2
public import IsotropicDrift.Proofs.UpdateStage2.WholePointwise
public import IsotropicDrift.Proofs.UpdateStage2.TermBound
public import IsotropicDrift.Proofs.UpdateStage2.CellSums
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The `L²` bound over a region, from the cell data (Section 11)

`whole_L2_cells` feeds `whole_L2` with the printed inputs on each cell `W = W_k` of `𝒮'`:

* `e.upd.energy`: `‖1_{V_ext} ∇u_W‖_{L²(3W/2)} ≤ C_E |p_W| |W|^{1/2}`;
* `e.upd.H` (the first clause): `‖u_W - p_W · y‖_{L̲²(W')} ≤ κ' H |p_W|`;
* `|B_{p_W}| ≤ 3.2 b_* |p_W|` on `3W/2` (`AnnularBounds.lean`);
* `|p_W| ≤ B₀` and `3W/2 ⊆ B` (so that `Σ_W |W| |p_W|² ≤ 2^d B₀² |B|`).

The conclusion is `‖G‖²_{L²(A)} ≤ 4 (e₁² + e_R²) |A| + 4 · 2^d (c₂² C_E² + 2 c₃² Γ) · 2^d B₀² |B|`,
`Γ = (7/4)^d κ'² H² + (3/2)^d (3.2 b_*)²`.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor
open scoped ENNReal

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ}

/-- **The `L²` bound of the printed square sum** over a region `A`, for abstract cells with
centres `x_k = x₀ + H k`, `k ∈ K`, and `t_k = u_k - p_k · y + B_k`. -/
theorem whole_L2_abstract (K : Finset (Fin d → ℤ)) (x₀ : Vec d) {H : ℝ} (hH : 0 < H)
    (u : (Fin d → ℤ) → Vec d → ℝ) (Du : (Fin d → ℤ) → Vec d → Vec d) (pk : (Fin d → ℤ) → Vec d)
    (Bf : (Fin d → ℤ) → Vec d → ℝ) (Vx A Bset : Set (Vec d))
    (hA : MeasurableSet A) (hAV : A ⊆ Vx) (hAfin : volume A < ⊤)
    (hBb : Bornology.IsBounded Bset) (Gf : Vec d → Vec d)
    (hfm : AEStronglyMeasurable (fun x => vecEuclideanNorm (Gf x)) (volume.restrict A))
    {e1 eR c2 c3 CE κ' b B0 : ℝ} (hCE : 0 ≤ CE) (hκ : 0 ≤ κ')
    (hpt : ∀ᵐ y ∂volume.restrict A, vecNormSq (Gf y) ≤
      4 * (e1 ^ 2 + eR ^ 2 +
        ((2 ^ d : ℕ) : ℝ) * c2 ^ 2 * ∑ k ∈ K, (cube (x₀ + H • latticePoint k) (1.5 * H)).indicator
            (fun _ => vecEuclideanNorm (Du k y) ^ 2) y +
        ((2 ^ d : ℕ) : ℝ) * c3 ^ 2 * ∑ k ∈ K, (cube (x₀ + H • latticePoint k) (1.5 * H)).indicator
            (fun _ => (u k y - vecDot (pk k) y + Bf k y) ^ 2) y))
    (hsub : ∀ k ∈ K, cube (x₀ + H • latticePoint k) (1.5 * H) ⊆ Bset)
    (hp : ∀ k ∈ K, vecEuclideanNorm (pk k) ≤ B0)
    (hEn : ∀ k ∈ K, vecLpNorm 2 (cube (x₀ + H • latticePoint k) (1.5 * H)) (vecIndicator Vx (Du k)) ≤
        ENNReal.ofReal (CE * vecEuclideanNorm (pk k) * Real.sqrt (H ^ d)))
    (hHc : ∀ k ∈ K, avgLpNorm 2 (cube (x₀ + H • latticePoint k) (7 / 4 * H))
          (fun x => |u k x - vecDot (pk k) x|) ≤
        ENNReal.ofReal (κ' * H * vecEuclideanNorm (pk k)))
    (hUm : ∀ k ∈ K, AEStronglyMeasurable (u k)
        (volume.restrict (cube (x₀ + H • latticePoint k) (7 / 4 * H))))
    (hBp : ∀ k ∈ K, ∀ y ∈ cube (x₀ + H • latticePoint k) (1.5 * H),
      |Bf k y| ≤ 3.2 * b * vecEuclideanNorm (pk k))
    (hBm : ∀ k ∈ K, AEStronglyMeasurable (Bf k)
        (volume.restrict (cube (x₀ + H • latticePoint k) (1.5 * H)))) :
    vecLpNorm 2 A Gf ≤ ENNReal.ofReal (Real.sqrt (4 * (e1 ^ 2 + eR ^ 2) * (volume A).toReal +
      4 * (2 ^ d * c2 ^ 2 * (CE ^ 2 * (2 ^ d * B0 ^ 2 * (volume Bset).toReal))) +
      4 * (2 ^ d * c3 ^ 2 * (2 * ((7 / 4 : ℝ) ^ d * κ' ^ 2 * H ^ 2 +
        (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2) * (2 ^ d * B0 ^ 2 * (volume Bset).toReal))))) := by
  have hQm : ∀ k ∈ K, MeasurableSet (cube (x₀ + H • latticePoint k) (1.5 * H)) := fun k _ =>
    (Foundations.PoincareForms.isOpen_cube _ _).measurableSet
  have hHd : 0 ≤ H ^ d := by positivity
  have hE := fun k hk => sq_integral_le_of_vecLpNorm (by
    have := vecEuclideanNorm_nonneg (pk k); positivity) (hEn k hk)
  have hF := fun k hk => cell_t_sq_bound (x₀ + H • latticePoint k) hH hκ (hUm k hk) (hHc k hk)
    (hBp k hk) (hBm k hk)
  have hsum := sum_cell_sq_le hH x₀ K hBb hsub (fun k => vecEuclideanNorm (pk k))
    (B₀ := B0) (fun k hk => by
      rw [abs_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact hp k hk)
  have h := whole_L2 K (fun k => cube (x₀ + H • latticePoint k) (1.5 * H)) hQm Du
    (fun k y => u k y - vecDot (pk k) y + Bf k y) Vx A hA hAV hAfin Gf hfm
    (e1 := e1) (eR := eR) (c2 := c2) (c3 := c3) (M := 2 ^ d)
    (fun k hk => (hE k hk).1) (fun k hk => (hF k hk).1) hpt
    (E := fun k => (CE * vecEuclideanNorm (pk k) * Real.sqrt (H ^ d)) ^ 2)
    (F := fun k => 2 * ((7 / 4 * H) ^ d * (κ' * H * vecEuclideanNorm (pk k)) ^ 2) +
        2 * ((1.5 * H) ^ d * (3.2 * b * vecEuclideanNorm (pk k)) ^ 2))
    (fun k hk => (hE k hk).2) (fun k hk => (hF k hk).2)
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  have hE2 : ∑ k ∈ K, (CE * vecEuclideanNorm (pk k) * Real.sqrt (H ^ d)) ^ 2 ≤
      CE ^ 2 * (2 ^ d * B0 ^ 2 * (volume Bset).toReal) := by
    have : ∑ k ∈ K, (CE * vecEuclideanNorm (pk k) * Real.sqrt (H ^ d)) ^ 2 =
        CE ^ 2 * ∑ k ∈ K, H ^ d * vecEuclideanNorm (pk k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hHd]
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have hF2 : ∑ k ∈ K, (2 * ((7 / 4 * H) ^ d * (κ' * H * vecEuclideanNorm (pk k)) ^ 2) +
        2 * ((1.5 * H) ^ d * (3.2 * b * vecEuclideanNorm (pk k)) ^ 2)) ≤
      2 * ((7 / 4 : ℝ) ^ d * κ' ^ 2 * H ^ 2 + (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2) *
        (2 ^ d * B0 ^ 2 * (volume Bset).toReal) := by
    have : ∑ k ∈ K, (2 * ((7 / 4 * H) ^ d * (κ' * H * vecEuclideanNorm (pk k)) ^ 2) +
        2 * ((1.5 * H) ^ d * (3.2 * b * vecEuclideanNorm (pk k)) ^ 2)) =
      2 * ((7 / 4 : ℝ) ^ d * κ' ^ 2 * H ^ 2 + (3 / 2 : ℝ) ^ d * (3.2 * b) ^ 2) *
        ∑ k ∈ K, H ^ d * vecEuclideanNorm (pk k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, mul_pow, mul_pow, mul_pow, show (1.5 : ℝ) = 3 / 2 by norm_num]
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hM : (0 : ℝ) ≤ 2 ^ d := by positivity
  have h2 := mul_le_mul_of_nonneg_left hE2 (mul_nonneg hM (sq_nonneg c2))
  have h3 := mul_le_mul_of_nonneg_left hF2 (mul_nonneg hM (sq_nonneg c3))
  push_cast
  linarith only [h2, h3]

end IsotropicDrift.UpdateStage2

end
