/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2.Decomp
public import IsotropicDrift.Proofs.UpdateStage2.CellSquares
public import IsotropicDrift.Proofs.UpdateCompetitor.Indices
import IsotropicDrift.Proofs.UpdateConcentration.CellGeometry
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# The pointwise bound of `∇d_i + k_i` on a whole component (Section 11)

At a point `y` of a whole component, with `x` a point of the same component:
`|Ṽ + ∇Ψ⁰ - ∇h_x|² ≤ 4 (e₁² + e₄² + |T₂|² + |T₃|²)` where `e₁` bounds `F - Σ_W π_W p_W`, `e₄`
bounds the remainder `ℛ₀`, and the two cell sums `T₂ = Σ_W (π_W(y) - π_W(x)) ∇u_W`,
`T₃ = Σ_W t_W ∇π_W` satisfy the Cauchy–Schwarz bounds of `CellSquares.lean` with at most `2^d`
active cells.
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ}

/-- Four-term inequality `|a + b + c + e|² ≤ 4 (|a|² + |b|² + |c|² + |e|²)`. -/
theorem vecNormSq_add4_le (a b c e : Vec d) :
    vecNormSq (a + b + c + e) ≤ 4 * (vecNormSq a + vecNormSq b + vecNormSq c + vecNormSq e) := by
  have hn : ∀ v : Vec d, vecNormSq v = vecEuclideanNorm v ^ 2 := fun v => by
    rw [vecEuclideanNorm, Real.sq_sqrt (vecNormSq_nonneg _)]
  have h1 : vecEuclideanNorm (a + b + c + e) ≤
      vecEuclideanNorm a + vecEuclideanNorm b + vecEuclideanNorm c + vecEuclideanNorm e := by
    refine (vecEuclideanNorm_add_le _ _).trans ?_
    refine add_le_add ((vecEuclideanNorm_add_le _ _).trans ?_) le_rfl
    exact add_le_add (vecEuclideanNorm_add_le _ _) le_rfl
  have h2 := pow_le_pow_left₀ (vecEuclideanNorm_nonneg _) h1 2
  rw [hn, hn, hn, hn, hn]
  refine h2.trans ?_
  nlinarith only [sq_nonneg (vecEuclideanNorm a - vecEuclideanNorm b),
    sq_nonneg (vecEuclideanNorm a - vecEuclideanNorm c),
    sq_nonneg (vecEuclideanNorm a - vecEuclideanNorm e),
    sq_nonneg (vecEuclideanNorm b - vecEuclideanNorm c),
    sq_nonneg (vecEuclideanNorm b - vecEuclideanNorm e),
    sq_nonneg (vecEuclideanNorm c - vecEuclideanNorm e)]

open scoped Classical in
/-- At most `2^d` of the cubes `3W/2` contain a given point. -/
theorem card_cells_cube_le (p : ConstructionParams d) (n : ℕ) (z : Fin d → ℤ)
    (K : Finset (Fin d → ℤ)) (y : Vec d) :
    (K.filter fun k => y ∈ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).card ≤ 2 ^ d := by
  have hH : 0 < p.rShifted (n + 1) := by
    unfold ConstructionParams.rShifted
    positivity
  exact UpdateConcentration.card_filter_mem_cube_le hH (latticePoint z) y K

open scoped Classical in
/-- **The pointwise bound of Section 11** on a whole component: with `K` the (finite) set of cells,
`Q_k = 3W_k/2`, `θ_k = |∇u_k|`, `τ_k = t_k`. -/
theorem whole_pointwise (p : ConstructionParams d) (st : State d) (π : Vec d → ℝ) (n ν : ℕ)
    (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (F V DΨ0 : Vec d → Vec d)
    (dlam : Label d → Vec d → Vec d) (S : ℝ) (u : (Fin d → ℤ) → Vec d → ℝ)
    (Du : (Fin d → ℤ) → Vec d → Vec d) (x y : Vec d) {e1 eR c2 c3 : ℝ}
    (hT1 : vecEuclideanNorm (F y - ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
        cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
          cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ≤ e1)
    (hR : vecEuclideanNorm (cmpVtilde p st dlam S z0 V y + DΨ0 y - F y -
      cmpCellSum p st π n ν z z0 Pm F u Du y) ≤ eR)
    (hw2 : ∀ k ∈ cmpCells p n ν z z0 Pm,
      |cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y -
        cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x| ≤ c2)
    (hq2 : ∀ k ∈ cmpCells p n ν z z0 Pm,
      cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y ≠
        cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x →
      y ∈ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))
    (hg3 : ∀ k ∈ cmpCells p n ν z z0 Pm,
      vecEuclideanNorm (classicalGradient
        (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k)) y) ≤ c3)
    (hq3 : ∀ k ∈ cmpCells p n ν z z0 Pm,
      y ∉ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) →
      classicalGradient (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k)) y = 0) :
    vecNormSq (cmpVtilde p st dlam S z0 V y + DΨ0 y - s2DH p π n ν z z0 Pm Du x y) ≤
      4 * (e1 ^ 2 + eR ^ 2 +
        2 ^ d * c2 ^ 2 * ∑ k ∈ (finite_cmpCells p n ν z z0 Pm).toFinset,
          (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).indicator
            (fun _ => vecEuclideanNorm (Du k y) ^ 2) y +
        2 ^ d * c3 ^ 2 * ∑ k ∈ (finite_cmpCells p n ν z z0 Pm).toFinset,
          (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).indicator
            (fun _ => cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y ^ 2)
            y) := by
  have hfin := finite_cmpCells p n ν z z0 Pm
  rw [s2_decomp p st π n ν z z0 Pm V F DΨ0 dlam S u Du x y]
  have hKm : ∀ k, k ∈ hfin.toFinset ↔ k ∈ cmpCells p n ν z z0 Pm := fun k => hfin.mem_toFinset
  simp only [finsum_mem_eq_finite_toFinset_sum _ hfin] at hT1 ⊢
  set H := p.rShifted (n + 1) with hH
  have hcount : (hfin.toFinset.filter fun k => y ∈ cube (cellCenter p n z k) (1.5 * H)).card ≤
      2 ^ d := card_cells_cube_le p n z hfin.toFinset y
  have hsq : ∀ (v : Vec d) (e : ℝ), vecEuclideanNorm v ≤ e → vecNormSq v ≤ e ^ 2 := by
    intro v e hv
    rw [vecEuclideanNorm] at hv
    have h0 : 0 ≤ e := (Real.sqrt_nonneg _).trans hv
    calc vecNormSq v = Real.sqrt (vecNormSq v) ^ 2 := (Real.sq_sqrt (vecNormSq_nonneg _)).symm
      _ ≤ e ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
  have h2 := cell_sq_pointwise hfin.toFinset (fun k => cube (cellCenter p n z k) (1.5 * H))
    (fun k => (cmpCellWeight π H (cellCenter p n z k) y -
      cmpCellWeight π H (cellCenter p n z k) x) • Du k y) (fun k => vecEuclideanNorm (Du k y))
    (c := c2) (M := 2 ^ d) (y := y) hcount
    (fun k hk hkQ => by
      have : cmpCellWeight π H (cellCenter p n z k) y - cmpCellWeight π H (cellCenter p n z k) x
          = 0 := by
        by_contra hne
        exact hkQ (hq2 k ((hKm k).mp hk) (sub_ne_zero.mp hne))
      rw [this, zero_smul])
    (fun k hk => by
      rw [vecEuclideanNorm_smul, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hw2 k ((hKm k).mp hk)) (vecEuclideanNorm_nonneg _) |>.trans_eq
        (by rw [mul_comm]))
  have h3 := cell_sq_pointwise hfin.toFinset (fun k => cube (cellCenter p n z k) (1.5 * H))
    (fun k => cmpT p st (u k) (cmpSlope H F (cellCenter p n z k)) y •
      classicalGradient (cmpCellWeight π H (cellCenter p n z k)) y)
    (fun k => cmpT p st (u k) (cmpSlope H F (cellCenter p n z k)) y)
    (c := c3) (M := 2 ^ d) (y := y) hcount
    (fun k hk hkQ => by rw [hq3 k ((hKm k).mp hk) hkQ, smul_zero])
    (fun k hk => by
      rw [vecEuclideanNorm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg3 k ((hKm k).mp hk)) (abs_nonneg _))
  refine (vecNormSq_add4_le _ _ _ _).trans ?_
  have h1 := hsq _ _ hT1
  have h4 := hsq _ _ hR
  push_cast at h2 h3
  linarith only [h1, h2, h3, h4]

open scoped Classical in
/-- **The pointwise bound on a component meeting `Σ_H`** (Section 11): there
`∇d_i + k_i = Ṽ + ∇Ψ⁰ = (F - Σ_W π_W p_W) + Σ_W π_W ∇u_W + Σ_W t_W ∇π_W + ℛ₀`, and the same
Cauchy–Schwarz bounds hold with the weights `|π_W| ≤ c₂` in place of the differences. -/
theorem strip_pointwise (p : ConstructionParams d) (st : State d) (π : Vec d → ℝ) (n ν : ℕ)
    (z z0 : Fin d → ℤ) (Pm : Set (Vec d)) (F V DΨ0 : Vec d → Vec d)
    (dlam : Label d → Vec d → Vec d) (S : ℝ) (u : (Fin d → ℤ) → Vec d → ℝ)
    (Du : (Fin d → ℤ) → Vec d → Vec d) (y : Vec d) {e1 eR c2 c3 : ℝ}
    (hT1 : vecEuclideanNorm (F y - ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
        cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
          cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) ≤ e1)
    (hR : vecEuclideanNorm (cmpVtilde p st dlam S z0 V y + DΨ0 y - F y -
      cmpCellSum p st π n ν z z0 Pm F u Du y) ≤ eR)
    (hw2 : ∀ k ∈ cmpCells p n ν z z0 Pm,
      |cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y| ≤ c2)
    (hq2 : ∀ k ∈ cmpCells p n ν z z0 Pm,
      cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y ≠ 0 →
      y ∈ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))
    (hg3 : ∀ k ∈ cmpCells p n ν z z0 Pm,
      vecEuclideanNorm (classicalGradient
        (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k)) y) ≤ c3)
    (hq3 : ∀ k ∈ cmpCells p n ν z z0 Pm,
      y ∉ cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)) →
      classicalGradient (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k)) y = 0) :
    vecNormSq (cmpVtilde p st dlam S z0 V y + DΨ0 y) ≤
      4 * (e1 ^ 2 + eR ^ 2 +
        2 ^ d * c2 ^ 2 * ∑ k ∈ (finite_cmpCells p n ν z z0 Pm).toFinset,
          (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).indicator
            (fun _ => vecEuclideanNorm (Du k y) ^ 2) y +
        2 ^ d * c3 ^ 2 * ∑ k ∈ (finite_cmpCells p n ν z z0 Pm).toFinset,
          (cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1))).indicator
            (fun _ => cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y ^ 2)
            y) := by
  have hfin := finite_cmpCells p n ν z z0 Pm
  have hid : cmpVtilde p st dlam S z0 V y + DΨ0 y =
      (F y - ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
          cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y •
            cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) +
        (∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
          cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y • Du k y) +
        (∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
          cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y •
            classicalGradient (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k)) y) +
        (cmpVtilde p st dlam S z0 V y + DΨ0 y - F y -
          cmpCellSum p st π n ν z z0 Pm F u Du y) := by
    unfold cmpCellSum
    simp only [finsum_mem_eq_finite_toFinset_sum _ hfin, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel
  rw [hid]
  simp only [finsum_mem_eq_finite_toFinset_sum _ hfin] at hT1 ⊢
  have hsq : ∀ (v : Vec d) (e : ℝ), vecEuclideanNorm v ≤ e → vecNormSq v ≤ e ^ 2 := by
    intro v e hv
    rw [vecEuclideanNorm] at hv
    calc vecNormSq v = Real.sqrt (vecNormSq v) ^ 2 := (Real.sq_sqrt (vecNormSq_nonneg _)).symm
      _ ≤ e ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
  have hcount : (hfin.toFinset.filter fun k => y ∈ cube (cellCenter p n z k)
      (1.5 * p.rShifted (n + 1))).card ≤ 2 ^ d := card_cells_cube_le p n z hfin.toFinset y
  have hKm : ∀ k, k ∈ hfin.toFinset ↔ k ∈ cmpCells p n ν z z0 Pm := fun k => hfin.mem_toFinset
  have h2 := cell_sq_pointwise hfin.toFinset
    (fun k => cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))
    (fun k => cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y • Du k y)
    (fun k => vecEuclideanNorm (Du k y)) (c := c2) (M := 2 ^ d) (y := y) hcount
    (fun k hk hkQ => by
      have : cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) y = 0 := by
        by_contra hne
        exact hkQ (hq2 k ((hKm k).mp hk) hne)
      rw [this, zero_smul])
    (fun k hk => by
      rw [vecEuclideanNorm_smul, abs_of_nonneg (vecEuclideanNorm_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (hw2 k ((hKm k).mp hk))
        (vecEuclideanNorm_nonneg _)).trans_eq (by rw [mul_comm]))
  have h3 := cell_sq_pointwise hfin.toFinset
    (fun k => cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)))
    (fun k => cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y •
      classicalGradient (cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k)) y)
    (fun k => cmpT p st (u k) (cmpSlope (p.rShifted (n + 1)) F (cellCenter p n z k)) y)
    (c := c3) (M := 2 ^ d) (y := y) hcount
    (fun k hk hkQ => by rw [hq3 k ((hKm k).mp hk) hkQ, smul_zero])
    (fun k hk => by
      rw [vecEuclideanNorm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg3 k ((hKm k).mp hk)) (abs_nonneg _))
  refine (vecNormSq_add4_le _ _ _ _).trans ?_
  have h1 := hsq _ _ hT1
  have h4 := hsq _ _ hR
  push_cast at h2 h3
  linarith only [h1, h2, h3, h4]

end IsotropicDrift.UpdateStage2

end
