/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage3.CellTerm
public import IsotropicDrift.Proofs.UpdateStage3.Overlap
import IsotropicDrift.Proofs.UpdateStage3.Norms

/-!
# Stage 3: the flux part of the cell sum (Section 11)

Summing `stage3_cell_term` over finitely many cells with finite overlap `m` of the cubes `W'`:

`|Σ_W ∫_{2W} π_W (𝐪_W - σ p_W)·∇ṽ| ≤ κ K_c (Σ_W |p_W|² |W'|)^{1/2} (m ‖∇ṽ‖²_{L²(U)})^{1/2}`,

where `|π_W'|, |∇π_W| ≤ C₁/H`, `|∇²π_W| ≤ C₂/H²` and `K_c² = 2dC₁² + 2d²C₂²(2^d √d 7/4)²`.
-/

public section

open MeasureTheory Set PDE
open scoped Classical
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

/-- The constant `K_c` of the flux sum. -/
noncomputable def stage3FluxConst (d : ℕ) (C1 C2 : ℝ) : ℝ :=
  Real.sqrt (2 * d * C1 ^ 2 + 2 * d ^ 2 * C2 ^ 2 * ((2 : ℝ) ^ d * (Real.sqrt d * (7 / 4))) ^ 2)

/-- **The flux part of the cell sum.** -/
theorem stage3_flux_sum {ι : Type*} (s : Finset ι) {H : ℝ} (hH : 0 < H) {U : Set (Vec d)}
    (vt : H10Function U) (xW : ι → Vec d)
    (hW'U : ∀ k ∈ s, cube (xW k) (7 / 4 * H) ⊆ U)
    (ut : ∀ k, H1Function (cube (xW k) (2 * H)))
    (hutg : ∀ k ∈ s, ∀ x, (ut k).grad x = vt.grad x)
    (φ : ι → Vec d → ℝ) (hφ : ∀ k ∈ s, ContDiff ℝ (⊤ : ℕ∞) (φ k))
    (hφc : ∀ k ∈ s, HasCompactSupport (φ k))
    (hφs : ∀ k ∈ s, tsupport (φ k) ⊆ cube (xW k) (7 / 4 * H)) {C1 C2 : ℝ}
    (hB1 : ∀ k ∈ s, ∀ x i, |fderiv ℝ (φ k) x (basisVec i)| ≤ C1 / H)
    (hB2 : ∀ k ∈ s, ∀ x i j,
      |fderiv ℝ (fun z => fderiv ℝ (φ k) z (basisVec i)) x (basisVec j)| ≤ C2 / H ^ 2)
    (q qh : ι → Vec d → Vec d) (pp : ι → Vec d) {σ κ : ℝ} (hκ : 0 ≤ κ)
    (hq2 : ∀ k ∈ s, VecMemLp 2 (cube (xW k) (2 * H)) (q k))
    (hqh2 : ∀ k ∈ s, VecMemLp 2 (cube (xW k) (2 * H)) (qh k))
    (hq : ∀ k ∈ s, ∀ ψ : H10Function (cube (xW k) (2 * H)),
      ∫ x in cube (xW k) (2 * H), vecDot (q k x) (ψ.grad x) = 0)
    (hflat : ∀ k ∈ s, ∫ x in cube (xW k) (2 * H), vecDot (qh k x - q k x)
      (((ut k).toFun x - integralAverage (cube (xW k) (7 / 4 * H)) (ut k).toFun) •
        classicalGradient (φ k) x) = 0)
    (hH2 : ∀ k ∈ s, ∀ t : Fin d → H10Function (cube (xW k) (7 / 4 * H)),
      |∫ x in cube (xW k) (7 / 4 * H), vecDot (qh k x - σ • pp k) (fun i => (t i).toFun x) /
          volume.real (cube (xW k) (7 / 4 * H))| ≤
        κ * H * vecEuclideanNorm (pp k) *
          Real.sqrt (⨍ x in cube (xW k) (7 / 4 * H), ∑ i, vecNormSq ((t i).grad x)))
    {m : ℕ} (hm : ∀ y, (s.filter fun k => y ∈ cube (xW k) (7 / 4 * H)).card ≤ m) :
    |∑ k ∈ s, ∫ x in cube (xW k) (2 * H), φ k x * vecDot (q k x - σ • pp k) (vt.grad x)| ≤
      κ * stage3FluxConst d C1 C2 *
        Real.sqrt (∑ k ∈ s, vecEuclideanNorm (pp k) ^ 2 * volume.real (cube (xW k) (7 / 4 * H))) *
        Real.sqrt (m * ∫ x in U, vecNormSq (vt.grad x)) := by
  classical
  set Kc := stage3FluxConst d C1 C2 with hKc
  set V : ι → ℝ := fun k => volume.real (cube (xW k) (7 / 4 * H)) with hV
  set E : ι → ℝ := fun k => ∫ x in cube (xW k) (7 / 4 * H), vecNormSq (vt.grad x) with hE
  have hKc0 : 0 ≤ Kc := Real.sqrt_nonneg _
  have hHp : 0 < 7 / 4 * H := by positivity
  have hW'm : ∀ k, MeasurableSet (cube (xW k) (7 / 4 * H)) := fun k =>
    (IsotropicDrift.Foundations.PoincareForms.isOpen_cube _ _).measurableSet
  have hKexp : Real.sqrt (2 * d * (C1 / H) ^ 2 + 2 * d ^ 2 * (C2 / H ^ 2) ^ 2 *
      ((2 : ℝ) ^ d * (Real.sqrt d * (7 / 4 * H))) ^ 2) = Kc / H := by
    have : 2 * d * (C1 / H) ^ 2 + 2 * d ^ 2 * (C2 / H ^ 2) ^ 2 *
        ((2 : ℝ) ^ d * (Real.sqrt d * (7 / 4 * H))) ^ 2 =
        (2 * d * C1 ^ 2 + 2 * d ^ 2 * C2 ^ 2 * ((2 : ℝ) ^ d * (Real.sqrt d * (7 / 4))) ^ 2) /
          H ^ 2 := by
      field_simp
    rw [this, Real.sqrt_div' _ (sq_nonneg H), Real.sqrt_sq hH.le, hKc, stage3FluxConst]
  -- each cell
  have hcell : ∀ k ∈ s, |∫ x in cube (xW k) (2 * H), φ k x * vecDot (q k x - σ • pp k) (vt.grad x)| ≤
      κ * Kc * (vecEuclideanNorm (pp k) * Real.sqrt (V k)) * Real.sqrt (E k) := by
    intro k hk
    have h := stage3_cell_term hH (hφ k hk) (hφc k hk) (hφs k hk) (hB1 k hk) (hB2 k hk) (ut k)
      (mul_nonneg (mul_nonneg hκ hH.le) (vecEuclideanNorm_nonneg _)) (hq2 k hk) (hqh2 k hk)
      (hq k hk) (hflat k hk) (hH2 k hk)
    have e1 : ∫ x in cube (xW k) (2 * H), φ k x * vecDot (q k x - σ • pp k) (vt.grad x) =
        ∫ x in cube (xW k) (2 * H), φ k x * vecDot (q k x - σ • pp k) ((ut k).grad x) :=
      integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hutg k hk x])
    have e2 : ∫ x in cube (xW k) (7 / 4 * H), vecNormSq ((ut k).grad x) = E k :=
      integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hutg k hk x])
    rw [e1]
    refine h.trans (le_of_eq ?_)
    rw [e2, hKexp]
    have hHne : H ≠ 0 := hH.ne'
    have : κ * H * vecEuclideanNorm (pp k) * Real.sqrt (V k) * (Kc / H) * Real.sqrt (E k) =
        κ * Kc * (vecEuclideanNorm (pp k) * Real.sqrt (V k)) * Real.sqrt (E k) := by
      field_simp
    rw [← this]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hcell).trans ?_
  -- Cauchy–Schwarz over the cells
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun k => vecEuclideanNorm (pp k) * Real.sqrt (V k))
    (fun k => Real.sqrt (E k))
  have hsum1 : ∑ k ∈ s, (vecEuclideanNorm (pp k) * Real.sqrt (V k)) ^ 2 =
      ∑ k ∈ s, vecEuclideanNorm (pp k) ^ 2 * V k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (by simp only [hV, Measure.real]; exact ENNReal.toReal_nonneg)]
  have hE0 : ∀ k, 0 ≤ E k := fun k => integral_nonneg fun x => vecNormSq_nonneg _
  have hsum2 : ∑ k ∈ s, Real.sqrt (E k) ^ 2 = ∑ k ∈ s, E k :=
    Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hE0 k)
  have hint : IntegrableOn (fun x => vecNormSq (vt.grad x)) U :=
    stage3_integrableOn_vecNormSq (fun i => vt.gradMemL2 i)
  have hov := stage3_overlap_integral s (U := U) (fun k => cube (xW k) (7 / 4 * H))
    (fun k _ => hW'm k) hW'U hint (fun x => vecNormSq_nonneg _) hm
  rw [hsum1, hsum2] at hcs
  have hfin : ∑ k ∈ s, κ * Kc * (vecEuclideanNorm (pp k) * Real.sqrt (V k)) * Real.sqrt (E k) =
      κ * Kc * ∑ k ∈ s, (vecEuclideanNorm (pp k) * Real.sqrt (V k)) * Real.sqrt (E k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hfin]
  have hk0 : 0 ≤ κ * Kc := mul_nonneg hκ hKc0
  calc κ * Kc * ∑ k ∈ s, (vecEuclideanNorm (pp k) * Real.sqrt (V k)) * Real.sqrt (E k)
      ≤ κ * Kc * (Real.sqrt (∑ k ∈ s, vecEuclideanNorm (pp k) ^ 2 * V k) *
          Real.sqrt (∑ k ∈ s, E k)) := mul_le_mul_of_nonneg_left hcs hk0
    _ ≤ κ * Kc * (Real.sqrt (∑ k ∈ s, vecEuclideanNorm (pp k) ^ 2 * V k) *
          Real.sqrt (m * ∫ x in U, vecNormSq (vt.grad x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt hov) (Real.sqrt_nonneg _)) hk0
    _ = _ := by ring

end IsotropicDrift.UpdateStage3
