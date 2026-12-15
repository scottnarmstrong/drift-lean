/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateStage2.Engine
public import IsotropicDrift.Proofs.UpdateStage2.CellSquares
public import IsotropicDrift.Construction.UpdatePatch

/-!
# The `L²` bound of the square sum over the whole components (Section 11)

From the pointwise Cauchy–Schwarz bound of `WholePointwise.lean`, the engine of `Engine.lean` and the
integrals of `CellSquares.lean`:

`‖G‖_{L²(A)}² ≤ 4(e₁² + e_R²)|A| + 4 M c₂² Σ_k E_k + 4 M c₃² Σ_k F_k`,

where `E_k ≥ ∫_{3W_k/2} |1_{V_ext} ∇u_k|²` (the energy bound `e.upd.energy`) and
`F_k ≥ ∫_{3W_k/2} t_k²` (from `e.upd.H` and `|B_p| ≤ C b_* |p|`).
-/

public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ} {ι : Type*}

/-- **The `L²` bound over a region** from the pointwise bound. -/
theorem whole_L2 (K : Finset ι) (Q : ι → Set (Vec d)) (hQ : ∀ k ∈ K, MeasurableSet (Q k))
    (Du : ι → Vec d → Vec d) (tt : ι → Vec d → ℝ) (Vx A : Set (Vec d))
    (hA : MeasurableSet A) (hAV : A ⊆ Vx) (hAfin : volume A < ⊤)
    (Gf : Vec d → Vec d)
    (hfm : AEStronglyMeasurable (fun x => vecEuclideanNorm (Gf x)) (volume.restrict A))
    {e1 eR c2 c3 : ℝ} {M : ℕ}
    (hD : ∀ k ∈ K, IntegrableOn (fun y => vecNormSq (vecIndicator Vx (Du k) y)) (Q k))
    (hT : ∀ k ∈ K, IntegrableOn (fun y => tt k y ^ 2) (Q k))
    (hpt : ∀ᵐ y ∂volume.restrict A, vecNormSq (Gf y) ≤
      4 * (e1 ^ 2 + eR ^ 2 + M * c2 ^ 2 * ∑ k ∈ K, (Q k).indicator
          (fun _ => vecEuclideanNorm (Du k y) ^ 2) y +
        M * c3 ^ 2 * ∑ k ∈ K, (Q k).indicator (fun _ => tt k y ^ 2) y))
    {E F : ι → ℝ}
    (hE : ∀ k ∈ K, ∫ y in Q k, vecNormSq (vecIndicator Vx (Du k) y) ≤ E k)
    (hF : ∀ k ∈ K, ∫ y in Q k, tt k y ^ 2 ≤ F k) :
    vecLpNorm 2 A Gf ≤ ENNReal.ofReal (Real.sqrt (4 * (e1 ^ 2 + eR ^ 2) * (volume A).toReal +
      4 * (M * c2 ^ 2 * ∑ k ∈ K, E k) + 4 * (M * c3 ^ 2 * ∑ k ∈ K, F k))) := by
  have hsq : ∀ v : Vec d, vecEuclideanNorm v ^ 2 = vecNormSq v := fun v => by
    rw [vecEuclideanNorm, Real.sq_sqrt (vecNormSq_nonneg _)]
  have hD' : ∀ k ∈ K, IntegrableOn
      (fun y => vecEuclideanNorm (vecIndicator Vx (Du k) y) ^ 2) (Q k) := by
    intro k hk
    simpa only [hsq] using hD k hk
  obtain ⟨hi2, hint2⟩ := cell_sq_integral K Q (fun k y => vecEuclideanNorm (vecIndicator Vx (Du k) y))
    hQ hD' A (c := c2) (M := M)
  obtain ⟨hi3, hint3⟩ := cell_sq_integral K Q tt hQ hT A (c := c3) (M := M)
  let u1 : Vec d → ℝ := fun _ => 4 * (e1 ^ 2 + eR ^ 2)
  let u2 : Vec d → ℝ := fun y => 4 * (M * c2 ^ 2 * ∑ k ∈ K, (Q k).indicator
      (fun y => vecEuclideanNorm (vecIndicator Vx (Du k) y) ^ 2) y)
  let u3 : Vec d → ℝ := fun y => 4 * (M * c3 ^ 2 * ∑ k ∈ K, (Q k).indicator
      (fun y => tt k y ^ 2) y)
  have hAfin' : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hAfin.ne
  have hu1 : Integrable u1 (volume.restrict A) := integrable_const _
  have hu2 : Integrable u2 (volume.restrict A) := hi2.const_mul 4
  have hu3 : Integrable u3 (volume.restrict A) := hi3.const_mul 4
  have hhi : Integrable (fun y => u1 y + u2 y + u3 y) (volume.restrict A) := (hu1.add hu2).add hu3
  have hnn : ∀ y, 0 ≤ u1 y + u2 y + u3 y := by
    intro y
    have h1 : 0 ≤ ∑ k ∈ K, (Q k).indicator
        (fun y => vecEuclideanNorm (vecIndicator Vx (Du k) y) ^ 2) y :=
      Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
    have h2 : 0 ≤ ∑ k ∈ K, (Q k).indicator (fun y => tt k y ^ 2) y :=
      Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
    have a1 : 0 ≤ 4 * (e1 ^ 2 + eR ^ 2) := by positivity
    have a2 : 0 ≤ 4 * ((M : ℝ) * c2 ^ 2 * ∑ k ∈ K, (Q k).indicator
        (fun y => vecEuclideanNorm (vecIndicator Vx (Du k) y) ^ 2) y) :=
      mul_nonneg (by norm_num) (mul_nonneg (by positivity) h1)
    have a3 : 0 ≤ 4 * ((M : ℝ) * c3 ^ 2 * ∑ k ∈ K, (Q k).indicator (fun y => tt k y ^ 2) y) :=
      mul_nonneg (by norm_num) (mul_nonneg (by positivity) h2)
    simp only [u1, u2, u3]
    linarith only [a1, a2, a3]
  have hpt' : ∀ᵐ y ∂volume.restrict A, vecNormSq (Gf y) ≤ u1 y + u2 y + u3 y := by
    filter_upwards [hpt, ae_restrict_mem hA] with y hy hyA
    refine hy.trans (le_of_eq ?_)
    have : ∑ k ∈ K, (Q k).indicator (fun _ => vecEuclideanNorm (Du k y) ^ 2) y =
        ∑ k ∈ K, (Q k).indicator
          (fun y => vecEuclideanNorm (vecIndicator Vx (Du k) y) ^ 2) y := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [indicator, vecIndicator, hAV hyA, ite_true]
    have this2 : ∑ k ∈ K, (Q k).indicator (fun _ => tt k y ^ 2) y =
        ∑ k ∈ K, (Q k).indicator (fun y => tt k y ^ 2) y := rfl
    simp only [u1, u2, u3, this, this2]
    ring
  refine (vecLpNorm_two_le_sqrt_integral hfm hhi (Filter.Eventually.of_forall hnn) hpt').trans ?_
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  have hint : ∫ y in A, (u1 y + u2 y + u3 y) =
      4 * (e1 ^ 2 + eR ^ 2) * (volume A).toReal +
      4 * (∫ y in A, M * c2 ^ 2 * ∑ k ∈ K, (Q k).indicator
        (fun y => vecEuclideanNorm (vecIndicator Vx (Du k) y) ^ 2) y) +
      4 * (∫ y in A, M * c3 ^ 2 * ∑ k ∈ K, (Q k).indicator (fun y => tt k y ^ 2) y) := by
    rw [integral_add (f := fun y => u1 y + u2 y) (g := u3) (hu1.add hu2) hu3,
      integral_add (f := u1) (g := u2) hu1 hu2]
    simp only [u1, u2, u3, integral_const_mul]
    rw [integral_const, Measure.real]
    simp only [smul_eq_mul, Measure.restrict_apply_univ]
    ring
  rw [hint]
  have hE' : ∑ k ∈ K, ∫ y in Q k, vecEuclideanNorm (vecIndicator Vx (Du k) y) ^ 2 ≤ ∑ k ∈ K, E k :=
    Finset.sum_le_sum fun k hk => by simpa only [hsq] using hE k hk
  have hM2 : 0 ≤ (M : ℝ) * c2 ^ 2 := by positivity
  have hM3 : 0 ≤ (M : ℝ) * c3 ^ 2 := by positivity
  have h2 := hint2.trans (mul_le_mul_of_nonneg_left hE' hM2)
  have h3 := hint3.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hF) hM3)
  linarith only [h2, h3]

end IsotropicDrift.UpdateStage2

end
