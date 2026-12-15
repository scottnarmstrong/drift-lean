/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
import IsotropicDrift.Proofs.UpdateStage3.Algebra

/-!
# Off `⋃𝒟_n`, `|𝐀 - Id| ≤ 2 c_eff ≤ 1/2`: `𝐬_𝐀 ≥ ½ Id` and `|𝐀| ≤ 2` (Section 11)

* `stage3_vecDot_ge_of_opNorm`: `𝐀w·w ≥ ½|w|²` when `OpNormLe (𝐀 - 1) (1/2)`;
* `stage3_norm_matVecMul_le`: `|𝐀 w| ≤ (1 + c) |w|` when `OpNormLe (𝐀 - 1) c`;
* `stage3_norm_sub_sigma_le`: `|(𝐀 - σ Id) w| ≤ (c + |σ - 1|) |w|`.
-/

public section

open PDE
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateStage3

variable {d : ℕ}

private theorem stage3_matVecMul_sub_one (A : Mat d) (w : Vec d) :
    matVecMul A w = w + matVecMul (A - 1) w := by
  change A.mulVec w = w + (A - 1).mulVec w
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-- `𝐀 w·w ≥ ½|w|²` near the identity. -/
theorem stage3_vecDot_ge_of_opNorm {A : Mat d} (h : OpNormLe (A - 1) (1 / 2)) (w : Vec d) :
    (1 / 2 : ℝ) * vecNormSq w ≤ vecDot (matVecMul A w) w := by
  have h1 := stage3_matVecMul_sub_one A w
  have hc := abs_vecDot_le_vecEuclideanNorm_mul (matVecMul (A - 1) w) w
  have hn := h w
  have hsq : vecNormSq w = vecEuclideanNorm w ^ 2 := by
    unfold vecEuclideanNorm; exact (Real.sq_sqrt (vecNormSq_nonneg _)).symm
  have hd : vecDot (matVecMul A w) w = vecNormSq w + vecDot (matVecMul (A - 1) w) w := by
    rw [h1, stage3_vecDot_add_left]
    rfl
  have h0 := vecEuclideanNorm_nonneg w
  have h2 : |vecDot (matVecMul (A - 1) w) w| ≤ (1 / 2) * vecEuclideanNorm w ^ 2 := by
    calc _ ≤ vecEuclideanNorm (matVecMul (A - 1) w) * vecEuclideanNorm w := hc
      _ ≤ (1 / 2 * vecEuclideanNorm w) * vecEuclideanNorm w :=
          mul_le_mul_of_nonneg_right hn h0
      _ = _ := by ring
  have h3 := (abs_le.mp h2).1
  rw [hd, hsq]
  linarith only [h3]

/-- `|𝐀 w| ≤ (1 + c)|w|`. -/
theorem stage3_norm_matVecMul_le {A : Mat d} {c : ℝ} (h : OpNormLe (A - 1) c) (w : Vec d) :
    vecEuclideanNorm (matVecMul A w) ≤ (1 + c) * vecEuclideanNorm w := by
  rw [stage3_matVecMul_sub_one A w]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  have := h w
  linarith only [this]

/-- `|(𝐀 - σ Id) w| ≤ (c + |σ - 1|)|w|`. -/
theorem stage3_norm_sub_sigma_le {A : Mat d} {c σ : ℝ} (h : OpNormLe (A - 1) c) (w : Vec d) :
    vecEuclideanNorm (matVecMul A w - σ • w) ≤ (c + |σ - 1|) * vecEuclideanNorm w := by
  have e : matVecMul A w - σ • w = matVecMul (A - 1) w + (1 - σ) • w := by
    rw [stage3_matVecMul_sub_one A w, sub_smul, one_smul]
    abel
  rw [e]
  refine (vecEuclideanNorm_add_le _ _).trans ?_
  rw [vecEuclideanNorm_smul, abs_sub_comm]
  have := h w
  nlinarith only [this, vecEuclideanNorm_nonneg w]

end IsotropicDrift.UpdateStage3
