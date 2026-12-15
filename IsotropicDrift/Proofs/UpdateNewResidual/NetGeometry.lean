/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.UpdateRecords.Witness

/-!
# The net point and the integer point of the new residual (Section 11)

For `x ∈ Q_{R+S}` the point `x_S` of the net `𝒩(z, S)` (rounding of `x` to the net) and the integer
point `z₀` nearest to `x_S`: `x_S` is tested (`x_S ∈ 𝒩(z,S) ∩ Q_{R+2S}`), `z₀ ∈ Q_{R+1.2S}`,
`B_S(x) ⊆ B_{1.1S}(z₀)` (indeed `|x - z₀| ≤ 0.08 S`), and `|x - x_S| ≤ d S / (4 l²)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The rounding of `x` to the net `x₀ + δ ℤ^d`. -/
theorem newres_net_round (x₀ x : Vec d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : Fin d → ℤ, dist x (x₀ + δ • latticePoint k) ≤ δ / 2 := by
  refine ⟨fun j => round ((x j - x₀ j) / δ), ?_⟩
  refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
  rw [Real.dist_eq]
  have h := abs_sub_round ((x j - x₀ j) / δ)
  have hx : x j - (x₀ + δ • latticePoint fun j => round ((x j - x₀ j) / δ)) j =
      δ * ((x j - x₀ j) / δ - round ((x j - x₀ j) / δ)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, latticePoint]
    field_simp
    ring
  rw [hx, abs_mul, abs_of_pos hδ]
  nlinarith [h, hδ]

/-- **The geometry of the new residual** (Section 11). -/
theorem newres_net_geometry (hd : 0 < d) (z : Fin d → ℤ) {R S l : ℝ} (hS : 0 < S)
    (hdS : 25 * (d : ℝ) ≤ S) (hl : 5 * (d : ℝ) ≤ l ^ 2) {x : Vec d}
    (hx : x ∈ cube (latticePoint z) (R + S)) :
    ∃ (xS : Vec d) (z₀ : Fin d → ℤ),
      xS ∈ latticeNet (latticePoint z) S l ∧ xS ∈ cube (latticePoint z) (R + 2 * S) ∧
      (∀ z'' : Fin d → ℤ, vecEuclideanNorm (xS - latticePoint z₀) ≤
        vecEuclideanNorm (xS - latticePoint z'')) ∧
      latticePoint z₀ ∈ cube (latticePoint z) (R + 1.2 * S) ∧
      vecEuclideanNorm (x - latticePoint z₀) ≤ 0.08 * S ∧
      vecEuclideanNorm (x - xS) ≤ (d : ℝ) * S / (4 * l ^ 2) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl2 : 0 < l ^ 2 := by linarith only [hl, hd1]
  have hl2' : 2 * l ^ 2 ≤ 2 * (⌈l ^ 2⌉₊ : ℝ) + 1 := by
    have := Nat.le_ceil (l ^ 2); linarith only [this]
  set δ : ℝ := S / (2 * (⌈l ^ 2⌉₊ : ℝ) + 1) with hδdef
  have hden : 0 < 2 * (⌈l ^ 2⌉₊ : ℝ) + 1 := by linarith only [hl2', hl2]
  have hδ : 0 < δ := div_pos hS hden
  have hδle : δ ≤ S / (2 * l ^ 2) := div_le_div_of_nonneg_left hS.le (by positivity) hl2'
  have hδS : δ ≤ S / (10 * d) := by
    refine hδle.trans ?_
    exact div_le_div_of_nonneg_left hS.le (by positivity) (by linarith only [hl])
  obtain ⟨k, hk⟩ := newres_net_round (latticePoint z) x hδ
  set xS : Vec d := latticePoint z + δ • latticePoint k with hxS
  have hcoord : ∀ j, |x j - xS j| ≤ δ / 2 := fun j => by
    have := dist_le_pi_dist x xS j
    rw [Real.dist_eq] at this
    linarith only [this, hk]
  have hmem : ∀ j, (z j : ℝ) - (R + S) / 2 < x j ∧ x j < (z j : ℝ) + (R + S) / 2 := fun j => by
    have := Set.mem_pi.mp hx j (mem_univ j)
    simpa [latticePoint] using this
  have hδS' : δ ≤ S := by
    refine hδS.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hS, hd1]
  have hxScube : xS ∈ cube (latticePoint z) (R + 2 * S) := by
    refine Set.mem_pi.mpr fun j _ => ?_
    have h1 := hcoord j
    have h2 := hmem j
    rw [abs_le] at h1
    constructor <;> simp only [latticePoint] <;> linarith only [h1.1, h1.2, h2.1, h2.2, hδS']
  set z₀ : Fin d → ℤ := fun j => round (xS j) with hz₀
  have hz0c : ∀ j, |xS j - (z₀ j : ℝ)| ≤ 1 / 2 := fun j => abs_sub_round (xS j)
  have hz0cube : latticePoint z₀ ∈ cube (latticePoint z) (R + 1.2 * S) := by
    refine Set.mem_pi.mpr fun j _ => ?_
    have h1 := hcoord j
    have h2 := hmem j
    have h3 := hz0c j
    rw [abs_le] at h1 h3
    have hS25 : 1 ≤ S := by linarith only [hdS, hd1]
    have hδ2 : δ ≤ S / 10 := by
      refine hδS.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hS, hd1]
    constructor <;> simp only [latticePoint] <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hδ2, hdS, hd1]
  have hnear : ∀ z'' : Fin d → ℤ, vecEuclideanNorm (xS - latticePoint z₀) ≤
      vecEuclideanNorm (xS - latticePoint z'') := by
    intro z''
    have hsq : vecNormSq (xS - latticePoint z₀) ≤ vecNormSq (xS - latticePoint z'') := by
      unfold vecNormSq vecDot
      refine Finset.sum_le_sum fun j _ => ?_
      have := round_le (xS j) (z'' j)
      simp only [Pi.sub_apply, latticePoint]
      nlinarith only [sq_le_sq.mpr (show |xS j - (round (xS j) : ℝ)| ≤ |xS j - (z'' j : ℝ)| from this),
        sq_abs (xS j - (round (xS j) : ℝ)), sq_abs (xS j - (z'' j : ℝ))]
    unfold vecEuclideanNorm
    exact Real.sqrt_le_sqrt hsq
  have hxz₀ : vecEuclideanNorm (x - latticePoint z₀) ≤ 0.08 * S := by
    refine (vecEuclideanNorm_le_sum_abs _).trans ?_
    have hterm : ∀ j, |(x - latticePoint z₀) j| ≤ δ / 2 + 1 / 2 := fun j => by
      have h1 := hcoord j
      have h3 := hz0c j
      rw [abs_le] at h1 h3 ⊢
      simp only [Pi.sub_apply, latticePoint]
      constructor <;> linarith only [h1.1, h1.2, h3.1, h3.2]
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (d : ℝ) * δ ≤ S / 10 := by
      calc (d : ℝ) * δ ≤ d * (S / (10 * d)) := mul_le_mul_of_nonneg_left hδS (by positivity)
        _ = S / 10 := by field_simp
    nlinarith only [h1, hdS, hd1]
  have hxxS : vecEuclideanNorm (x - xS) ≤ (d : ℝ) * S / (4 * l ^ 2) := by
    refine (vecEuclideanNorm_le_sum_abs _).trans ?_
    refine (Finset.sum_le_sum fun j _ => (hcoord j : |(x - xS) j| ≤ δ / 2)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (d : ℝ) * (δ / 2) ≤ d * (S / (2 * l ^ 2) / 2) := by gcongr
      _ = _ := by field_simp; norm_num
  exact ⟨xS, z₀, ⟨k, rfl⟩, hxScube, hnear, hz0cube, hxz₀, hxxS⟩

end IsotropicDrift.Construction

end
