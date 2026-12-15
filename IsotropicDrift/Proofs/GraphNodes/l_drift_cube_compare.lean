/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DriftLimit.IncrementBounds
import IsotropicDrift.Foundations.DriftLimit.CubeTiling
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Graph node `l.drift#cube-compare`

Section 6: for `p ≥ 2d`, a random field `f`, `0 ≤ l ≤ k` and `z ∈ ℤ^d`, the cube `z + □_k`
is tiled up to a null set by the cubes `z' + □_l`, `z' ∈ z + 3^l ℤ^d`, which it contains, so
`E[‖f‖^p_{L̲^{2d}(z+□_k)}]^{1/p}` is at most the largest of the same moments over those
subcubes.  For `l ≥ m`, `‖f‖_{L̲^{2d}(z+□_m)} ≤ 3^{(l-m)/2} ‖f‖_{L̲^{2d}(z+□_l)}`.

`DriftLimit.moment_avgLpNorm_le_of_tiles` assumes the bound at every lattice center.  Here the
bound is assumed only on the contained subcubes of the tiling lattice, as printed.
The averaging argument is that of `Foundations/DriftLimit/MomentCubes.lean`.
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace IsotropicDrift.GraphNodes

open IsotropicDrift.DriftLimit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private theorem graphNode_moment_power (P : Measure Ω) {D p : ℝ} (hD : 0 < D) (X : Ω → ℝ≥0∞) :
    moment P (p / D) (fun ω => X ω ^ D) = moment P p X ^ D := by
  unfold moment
  simp_rw [← ENNReal.rpow_mul]
  rw [show D * (p / D) = p by field_simp, inv_div, div_eq_mul_inv, mul_comm D]

private theorem graphNode_avgLpNorm_pow (hd : 0 < d) (U : Set (PDE.Vec d))
    {f : PDE.Vec d → ℝ} (hf : Measurable f) :
    avgLpNorm (2 * d : ℕ) U f ^ (2 * (d : ℝ)) =
      (volume U)⁻¹ * ∫⁻ x in U, ‖f x‖ₑ ^ (2 * (d : ℝ)) := by
  unfold avgLpNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (exponent_ne_zero hd) (ENNReal.natCast_ne_top _)
    hf.aestronglyMeasurable, exponent_toReal, one_div, ENNReal.rpow_inv_rpow (by positivity),
    lintegral_smul_measure, smul_eq_mul]

private theorem graphNode_avgLpNorm_pow_le_tiles (hd : 0 < d) (z : Fin d → ℤ) (l q : ℕ)
    {f : PDE.Vec d → ℝ} (hf : Measurable f) :
    avgLpNorm (2 * d : ℕ) (cube (latticePoint z) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ l)) f ^
        (2 * (d : ℝ)) ≤
      (((2 * q + 1 : ℕ) : ℝ≥0∞) ^ d)⁻¹ *
        ∑ j : Fin d → Fin (2 * q + 1),
          avgLpNorm (2 * d : ℕ) (cube (latticePoint (tileCenter z l q j)) (3 ^ l)) f ^
            (2 * (d : ℝ)) := by
  let N : ℕ := 2 * q + 1
  let S : ℝ := 3 ^ l
  let U := cube (latticePoint z) ((N : ℝ) * S)
  let Q (j : Fin d → Fin N) := cube (latticePoint (tileCenter z l q j)) S
  let g (x : PDE.Vec d) := ‖f x‖ₑ ^ (2 * (d : ℝ))
  change avgLpNorm (2 * d : ℕ) U f ^ _ ≤ (((N : ℝ≥0∞) ^ d)⁻¹ *
    ∑ j, avgLpNorm (2 * d : ℕ) (Q j) f ^ _)
  simp_rw [graphNode_avgLpNorm_pow hd _ hf]
  change (volume U)⁻¹ * (∫⁻ x in U, g x) ≤
    ((N : ℝ≥0∞) ^ d)⁻¹ * ∑ j, (volume (Q j))⁻¹ * ∫⁻ x in Q j, g x
  have hvol (j : Fin d → Fin N) : volume (Q j) = ENNReal.ofReal S ^ d := volume_cube _ _
  have hvolU : volume U = (N : ℝ≥0∞) ^ d * ENNReal.ofReal S ^ d := by
    dsimp [U]
    rw [volume_cube, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_pow]
  have hN : (N : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have hfin : ENNReal.ofReal S ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [hvolU, ENNReal.mul_inv (Or.inr hfin) (Or.inl hN)]
  simp_rw [hvol, ← Finset.mul_sum, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  have hcover : (∫⁻ x in U, g x) ≤ ∫⁻ x in ⋃ j, Q j, g x :=
    lintegral_mono' (Measure.restrict_mono_ae (cube_ae_le_tiles z l q)) le_rfl
  have hsum := lintegral_iUnion_le (μ := volume) Q g
  rw [tsum_fintype] at hsum
  exact hcover.trans hsum

/-- Every tile center lies in `z + 3^l ℤ^d`. -/
theorem graphNode_dvd_tileCenter_sub (z : Fin d → ℤ) (l q : ℕ) (j : Fin d → Fin (2 * q + 1))
    (i : Fin d) : (3 : ℤ) ^ l ∣ tileCenter z l q j i - z i := by
  unfold tileCenter
  rw [add_sub_cancel_left]
  exact dvd_mul_left _ _

/-- Every tile is contained in the tiled cube. -/
theorem graphNode_tile_subset (z : Fin d → ℤ) (l q : ℕ) (j : Fin d → Fin (2 * q + 1)) :
    cube (latticePoint (tileCenter z l q j)) (3 ^ l) ⊆
      cube (latticePoint z) (((2 * q + 1 : ℕ) : ℝ) * 3 ^ l) := by
  intro x hx i _
  have h := hx i (mem_univ i)
  have hS : (0 : ℝ) < 3 ^ l := by positivity
  have hj : ((j i : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp (j i).isLt
  have hc : latticePoint (tileCenter z l q j) i =
      latticePoint z i + (((j i : ℕ) : ℝ) - q) * 3 ^ l := by
    simp only [latticePoint, tileCenter, Int.cast_add, Int.cast_mul, Int.cast_sub,
      Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  have h0 : (0 : ℝ) ≤ ((j i : ℕ) : ℝ) * 3 ^ l := mul_nonneg (Nat.cast_nonneg _) hS.le
  have h1 : ((j i : ℕ) : ℝ) * 3 ^ l ≤ 2 * (q : ℝ) * 3 ^ l := mul_le_mul_of_nonneg_right hj hS.le
  rw [mem_Ioo, hc] at h
  rw [mem_Ioo]
  push_cast
  constructor
  · linarith only [h.1, h0]
  · linarith only [h.2, h1]

/-- **`l.drift#cube-compare`**, first part (Section 6): the moment of order `p ≥ 2d` of the
normalized `L^{2d}` norm on `z + □_k` is bounded by the bounds `B` of the same moments on the
subcubes `z' + □_l ⊆ z + □_k` with `z' ∈ z + 3^l ℤ^d`. -/
theorem graphNode_l_drift_cube_compare (P : Measure Ω) (hd : 0 < d)
    {v : Ω → PDE.Vec d → ℝ} (hv : Measurable (Function.uncurry v))
    {p : ℝ} (hp : 2 * (d : ℝ) ≤ p) (z : Fin d → ℤ) {l k : ℕ} (hlk : l ≤ k)
    {B : ℝ≥0∞}
    (h : ∀ z' : Fin d → ℤ, (∀ i, (3 : ℤ) ^ l ∣ z' i - z i) →
      cube (latticePoint z') (3 ^ l) ⊆ cube (latticePoint z) (3 ^ k) →
      moment P p (fun ω => avgLpNorm (2 * d : ℕ) (cube (latticePoint z') (3 ^ l)) (v ω)) ≤ B) :
    moment P p (fun ω => avgLpNorm (2 * d : ℕ) (cube (latticePoint z) (3 ^ k)) (v ω)) ≤ B := by
  have hodd : Odd ((3 : ℕ) ^ (k - l)) := (by decide : Odd (3 : ℕ)).pow
  obtain ⟨q, hq⟩ := hodd
  have hs : (3 : ℝ) ^ k = ((2 * q + 1 : ℕ) : ℝ) * 3 ^ l := by
    rw [← Nat.sub_add_cancel hlk, pow_add]
    congr 1
    exact_mod_cast hq
  let D := 2 * (d : ℝ)
  have hD : 0 < D := by dsimp [D]; exact mul_pos (by norm_num) (by exact_mod_cast hd)
  have hpD : 1 ≤ p / D := (one_le_div hD).2 hp
  let N := 2 * q + 1
  let X (j : Fin d → Fin N) (ω : Ω) :=
    avgLpNorm (2 * d : ℕ) (cube (latticePoint (tileCenter z l q j)) (3 ^ l)) (v ω)
  have hX (j : Fin d → Fin N) : Measurable (X j) := measurable_avgLpNorm_sections hv hd _
  have hXB (j : Fin d → Fin N) : moment P p (X j) ≤ B := by
    refine h _ (graphNode_dvd_tileCenter_sub z l q j) ?_
    rw [hs]
    exact graphNode_tile_subset z l q j
  rw [hs]
  apply (ENNReal.rpow_le_rpow_iff hD).mp
  rw [← graphNode_moment_power P hD]
  calc
    _ ≤ moment P (p / D) (fun ω => ((N : ℝ≥0∞) ^ d)⁻¹ * ∑ j, X j ω ^ D) :=
      moment_mono P (zero_le_one.trans hpD) fun ω =>
        graphNode_avgLpNorm_pow_le_tiles hd z l q (hv.comp measurable_prodMk_left)
    _ = ((N : ℝ≥0∞) ^ d)⁻¹ * moment P (p / D) (fun ω => ∑ j, X j ω ^ D) :=
      moment_mul P (zero_lt_one.trans_le hpD) _ _
        (Finset.measurable_fun_sum _ fun j _ => (hX j).pow_const _)
    _ ≤ ((N : ℝ≥0∞) ^ d)⁻¹ * ∑ _j : Fin d → Fin N, B ^ D := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      refine (moment_finsetSum_le P hpD _ (fun j _ => (hX j).pow_const _)).trans ?_
      exact Finset.sum_le_sum fun j _ => (graphNode_moment_power P hD (X j)).le.trans
        (ENNReal.rpow_le_rpow (hXB j) hD.le)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
      · positivity
      · exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

/-- **`l.drift#cube-compare`**, second part (Section 6): for `l ≥ m`,
`‖f‖_{L̲^{2d}(z+□_m)} ≤ 3^{(l-m)/2} ‖f‖_{L̲^{2d}(z+□_l)}`. -/
theorem graphNode_l_drift_cube_volume (hd : 0 < d) (z : Fin d → ℤ) {m l : ℕ} (hml : m ≤ l)
    (f : PDE.Vec d → ℝ) :
    avgLpNorm (2 * d : ℕ) (cube (latticePoint z) (3 ^ m)) f ≤
      ENNReal.ofReal ((3 : ℝ) ^ (((l : ℝ) - m) / 2)) *
        avgLpNorm (2 * d : ℕ) (cube (latticePoint z) (3 ^ l)) f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hml
  rw [show (((m + j : ℕ) : ℝ) - m) / 2 = (j : ℝ) / 2 by
    rw [Nat.cast_add, add_sub_cancel_left], ← triadic_ratio_rpow m j]
  exact avgLpNorm_cube_le hd (latticePoint z) (R := (3 : ℝ) ^ m) (S := (3 : ℝ) ^ (m + j))
    (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right m j)) f

end IsotropicDrift.GraphNodes

end
