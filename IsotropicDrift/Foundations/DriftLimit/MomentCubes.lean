/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.DriftLimit.CubeNorm
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Moments of spatial norms on tiled cubes -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace IsotropicDrift.DriftLimit

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

noncomputable def moment (P : Measure Ω) (p : ℝ) (X : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ ω, X ω ^ p ∂P) ^ p⁻¹

theorem moment_mono (P : Measure Ω) {p : ℝ} (hp : 0 ≤ p)
    {X Y : Ω → ℝ≥0∞} (h : ∀ ω, X ω ≤ Y ω) : moment P p X ≤ moment P p Y :=
  ENNReal.rpow_le_rpow (lintegral_mono fun ω => ENNReal.rpow_le_rpow (h ω) hp) (inv_nonneg.mpr hp)

theorem moment_mul (P : Measure Ω) {p : ℝ} (hp : 0 < p)
    (c : ℝ≥0∞) (X : Ω → ℝ≥0∞) (hX : Measurable X) :
    moment P p (fun ω => c * X ω) = c * moment P p X := by
  unfold moment
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul _ (hX.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le),
    ENNReal.rpow_rpow_inv hp.ne']

theorem moment_finsetSum_le {ι : Type*} (P : Measure Ω)
    {p : ℝ} (hp : 1 ≤ p) (s : Finset ι) {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ i ∈ s, Measurable (X i)) :
    moment P p (fun ω => ∑ i ∈ s, X i ω) ≤ ∑ i ∈ s, moment P p (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [moment, ENNReal.zero_rpow_of_pos, zero_lt_one.trans_le hp]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hXs : ∀ j ∈ s, Measurable (X j) := fun j hj => hX j (Finset.mem_insert_of_mem hj)
    refine le_trans ?_ (add_le_add_right (ih hXs) _)
    simpa only [moment, one_div, Pi.add_apply] using
      ENNReal.lintegral_Lp_add_le (hX i (Finset.mem_insert_self i s)).aemeasurable
        (Finset.measurable_fun_sum s hXs).aemeasurable hp

private theorem moment_power (P : Measure Ω) {D p : ℝ} (hD : 0 < D)
    (X : Ω → ℝ≥0∞) :
    moment P (p / D) (fun ω => X ω ^ D) = moment P p X ^ D := by
  unfold moment
  simp_rw [← ENNReal.rpow_mul]
  rw [show D * (p / D) = p by field_simp, inv_div, div_eq_mul_inv, mul_comm D]

private theorem avgLpNorm_pow (hd : 0 < d) (U : Set (PDE.Vec d))
    {f : PDE.Vec d → ℝ} (hf : Measurable f) :
    avgLpNorm (2 * d : ℕ) U f ^ (2 * (d : ℝ)) =
      (volume U)⁻¹ * ∫⁻ x in U, ‖f x‖ₑ ^ (2 * (d : ℝ)) := by
  unfold avgLpNorm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (exponent_ne_zero hd) (ENNReal.natCast_ne_top _)
    hf.aestronglyMeasurable, exponent_toReal, one_div, ENNReal.rpow_inv_rpow (by positivity),
    lintegral_smul_measure, smul_eq_mul]

private theorem avgLpNorm_pow_le_tiles (hd : 0 < d) (z : Fin d → ℤ) (l q : ℕ)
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
  simp_rw [avgLpNorm_pow hd _ hf]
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

theorem moment_avgLpNorm_le_of_tiles (P : Measure Ω) (hd : 0 < d)
    {v : Ω → PDE.Vec d → ℝ} (hv : Measurable (Function.uncurry v))
    {p : ℝ} (hp : 2 * (d : ℝ) ≤ p) (z : Fin d → ℤ) {l k : ℕ} (hlk : l ≤ k)
    {B : ℝ≥0∞}
    (h : ∀ z' : Fin d → ℤ,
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
  rw [hs]
  apply (ENNReal.rpow_le_rpow_iff hD).mp
  rw [← moment_power P hD]
  calc
    _ ≤ moment P (p / D) (fun ω => ((N : ℝ≥0∞) ^ d)⁻¹ * ∑ j, X j ω ^ D) :=
      moment_mono P (zero_le_one.trans hpD) fun ω =>
        avgLpNorm_pow_le_tiles hd z l q (hv.comp measurable_prodMk_left)
    _ = ((N : ℝ≥0∞) ^ d)⁻¹ * moment P (p / D) (fun ω => ∑ j, X j ω ^ D) :=
      moment_mul P (zero_lt_one.trans_le hpD) _ _
        (Finset.measurable_fun_sum _ fun j _ => (hX j).pow_const _)
    _ ≤ ((N : ℝ≥0∞) ^ d)⁻¹ * ∑ j : Fin d → Fin N, B ^ D := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      refine (moment_finsetSum_le P hpD _ (fun j _ => (hX j).pow_const _)).trans ?_
      exact Finset.sum_le_sum fun j _ => (moment_power P hD (X j)).le.trans
        (ENNReal.rpow_le_rpow (h _) hD.le)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
      · positivity
      · exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

end IsotropicDrift.DriftLimit
