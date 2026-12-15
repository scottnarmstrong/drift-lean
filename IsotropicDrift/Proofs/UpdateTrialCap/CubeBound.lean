/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Frozen.Defs.Cube
import IsotropicDrift.Proofs.Hierarchy.Volume
import PDEFoundation.Geometry.EuclideanBall.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# From small cubes to a large ball

The first line of "The trials pass the cap test" (Section 11): if
`s ‖f‖_{L̲^{q}(Q)} ≤ D` on the cubes `Q` of side `s` near `B_{6S}(x)`, then
`S ‖f‖_{L̲^{q}(B_{6S}(x))} ≤ C (S/s) D`, with `C` depending on `d` only. The cubes are those
centred at `x + (s/2) k`; their `q`-th powers are summed, so the number of cubes cancels
against the volume of the ball.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The norm on a set covered by finitely many pieces of bounded total volume is bounded by
the largest normalized norm of the pieces; the `q`-th powers are summed. -/
theorem trialCap_avgLpNorm_le_of_pieces {ι : Type*} (t : Finset ι) {W : ι → Set (Vec d)}
    {B : Set (Vec d)} (hB0 : volume B ≠ 0) (hBt : volume B ≠ ∞)
    (hW0 : ∀ i ∈ t, volume (W i) ≠ 0) (hWt : ∀ i ∈ t, volume (W i) ≠ ∞)
    (hcover : B ⊆ ⋃ i ∈ t, W i) {c : ℝ} (hc : 1 ≤ c)
    (hvol : ∑ i ∈ t, volume (W i) ≤ ENNReal.ofReal c * volume B)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ∞) {v : Vec d → ℝ}
    (hvB : AEStronglyMeasurable v (volume.restrict B))
    (hv : ∀ i ∈ t, AEStronglyMeasurable v (volume.restrict (W i))) {a : ℝ≥0∞}
    (ha : ∀ i ∈ t, avgLpNorm q (W i) v ≤ a) :
    avgLpNorm q B v ≤ ENNReal.ofReal c * a := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  set r := q.toReal with hr
  have hr1 : 1 ≤ r := by
    have h := ENNReal.toReal_mono hqt hq
    rwa [ENNReal.toReal_one] at h
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hpow : ∀ (μ : Measure (Vec d)), AEStronglyMeasurable v μ →
      eLpNorm v q μ ^ r = ∫⁻ x, ‖v x‖ₑ ^ r ∂μ := by
    intro μ hm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hm, ← hr, ← ENNReal.rpow_mul,
      one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  have hpiece : ∀ i ∈ t, ∫⁻ x in W i, ‖v x‖ₑ ^ r ≤ volume (W i) * a ^ r := by
    intro i hi
    have hm : AEStronglyMeasurable v ((volume (W i))⁻¹ • volume.restrict (W i)) :=
      (hv i hi).smul_measure _
    have h : ∫⁻ x, ‖v x‖ₑ ^ r ∂((volume (W i))⁻¹ • volume.restrict (W i)) ≤ a ^ r := by
      rw [← hpow _ hm]
      exact ENNReal.rpow_le_rpow (ha i hi) hr0.le
    rw [lintegral_smul_measure, smul_eq_mul] at h
    have h' := mul_le_mul_right h (volume (W i))
    rwa [← mul_assoc, ENNReal.mul_inv_cancel (hW0 i hi) (hWt i hi), one_mul] at h'
  have hsum : ∫⁻ x in B, ‖v x‖ₑ ^ r ≤ ENNReal.ofReal c * volume B * a ^ r := calc
    ∫⁻ x in B, ‖v x‖ₑ ^ r ≤ ∫⁻ x in ⋃ i : t, W i.1, ‖v x‖ₑ ^ r := by
      refine lintegral_mono_set fun x hx => ?_
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
    _ ≤ ∑' i : t, ∫⁻ x in W i.1, ‖v x‖ₑ ^ r := lintegral_iUnion_le _ _
    _ = ∑ i ∈ t, ∫⁻ x in W i, ‖v x‖ₑ ^ r :=
      Finset.tsum_subtype t fun i => ∫⁻ x in W i, ‖v x‖ₑ ^ r
    _ ≤ ∑ i ∈ t, volume (W i) * a ^ r := Finset.sum_le_sum hpiece
    _ = (∑ i ∈ t, volume (W i)) * a ^ r := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_left hvol _
  have hC1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hc
  have hCr : ENNReal.ofReal c ≤ ENNReal.ofReal c ^ r :=
    (ENNReal.rpow_one _).symm.trans_le (ENNReal.rpow_le_rpow_of_exponent_le hC1 hr1)
  refine (ENNReal.rpow_le_rpow_iff hr0).mp ?_
  unfold avgLpNorm
  rw [hpow _ (hvB.smul_measure _), lintegral_smul_measure, smul_eq_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
  refine (mul_le_mul_right hsum _).trans ?_
  rw [mul_comm (ENNReal.ofReal c), mul_assoc (volume B), ← mul_assoc (volume B)⁻¹,
    ENNReal.inv_mul_cancel hB0 hBt, one_mul]
  exact mul_le_mul_left hCr _

/-- **Small cubes control the ball** (Section 11). There is `C = C(d)` such that for all
`s > 0` and `m ∈ ℕ`, `m ≥ 1`, with `S = m s`: if `s ‖f‖_{L̲^q(Q)} ≤ D` on every cube
`Q = cube y s` with `y = x + (s/2) k`, `|k_i| ≤ 12 m`, then
`S ‖f‖_{L̲^q(B_{6S}(x))} ≤ C m D`. -/
theorem trialCap_ball_norm_of_cubes (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (s : ℝ), 0 < s → ∀ m : ℕ, 1 ≤ m →
      ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ∞ → ∀ (f : Vec d → Vec d),
      VecMemLp q (eBall x (6 * ((m : ℝ) * s))) f →
      ∀ D : ℝ, 0 ≤ D →
      (∀ k : Fin d → ℤ, (∀ i, |k i| ≤ 12 * (m : ℤ)) →
        VecMemLp q (cube (x + (s / 2) • fun i => (k i : ℝ)) s) f ∧
        ENNReal.ofReal s * vecAvgLpNorm q (cube (x + (s / 2) • fun i => (k i : ℝ)) s) f ≤
          ENNReal.ofReal D) →
      ENNReal.ofReal ((m : ℝ) * s) * vecAvgLpNorm q (eBall x (6 * ((m : ℝ) * s))) f ≤
        ENNReal.ofReal (C * m * D) := by
  let V1 := (volume (eBall (0 : Vec d) 1)).toReal
  have hV1 : 0 < V1 :=
    ENNReal.toReal_pos (volume_eBall_pos _ one_pos) (volume_eBall_ne_top _ _)
  let C := max 1 ((25 / 6 : ℝ) ^ d / V1)
  have hC : 0 < C := lt_max_of_lt_left one_pos
  refine ⟨C, hC, fun x s hs m hm q hq hqt f hf D hD hcube => ?_⟩
  classical
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set S := (m : ℝ) * s with hSdef
  have hS : 0 < S := mul_pos (zero_lt_one.trans_le hmr) hs
  let c : (Fin d → ℤ) → Vec d := fun k => x + (s / 2) • fun i => (k i : ℝ)
  let t : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-(12 * (m : ℤ))) (12 * (m : ℤ))
  have ht : ∀ k ∈ t, ∀ i, |k i| ≤ 12 * (m : ℤ) := fun k hk i =>
    abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i))
  have hvolQ : ∀ y : Vec d, volume (cube y s) = ENNReal.ofReal (s ^ d) := by
    intro y
    unfold cube
    rw [Real.volume_pi_Ioo, show (fun i : Fin d => ENNReal.ofReal
      (y i + s / 2 - (y i - s / 2))) = fun _ => ENNReal.ofReal s from
      funext fun i => by congr 1; ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hs.le]
  have hQ0 : ∀ y : Vec d, volume (cube y s) ≠ 0 := fun y => by
    rw [hvolQ]
    exact (ENNReal.ofReal_pos.mpr (pow_pos hs d)).ne'
  have hQt : ∀ y : Vec d, volume (cube y s) ≠ ∞ := fun y => by
    rw [hvolQ]
    exact ENNReal.ofReal_ne_top
  have h6 : 0 < 6 * S := by positivity
  have hvolB : volume (eBall x (6 * S)) = ENNReal.ofReal ((6 * S) ^ d * V1) := by
    have h := volume_eBall_scale (0 : Vec d) x one_pos h6
    rw [div_one] at h
    rw [h, ENNReal.ofReal_mul (pow_nonneg h6.le d), ENNReal.ofReal_toReal
      (volume_eBall_ne_top _ _)]
  have hcover : eBall x (6 * S) ⊆ ⋃ k ∈ t, cube (c k) s := by
    intro y hy
    have hy' : vecEuclideanNorm (y - x) < 6 * S := hy
    have hi : ∀ i, |y i - x i| < 6 * S := fun i =>
      ((norm_le_pi_norm (y - x) i).trans (norm_le_vecEuclideanNorm (y - x))).trans_lt hy'
    let k : Fin d → ℤ := fun i => round (2 * (y i - x i) / s)
    have hk : ∀ i, |2 * (y i - x i) / s - k i| ≤ 1 / 2 := fun i => abs_sub_round _
    have hdiff : ∀ i, |y i - (x i + s / 2 * (k i : ℝ))| < s / 2 := by
      intro i
      have he : y i - (x i + s / 2 * (k i : ℝ)) =
          s / 2 * (2 * (y i - x i) / s - k i) := by
        field_simp
        ring
      rw [he, abs_mul, abs_of_pos (half_pos hs)]
      exact (mul_le_mul_of_nonneg_left (hk i) (half_pos hs).le).trans_lt
        (by linarith only [hs])
    have hkt : k ∈ t := by
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp ?_)
      have h1 : |2 * (y i - x i) / s| < 12 * (m : ℝ) := by
        rw [abs_div, abs_mul, abs_two, abs_of_pos hs, div_lt_iff₀ hs]
        have h := hi i
        rw [hSdef] at h
        linarith only [h]
      have h2 : |(k i : ℝ)| < 12 * (m : ℝ) + 1 := by
        have h := abs_sub_abs_le_abs_sub (k i : ℝ) (2 * (y i - x i) / s)
        rw [abs_sub_comm (k i : ℝ)] at h
        linarith only [h, hk i, h1]
      have h3 : |k i| < 12 * (m : ℤ) + 1 := by exact_mod_cast h2
      omega
    refine mem_iUnion₂.mpr ⟨k, hkt, fun i _ => ?_⟩
    have h := abs_lt.mp (hdiff i)
    change y i ∈ Ioo (x i + s / 2 * (k i : ℝ) - s / 2) (x i + s / 2 * (k i : ℝ) + s / 2)
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hcard : (t.card : ℝ) ≤ (25 * (m : ℝ)) ^ d := by
    have h : t.card = (24 * m + 1) ^ d := by
      simp only [t, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      omega
    rw [h]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hmr]) d
  have hvol : ∑ k ∈ t, volume (cube (c k) s) ≤
      ENNReal.ofReal C * volume (eBall x (6 * S)) := by
    rw [Finset.sum_congr rfl fun k _ => hvolQ (c k), Finset.sum_const, nsmul_eq_mul,
      hvolB, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      (t.card : ℝ) * s ^ d ≤ (25 * (m : ℝ)) ^ d * s ^ d :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg hs.le d)
      _ = (25 / 6 : ℝ) ^ d / V1 * ((6 * S) ^ d * V1) := by
        rw [← mul_pow, show 25 * (m : ℝ) * s = 25 / 6 * (6 * S) by rw [hSdef]; ring, mul_pow]
        field_simp
      _ ≤ C * ((6 * S) ^ d * V1) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (pow_nonneg h6.le d) hV1.le)
  have hmeas : ∀ U : Set (Vec d), VecMemLp q U f →
      AEStronglyMeasurable (fun y => vecEuclideanNorm (f y)) (volume.restrict U) :=
    fun U h => continuous_vecEuclideanNorm.comp_aestronglyMeasurable
      (AEMeasurable.of_eval fun j => (h j).aemeasurable).aestronglyMeasurable
  have hnorm : avgLpNorm q (eBall x (6 * S)) (fun y => vecEuclideanNorm (f y)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (D / s) := by
    refine trialCap_avgLpNorm_le_of_pieces t (volume_eBall_pos x h6) (volume_eBall_ne_top _ _)
      (fun k _ => hQ0 (c k)) (fun k _ => hQt (c k)) hcover (le_max_left _ _) hvol hq hqt
      (hmeas _ hf) (fun k hk => hmeas _ (hcube k (ht k hk)).1) fun k hk => ?_
    have h := (hcube k (ht k hk)).2
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hs).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h
  refine (mul_le_mul_right hnorm _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul hS.le]
  congr 1
  rw [hSdef]
  field_simp

end IsotropicDrift.Construction

end
