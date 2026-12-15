/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Measure.BallVolume
import IsotropicDrift.Proofs.InstallProfile.Norms

/-!
# Averaged coverings

The covering arguments of Section 13, in the form of averages over
balls: instead of selecting a family of balls with bounded overlap, one integrates over all
centres, with radius a Lipschitz function of the centre or a constant radius.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The inverse volume of the ball `B_{L y}(y)`, written to be measurable in `y`. -/
noncomputable def installProfileWeight (L : Vec d → ℝ) (y : Vec d) : ℝ≥0∞ :=
  (ENNReal.ofReal (L y ^ d) * volume (euclideanBall (0 : Vec d) 1))⁻¹

theorem installProfileWeight_eq {L : Vec d → ℝ} {y : Vec d} (h : 0 < L y) :
    installProfileWeight L y = (volume (eBall y (L y)))⁻¹ := by
  rw [installProfileWeight, installProfile_volume_eBall y h]

theorem installProfileWeight_measurable {L : Vec d → ℝ} (hL : Measurable L) :
    Measurable (installProfileWeight L) :=
  (((hL.pow_const d).ennreal_ofReal).mul_const _).inv

/-- The balls `B_{L(z)/10}(z)` have a definite share of the weight. -/
private theorem installProfile_one_le_weight {L : Vec d → ℝ} (hLm : Measurable L)
    (hLip : ∀ y z, |L y - L z| ≤ vecEuclideanNorm (y - z) / 1000) {z : Vec d}
    (hz : 0 < L z) :
    1 ≤ ENNReal.ofReal (11 ^ d) *
      ∫⁻ y in eBall z (L z / 10), installProfileWeight L y := by
  let V := volume (euclideanBall (0 : Vec d) 1)
  have hV0 : V ≠ 0 := (volume_euclideanBall_pos _ one_pos).ne'
  have hVt : V ≠ ⊤ := volume_euclideanBall_ne_top _ zero_le_one
  have h10 : 0 < L z / 10 := by positivity
  let c : ℝ≥0∞ := (ENNReal.ofReal ((1.001 * L z) ^ d) * V)⁻¹
  have hlow : ∀ y ∈ eBall z (L z / 10), c ≤ installProfileWeight L y := by
    intro y hy
    change vecEuclideanNorm (y - z) < L z / 10 at hy
    have h := abs_le.mp (hLip y z)
    have h1 : L y ≤ 1.001 * L z := by linarith only [h.2, hy, hz]
    have h0 : 0 ≤ L y := by linarith only [h.1, hy, hz]
    refine ENNReal.inv_le_inv.mpr ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 h1 d)) _
  have hint : c * volume (eBall z (L z / 10)) ≤
      ∫⁻ y in eBall z (L z / 10), installProfileWeight L y := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono (installProfileWeight_measurable hLm) hlow
  refine le_trans ?_ (mul_le_mul_right hint _)
  have hpos : (0 : ℝ) < (1.001 * L z) ^ d := pow_pos (by positivity) _
  have e : c * volume (eBall z (L z / 10)) =
      ENNReal.ofReal ((L z / 10) ^ d / (1.001 * L z) ^ d) := by
    rw [installProfile_volume_eBall z h10]
    simp only [c]
    change (ENNReal.ofReal _ * V)⁻¹ * (ENNReal.ofReal _ * V) = _
    rw [ENNReal.mul_inv (Or.inr hVt) (Or.inr hV0), ENNReal.ofReal_div_of_pos hpos,
      div_eq_mul_inv, mul_mul_mul_comm, ENNReal.inv_mul_cancel hV0 hVt, mul_one,
      mul_comm]
    exact (div_eq_mul_inv _ _).symm
  rw [e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_pow, ← mul_pow]
  refine one_le_pow₀ ?_
  rw [show L z / 10 / (1.001 * L z) = 1 / 10.01 by
    field_simp
    ring]
  norm_num

/-- **Averaged covering for a countable family**: each quantity `I i` attached to an anchor
`z i` is recovered from its average over the balls `B_{L(z_i)/10}(z_i)`. -/
theorem installProfile_average_family {ι : Type*} [Countable ι] {L : Vec d → ℝ}
    (hLm : Measurable L) (hLip : ∀ y z, |L y - L z| ≤ vecEuclideanNorm (y - z) / 1000)
    (z : ι → Vec d) (hz : ∀ i, 0 < L (z i)) (I : ι → ℝ≥0∞) :
    ∑' i, I i ≤ ENNReal.ofReal (11 ^ d) * ∫⁻ y, installProfileWeight L y *
      ∑' i, (eBall (z i) (L (z i) / 10)).indicator (fun _ => I i) y := by
  have hm (i : ι) : Measurable fun y => installProfileWeight L y *
      (eBall (z i) (L (z i) / 10)).indicator (fun _ => I i) y :=
    (installProfileWeight_measurable hLm).mul (measurable_const.indicator
      (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet)
  have hi (i : ι) : I i ≤ ENNReal.ofReal (11 ^ d) * ∫⁻ y, installProfileWeight L y *
      (eBall (z i) (L (z i) / 10)).indicator (fun _ => I i) y := by
    have hmeas : MeasurableSet (eBall (z i) (L (z i) / 10)) :=
      (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    have e : ∫⁻ y, installProfileWeight L y *
        (eBall (z i) (L (z i) / 10)).indicator (fun _ => I i) y =
        (∫⁻ y in eBall (z i) (L (z i) / 10), installProfileWeight L y) * I i := by
      rw [← lintegral_mul_const _ (installProfileWeight_measurable hLm),
        ← lintegral_indicator hmeas]
      refine lintegral_congr fun y => ?_
      by_cases h : y ∈ eBall (z i) (L (z i) / 10)
      · simp only [indicator_of_mem h]
      · simp only [indicator_of_notMem h, mul_zero]
    rw [e, ← mul_assoc]
    exact le_mul_of_one_le_left' (installProfile_one_le_weight hLm hLip (hz i))
  refine (ENNReal.tsum_le_tsum hi).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun i => (hm i).aemeasurable]
  congr 1
  exact lintegral_congr fun y => ENNReal.tsum_mul_left

/-- **Averaged covering for an integral**: the integral over `F` is recovered from the
integrals over the sets `F ∩ {z | |y - z| < L(z)/10}`. -/
theorem installProfile_average_integral {L : Vec d → ℝ} (hLm : Measurable L)
    (hLip : ∀ y z, |L y - L z| ≤ vecEuclideanNorm (y - z) / 1000) {F : Set (Vec d)}
    (hpos : ∀ z ∈ F, 0 < L z) {h : Vec d → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ z in F, h z ≤ ENNReal.ofReal (11 ^ d) * ∫⁻ y, installProfileWeight L y *
      ∫⁻ z in F ∩ {z | vecEuclideanNorm (y - z) < L z / 10}, h z := by
  let N : Set (Vec d × Vec d) := {q | vecEuclideanNorm (q.2 - q.1) < L q.1 / 10}
  have hN : MeasurableSet N := by
    refine measurableSet_lt ?_ ((hLm.comp measurable_fst).div_const _)
    exact (continuous_vecEuclideanNorm.comp
      (continuous_snd.sub continuous_fst)).measurable
  let f : Vec d → Vec d → ℝ≥0∞ := fun z y =>
    N.indicator (fun q => installProfileWeight L q.2 * h q.1) (z, y)
  have hf : Measurable (Function.uncurry f) :=
    (((installProfileWeight_measurable hLm).comp measurable_snd).mul
      (hh.comp measurable_fst)).indicator hN
  have hpt : ∀ z ∈ F, h z ≤ ENNReal.ofReal (11 ^ d) * ∫⁻ y, f z y := by
    intro z hz
    have hmeas : MeasurableSet (eBall z (L z / 10)) :=
      (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    have e : ∫⁻ y, f z y =
        (∫⁻ y in eBall z (L z / 10), installProfileWeight L y) * h z := by
      rw [← lintegral_mul_const _ (installProfileWeight_measurable hLm),
        ← lintegral_indicator hmeas]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ eBall z (L z / 10)
      · rw [indicator_of_mem hy]
        exact indicator_of_mem (show (z, y) ∈ N from hy) _
      · rw [indicator_of_notMem hy]
        exact indicator_of_notMem (show (z, y) ∉ N from hy) _
    rw [e, ← mul_assoc]
    exact le_mul_of_one_le_left' (installProfile_one_le_weight hLm hLip (hpos z hz))
  have hI : Measurable fun z => ∫⁻ y, f z y := hf.lintegral_prod_right'
  have h1 : ∫⁻ z in F, h z ≤ ENNReal.ofReal (11 ^ d) * ∫⁻ z in F, ∫⁻ y, f z y := by
    rw [← lintegral_const_mul _ hI]
    exact setLIntegral_mono (hI.const_mul _) hpt
  refine h1.trans (mul_le_mul_right (le_of_eq ?_) _)
  rw [lintegral_lintegral_swap hf.aemeasurable]
  refine lintegral_congr fun y => ?_
  have hmeas : MeasurableSet {z | vecEuclideanNorm (y - z) < L z / 10} :=
    measurableSet_lt (continuous_vecEuclideanNorm.comp
      (continuous_const.sub continuous_id)).measurable (hLm.div_const _)
  rw [← lintegral_const_mul _ hh, inter_comm,
    ← setLIntegral_indicator hmeas]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ {z | vecEuclideanNorm (y - z) < L z / 10}
  · rw [indicator_of_mem hz]
    exact indicator_of_mem (show (z, y) ∈ N from hz) _
  · rw [indicator_of_notMem hz]
    exact indicator_of_notMem (show (z, y) ∉ N from hz) _

/-- **Averaged covering at a constant radius** (Section 13). If the integral
over `A ∩ B_ρ(y)` is at most `M` for every `y` in a set `N` containing the balls `B_ρ(z)`,
`z ∈ A`, then the integral over `A` is at most `|N| |B_ρ|^{-1} M`. -/
theorem installProfile_average_fixed {ρ : ℝ} (hρ : 0 < ρ) {A N : Set (Vec d)}
    (hN : MeasurableSet N) (hAN : ∀ z ∈ A, eBall z ρ ⊆ N)
    {h : Vec d → ℝ≥0∞} (hh : Measurable h) {M : ℝ≥0∞}
    (hM : ∀ y ∈ N, ∫⁻ z in A ∩ eBall y ρ, h z ≤ M) :
    ∫⁻ z in A, h z ≤ (volume (eBall (0 : Vec d) ρ))⁻¹ * (M * volume N) := by
  let B := volume (eBall (0 : Vec d) ρ)
  have hB0 : B ≠ 0 := (installProfile_volume_eBall_pos _ hρ).ne'
  have hBt : B ≠ ⊤ := installProfile_volume_eBall_ne_top _ hρ
  have hvol (z : Vec d) : volume (eBall z ρ) = B := by
    simp only [B]
    rw [installProfile_volume_eBall z hρ, installProfile_volume_eBall 0 hρ]
  let D : Set (Vec d × Vec d) := {q | vecEuclideanNorm (q.2 - q.1) < ρ}
  have hD : MeasurableSet D :=
    measurableSet_lt (continuous_vecEuclideanNorm.comp
      (continuous_snd.sub continuous_fst)).measurable measurable_const
  let f : Vec d → Vec d → ℝ≥0∞ := fun z y => D.indicator (fun q => h q.1) (z, y)
  have hf : Measurable (Function.uncurry f) := (hh.comp measurable_fst).indicator hD
  have hball (z : Vec d) : MeasurableSet (eBall z ρ) :=
    (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  have h1 : (∫⁻ z in A, h z) * B = ∫⁻ z in A, ∫⁻ y, f z y := by
    rw [← lintegral_mul_const _ hh]
    refine lintegral_congr fun z => ?_
    rw [← hvol z, ← setLIntegral_const, ← lintegral_indicator (hball z)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ eBall z ρ
    · rw [indicator_of_mem hy]
      exact (indicator_of_mem (show (z, y) ∈ D from hy) (fun q => h q.1)).symm
    · rw [indicator_of_notMem hy]
      exact (indicator_of_notMem (show (z, y) ∉ D from hy) (fun q => h q.1)).symm
  have h2 : ∫⁻ z in A, ∫⁻ y, f z y ≤ M * volume N := by
    rw [lintegral_lintegral_swap hf.aemeasurable, ← setLIntegral_const,
      ← lintegral_indicator hN]
    refine lintegral_mono fun y => ?_
    have e : ∫⁻ z in A, f z y = ∫⁻ z in A ∩ eBall y ρ, h z := by
      have hm : MeasurableSet (eBall y ρ) := hball y
      rw [inter_comm, ← setLIntegral_indicator hm]
      refine lintegral_congr fun z => ?_
      have hiff : (z, y) ∈ D ↔ z ∈ eBall y ρ := by
        change vecEuclideanNorm (y - z) < ρ ↔ vecEuclideanNorm (z - y) < ρ
        rw [vecEuclideanNorm_sub_comm]
      by_cases hz : z ∈ eBall y ρ
      · rw [indicator_of_mem hz]
        exact indicator_of_mem (hiff.mpr hz) (fun q => h q.1)
      · rw [indicator_of_notMem hz]
        exact indicator_of_notMem (fun h' => hz (hiff.mp h')) (fun q => h q.1)
    by_cases hy : y ∈ N
    · rw [indicator_of_mem hy, e]
      exact hM y hy
    · rw [indicator_of_notMem hy, e]
      have hempty : A ∩ eBall y ρ = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun z hz => hy (hAN z hz.1 ?_)
        change vecEuclideanNorm (y - z) < ρ
        rw [vecEuclideanNorm_sub_comm]
        exact hz.2
      rw [hempty]
      simp
  rw [← h1] at h2
  calc
    _ = B⁻¹ * ((∫⁻ z in A, h z) * B) := by
      rw [mul_comm (∫⁻ z in A, h z), ← mul_assoc, ENNReal.inv_mul_cancel hB0 hBt, one_mul]
    _ ≤ _ := mul_le_mul_right h2 _

end IsotropicDrift.Construction

end
