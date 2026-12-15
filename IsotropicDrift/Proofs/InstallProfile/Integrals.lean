/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import PDEFoundation.Measure.BallVolume
import IsotropicDrift.Proofs.InstallProfile.Norms
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Singular integrals over Euclidean balls

The integrals of powers of `|x - y|` used for the near field and the far field of the
primitive (Section 13): over a ball for an integrable power, and over an
annulus for the critical power `|x - y|^{-d}`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem installProfile_measurable_dist (x : Vec d) :
    Measurable fun y : Vec d => vecEuclideanNorm (x - y) :=
  (continuous_vecEuclideanNorm.comp (continuous_const.sub continuous_id)).measurable

theorem installProfile_measurableSet_eBall (x : Vec d) (r : ℝ) : MeasurableSet (eBall x r) :=
  (isOpen_lt (continuous_vecEuclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

/-- A dyadic shell about `x` with inner radius `s` and outer radius `t`: the integral of
`|x - y|^{-a}` is at most `s^{-a} |B_t|`. -/
theorem installProfile_shell_le {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (ht : 0 < t)
    (x : Vec d) :
    ∫⁻ y in {y | s ≤ vecEuclideanNorm (x - y) ∧ vecEuclideanNorm (x - y) < t},
        ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-a)) ≤
      ENNReal.ofReal (s ^ (-a) * t ^ d) * volume (euclideanBall (0 : Vec d) 1) := by
  have hm : MeasurableSet
      {y | s ≤ vecEuclideanNorm (x - y) ∧ vecEuclideanNorm (x - y) < t} :=
    (measurableSet_le measurable_const (installProfile_measurable_dist x)).inter
      (measurableSet_lt (installProfile_measurable_dist x) measurable_const)
  have h1 : ∫⁻ y in {y | s ≤ vecEuclideanNorm (x - y) ∧ vecEuclideanNorm (x - y) < t},
      ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-a)) ≤
      ∫⁻ _ in {y | s ≤ vecEuclideanNorm (x - y) ∧ vecEuclideanNorm (x - y) < t},
        ENNReal.ofReal (s ^ (-a)) :=
    setLIntegral_mono' hm fun y hy => ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hs hy.1 (neg_nonpos.mpr ha))
  have hsub : {y | s ≤ vecEuclideanNorm (x - y) ∧ vecEuclideanNorm (x - y) < t} ⊆
      eBall x t := fun y hy => by
    change vecEuclideanNorm (y - x) < t
    rw [vecEuclideanNorm_sub_comm]
    exact hy.2
  refine h1.trans ?_
  rw [setLIntegral_const, ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), mul_assoc,
    ← installProfile_volume_eBall x ht]
  exact mul_le_mul_right (measure_mono hsub) _

/-- The integral of `|x - y|^{-a}` over `B_ρ(x)` when `d - a ≥ 1/2`. -/
theorem installProfile_power_ball {a : ℝ} (ha : 0 ≤ a) (had : (1 / 2 : ℝ) ≤ d - a)
    (x : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ y in eBall x ρ, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-a)) ≤
      ENNReal.ofReal (4 * 2 ^ a * ρ ^ ((d : ℝ) - a)) *
        volume (euclideanBall (0 : Vec d) 1) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, Nat.cast_zero] at had
      linarith only [had, ha]
    · exact h
  let V := volume (euclideanBall (0 : Vec d) 1)
  let S : ℕ → Set (Vec d) := fun k =>
    {y | ρ * (1 / 2) ^ (k + 1) ≤ vecEuclideanNorm (x - y) ∧
      vecEuclideanNorm (x - y) < ρ * (1 / 2) ^ k}
  have hcover : eBall x ρ ⊆ {x} ∪ ⋃ k, S k := by
    intro y hy
    by_cases h : y = x
    · exact Or.inl h
    refine Or.inr (mem_iUnion.mpr ?_)
    have hpos : 0 < vecEuclideanNorm (x - y) := by
      refine (vecEuclideanNorm_nonneg _).lt_of_ne fun h0 => h ?_
      exact (sub_eq_zero.mp (vecEuclideanNorm_eq_zero_iff.mp h0.symm)).symm
    have hex : ∃ k : ℕ, ρ * (1 / 2) ^ (k + 1) ≤ vecEuclideanNorm (x - y) := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hpos hρ)
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨k, ?_⟩
      have h' := mul_lt_mul_of_pos_left hk hρ
      rw [mul_div_cancel₀ _ hρ.ne'] at h'
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hρ.le) h'.le
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, pow_zero, mul_one, vecEuclideanNorm_sub_comm]
      exact hy
    · have h := Nat.find_min hex (Nat.sub_one_lt_of_lt h0)
      rw [Nat.sub_add_cancel h0] at h
      exact not_le.mp h
  have hS (k : ℕ) : ∫⁻ y in S k, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-a)) ≤
      ENNReal.ofReal (2 ^ a * ρ ^ ((d : ℝ) - a) * ((1 / 2) ^ ((d : ℝ) - a)) ^ k) * V := by
    have h2k : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have h2k1 : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    refine (installProfile_shell_le ha (mul_pos hρ h2k1) (mul_pos hρ h2k) x).trans
      (le_of_eq ?_)
    congr 2
    have hh : (0 : ℝ) < 1 / 2 := by norm_num
    have e1 : (ρ * (1 / 2) ^ (k + 1)) ^ (-a) =
        ρ ^ (-a) * (2 ^ a * ((1 / 2 : ℝ) ^ (-a)) ^ k) := by
      rw [Real.mul_rpow hρ.le h2k1.le, pow_succ, Real.mul_rpow h2k.le hh.le,
        ← Real.rpow_natCast_mul hh.le, mul_comm (k : ℝ), Real.rpow_mul_natCast hh.le]
      have e : (1 / 2 : ℝ) ^ (-a) = 2 ^ a := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
      rw [e]
      ring
    have e2 : (ρ * (1 / 2) ^ k) ^ d = ρ ^ (d : ℝ) * (((1 / 2 : ℝ) ^ (d : ℝ)) ^ k) := by
      rw [mul_pow, Real.rpow_natCast, Real.rpow_natCast, ← pow_mul, ← pow_mul, mul_comm k d]
    have e3 : ((1 / 2 : ℝ) ^ ((d : ℝ) - a)) ^ k =
        ((1 / 2 : ℝ) ^ (-a)) ^ k * ((1 / 2 : ℝ) ^ (d : ℝ)) ^ k := by
      rw [← mul_pow, ← Real.rpow_add hh, neg_add_eq_sub]
    have e4 : ρ ^ ((d : ℝ) - a) = ρ ^ (-a) * ρ ^ (d : ℝ) := by
      rw [← Real.rpow_add hρ, neg_add_eq_sub]
    rw [e1, e2, e3, e4]
    ring
  have h0 : volume ({x} : Set (Vec d)) = 0 := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact measure_singleton x
  let q : ℝ := (1 / 2) ^ ((d : ℝ) - a)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq : q ≤ 3 / 4 := by
    have h1 : q ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) had
    refine h1.trans ?_
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hq1 : q < 1 := hq.trans_lt (by norm_num)
  have hA : 0 ≤ 2 ^ a * ρ ^ ((d : ℝ) - a) :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hρ.le _)
  calc
    _ ≤ ∫⁻ y in {x} ∪ ⋃ k, S k, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-a)) :=
      lintegral_mono_set hcover
    _ ≤ (∫⁻ y in {x}, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-a))) +
        ∫⁻ y in ⋃ k, S k, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-a)) :=
      lintegral_union_le _ _ _
    _ ≤ 0 + ∑' k, ENNReal.ofReal (2 ^ a * ρ ^ ((d : ℝ) - a) * q ^ k) * V := by
      refine add_le_add (le_of_eq (setLIntegral_measure_zero _ _ h0)) ?_
      exact (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum hS)
    _ = ENNReal.ofReal (2 ^ a * ρ ^ ((d : ℝ) - a) * (1 - q)⁻¹) * V := by
      rw [zero_add, ENNReal.tsum_mul_right,
        ← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hA (pow_nonneg hq0 k))
          ((summable_geometric_of_lt_one hq0 hq1).mul_left _), tsum_mul_left,
        tsum_geometric_of_lt_one hq0 hq1]
    _ ≤ _ := by
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h4 : (1 - q)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (by linarith only [hq1]) (by norm_num)]
        linarith only [hq]
      refine (mul_le_mul_of_nonneg_left h4 hA).trans (le_of_eq ?_)
      ring

/-- The integral of the critical power `|x - y|^{-d}` over an annulus. -/
theorem installProfile_log_annulus (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Vec d) (a b : ℝ), 0 < a → a ≤ b →
      ∫⁻ y in {y | a ≤ vecEuclideanNorm (x - y) ∧ vecEuclideanNorm (x - y) ≤ b},
          ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-(d : ℝ))) ≤
        ENNReal.ofReal (K * (Real.log (b / a) + 1)) := by
  let V := volume (euclideanBall (0 : Vec d) 1)
  have hVt : V ≠ ⊤ := volume_euclideanBall_ne_top _ zero_le_one
  refine ⟨2 * 2 ^ d * V.toReal, by positivity, fun x a b ha hab => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  let N := ⌊Real.logb 2 (b / a)⌋₊
  have hlog : 0 ≤ Real.logb 2 (b / a) :=
    Real.logb_nonneg one_lt_two ((one_le_div ha).mpr hab)
  have hN : b < a * 2 ^ (N + 1) := by
    have h1 : Real.logb 2 (b / a) < ((N + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (div_pos hb ha), Real.rpow_natCast,
      div_lt_iff₀ ha, mul_comm] at h1
    exact h1
  let S : ℕ → Set (Vec d) := fun k =>
    {y | a * 2 ^ k ≤ vecEuclideanNorm (x - y) ∧ vecEuclideanNorm (x - y) < a * 2 ^ (k + 1)}
  have hcover : {y | a ≤ vecEuclideanNorm (x - y) ∧ vecEuclideanNorm (x - y) ≤ b} ⊆
      ⋃ k : Fin (N + 1), S k := by
    intro y hy
    have hex : ∃ k : ℕ, vecEuclideanNorm (x - y) < a * 2 ^ (k + 1) :=
      ⟨N, hy.2.trans_lt hN⟩
    have hk : Nat.find hex ≤ N := Nat.find_min' hex (hy.2.trans_lt hN)
    refine mem_iUnion.mpr ⟨⟨Nat.find hex, Nat.lt_succ_of_le hk⟩, ?_, Nat.find_spec hex⟩
    change a * 2 ^ Nat.find hex ≤ vecEuclideanNorm (x - y)
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, pow_zero, mul_one]
      exact hy.1
    · have h := Nat.find_min hex (Nat.sub_one_lt_of_lt h0)
      rw [Nat.sub_add_cancel h0] at h
      exact not_lt.mp h
  have hS (k : ℕ) : ∫⁻ y in S k, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-(d : ℝ))) ≤
      ENNReal.ofReal (2 ^ d) * V := by
    have h1 : 0 < a * 2 ^ k := mul_pos ha (by positivity)
    have h2 : 0 < a * 2 ^ (k + 1) := mul_pos ha (by positivity)
    refine (installProfile_shell_le (Nat.cast_nonneg d) h1 h2 x).trans (le_of_eq ?_)
    congr 2
    rw [Real.rpow_neg h1.le, Real.rpow_natCast, pow_succ, ← mul_assoc a, mul_pow _ 2,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h1.ne'), one_mul]
  calc
    _ ≤ ∫⁻ y in ⋃ k : Fin (N + 1), S k,
        ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-(d : ℝ))) := lintegral_mono_set hcover
    _ ≤ ∑' k : Fin (N + 1),
        ∫⁻ y in S k, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-(d : ℝ))) :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' _k : Fin (N + 1), ENNReal.ofReal (2 ^ d) * V :=
      ENNReal.tsum_le_tsum fun k => hS k
    _ = ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * 2 ^ d * V.toReal) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hVt, mul_assoc]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (b / a) + 1) := by
        have h1 : (N : ℝ) ≤ Real.logb 2 (b / a) := Nat.floor_le hlog
        have h2 : Real.logb 2 (b / a) ≤ 2 * Real.log (b / a) := by
          have hl : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
          have h2' : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have := Real.log_two_gt_d9
            linarith only [this]
          rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
          have h := mul_le_mul_of_nonneg_left h2' hl
          linarith only [h]
        push_cast
        linarith only [h1, h2]
      have hV : 0 ≤ (2 : ℝ) ^ d * V.toReal := by positivity
      calc
        _ = ((N + 1 : ℕ) : ℝ) * (2 ^ d * V.toReal) := by ring
        _ ≤ (2 * (Real.log (b / a) + 1)) * (2 ^ d * V.toReal) :=
          mul_le_mul_of_nonneg_right hN2 hV
        _ = _ := by ring

/-- The Cauchy–Schwarz inequality for the integral of a nonnegative function. -/
theorem installProfile_cauchy_schwarz {S : Set (Vec d)} {G : Vec d → ℝ≥0∞}
    (hG : AEMeasurable G (volume.restrict S)) :
    ∫⁻ y in S, G y ≤ volume S ^ (1 / 2 : ℝ) * (∫⁻ y in S, G y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S)
    Real.HolderConjugate.two_two (f := fun _ => 1) (g := G) aemeasurable_const hG
  simpa only [Pi.mul_apply, one_mul, ENNReal.one_rpow, setLIntegral_const] using h

/-- Hölder's inequality against the kernel `|x - y|^{1-d}` (Section 13):
`‖|x - ·|^{1-d}‖_{L^{2d/(2d-1)}(B_ρ(x))} = C ρ^{1/2}`. -/
theorem installProfile_holder_kernel (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Vec d) (ρ : ℝ), 0 < ρ → ∀ S : Set (Vec d), S ⊆ eBall x ρ →
      ∀ G : Vec d → ℝ≥0∞, AEMeasurable G (volume.restrict S) →
        ∫⁻ y in S, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ))) * G y ≤
          ENNReal.ofReal (K * Real.sqrt ρ) *
            (∫⁻ y in S, G y ^ (2 * (d : ℝ))) ^ (1 / (2 * (d : ℝ))) := by
  let V := volume (euclideanBall (0 : Vec d) 1)
  have hVt : V ≠ ⊤ := volume_euclideanBall_ne_top _ zero_le_one
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let q : ℝ := 2 * d / (2 * d - 1)
  have h2d1 : (0 : ℝ) < 2 * d - 1 := by linarith only [hdr]
  have h2d : (0 : ℝ) < 2 * d := by linarith only [hdr]
  have hq0 : 0 < q := div_pos h2d h2d1
  have hconj : q.HolderConjugate (2 * d) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div h2d1).mpr (by linarith only), ?_⟩
    simp only [q, inv_div]
    field_simp
    ring
  let a : ℝ := ((d : ℝ) - 1) * q
  have ha : 0 ≤ a := mul_nonneg (by linarith only [hdr]) hq0.le
  have hda : (d : ℝ) - a = d / (2 * d - 1) := by
    simp only [a, q]
    rw [eq_div_iff h2d1.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ h2d1.ne']
    ring
  have had : (1 / 2 : ℝ) ≤ d - a := by
    rw [hda, le_div_iff₀ h2d1]
    linarith only [hdr]
  let K : ℝ := (4 * 2 ^ a * V.toReal) ^ (1 / q)
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  refine ⟨K, hK, fun x ρ hρ S hS G hG => ?_⟩
  have hkm : AEMeasurable
      (fun y => ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ))))
      (volume.restrict S) :=
    (((installProfile_measurable_dist x).pow_const _).ennreal_ofReal).aemeasurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hconj hkm hG
  simp only [Pi.mul_apply] at h
  refine h.trans (mul_le_mul_left ?_ _)
  have hpow (y : Vec d) :
      ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ))) ^ q =
        ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (-a)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg (vecEuclideanNorm_nonneg _) _) hq0.le,
      ← Real.rpow_mul (vecEuclideanNorm_nonneg _)]
    congr 2
    simp only [a]
    ring
  have hI : ∫⁻ y in S, ENNReal.ofReal (vecEuclideanNorm (x - y) ^ (1 - (d : ℝ))) ^ q ≤
      ENNReal.ofReal (4 * 2 ^ a * V.toReal * ρ ^ ((d : ℝ) - a)) := by
    simp only [hpow]
    refine ((lintegral_mono_set hS).trans
      (installProfile_power_ball ha had x hρ)).trans (le_of_eq ?_)
    change ENNReal.ofReal _ * V = _
    conv_lhs => rw [← ENNReal.ofReal_toReal hVt]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine (ENNReal.rpow_le_rpow hI (div_nonneg zero_le_one hq0.le)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg zero_le_one hq0.le),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ.le _),
    ← Real.rpow_mul hρ.le, Real.sqrt_eq_rpow]
  have he : ((d : ℝ) - a) * (1 / q) = 1 / 2 := by
    rw [hda]
    simp only [q, one_div_div]
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h2d1.ne' h2d.ne') two_ne_zero]
    ring
  rw [he]

end IsotropicDrift.Construction

end
