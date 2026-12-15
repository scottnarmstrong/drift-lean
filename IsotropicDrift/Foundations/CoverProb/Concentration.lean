/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Probability.Independence.Basic
import IsotropicDrift.Foundations.CoverProb.BlockMoment
import IsotropicDrift.Foundations.CoverProb.ScaleSum
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance

/-!
# Concentration across stages

The block average estimate in Section 15.
-/

public section

namespace IsotropicDrift.CoverProb

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem stage_exponent_eq {d : ℕ} {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (j : ℕ) :
    S.mShifted j = Scales.exponent (K.tau α) S.mBase j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ScaleParameters.mShifted, Scales.exponent, ih]

private theorem stage_radius_bounds {d : ℕ} {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (k : ℕ) :
    3 * S.r k ≤ S.r (k + 1) ∧ S.r (k + 1) ≤ 3 * S.r k ^ (1 + K.tau α / 2) := by
  have ht := K.tau_pos S.one_lt_alpha
  simp only [ScaleParameters.r, ScaleParameters.m, stage_exponent_eq]
  change 3 * Scales.radius (K.tau α) S.mBase (k + 2) ≤
      Scales.radius (K.tau α) S.mBase ((k + 2) + 1) ∧ _
  refine ⟨?_, Scales.radius_growth ht.le _⟩
  unfold Scales.radius
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num)
    (Scales.exponent_strictMono ht S.one_le_mBase (Nat.lt_succ_self _))

private theorem lpNorm_center_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℝ≥0∞} (hq : 1 ≤ q) {X : Ω → ℝ} (hX : MemLp X q P) :
    lpNorm (fun ω => X ω - ∫ η, X η ∂P) q P ≤ 2 * lpNorm X q P := by
  have hmean : ‖∫ η, X η ∂P‖ ≤ lpNorm X q P := calc
    _ ≤ ∫ η, ‖X η‖ ∂P := norm_integral_le_integral_norm _
    _ = lpNorm X 1 P := (lpNorm_one_eq_integral_norm hX.aestronglyMeasurable).symm
    _ ≤ _ := ENNReal.toReal_mono hX.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hq)
  calc
    _ ≤ lpNorm X q P + lpNorm (fun _ : Ω => ∫ η, X η ∂P) q P := lpNorm_sub_le hX hq
    _ ≤ _ := by
      rw [lpNorm_const (ne_zero_of_lt (zero_lt_one.trans_le hq)) (IsProbabilityMeasure.ne_zero P)]
      simp only [probReal_univ, Real.one_rpow, mul_one, two_mul]
      exact add_le_add_right hmean _

private theorem lpNorm_div_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ≥0∞} (F : Ω → ℝ) {x : ℝ} (hx : 0 < x) :
    lpNorm (fun ω => F ω / x) q P = lpNorm F q P / x := by
  simp only [div_eq_inv_mul (b := x)]
  change lpNorm (x⁻¹ • F) q P = _
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx.le),
    mul_comm]

private theorem normalized_colour_factor {d : ℕ} {m v : ℕ} {L r : ℝ}
    (hm : (m : ℝ) = L ^ d) (hL : 0 < L) (hr : 0 < r) (hv : v ≤ m)
    (hv' : (v : ℝ) ≤ (27 * r) ^ d) :
    (Real.sqrt v * Real.sqrt m) / m ≤ (27 : ℝ) ^ ((d : ℝ) / 2) *
      min 1 ((r / L) ^ ((d : ℝ) / 2)) := by
  have hm' : 0 < (m : ℝ) := hm ▸ pow_pos hL d
  have hs : 0 < Real.sqrt m := Real.sqrt_pos_of_pos hm'
  have hA : (Real.sqrt v * Real.sqrt m) / m = Real.sqrt v / Real.sqrt m := by
    apply (div_eq_div_iff hm'.ne' hs.ne').2
    rw [mul_assoc, Real.mul_self_sqrt hm'.le]
  rw [hA, mul_min_of_nonneg _ _ (by positivity), le_min_iff]
  constructor
  · rw [mul_one]
    exact ((div_le_one hs).2 (Real.sqrt_le_sqrt (by exact_mod_cast hv))).trans
      (Real.one_le_rpow (by norm_num) (by positivity))
  · calc
      _ ≤ Real.sqrt ((27 * r) ^ d) / Real.sqrt m :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hv') hs.le
      _ = _ := by
        rw [hm, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hL.le]
        rw [← Real.div_rpow (by positivity) (by positivity)]
        rw [show (27 * r) / L = 27 * (r / L) by ring, Real.mul_rpow (by norm_num) (by positivity)]
        ring_nf

private theorem block_length_lower {τ D : ℝ} (hτ : 0 < τ) (hD : 1 ≤ D) :
    D ^ (τ / 2) / 3 ≤ (3 : ℝ) ^ ⌊(τ / 2) * (Real.log D / Real.log 3)⌋₊ := by
  let t := (τ / 2) * (Real.log D / Real.log 3)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hDp := zero_lt_one.trans_le hD
  have hpow : D ^ (τ / 2) = (3 : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos hDp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1
    dsimp [t]
    field_simp
  have htf : t ≤ (⌊t⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  rw [hpow, div_le_iff₀ (by norm_num)]
  change (3 : ℝ) ^ t ≤ 3 ^ ⌊t⌋₊ * 3
  rw [← pow_succ, ← Real.rpow_natCast, Nat.cast_succ]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) htf

/-- The L^q estimate of Section 15, for the array of integrals of
either power of the density over the unit cells of one block. The index finset
represents the L_D^d unit cells. The mean hypothesis is stationarity (A1 and
H1 at Section 3). The signed increments have the absolute-increment bound (Section 15).
The class count and independence are those of the residue classes modulo
27 r_(k+1) in Section 15, using locality (H1 at Section 3) and (A3). -/
theorem block_concentration {d : ℕ} (K : DimensionalConstants d) (hd : 3 ≤ d)
    {α : ℝ} (hα : 1 < α) :
    let τ := K.tau α
    let q : ℕ := 2 * ⌈48000 * (d : ℝ) / τ ^ 2⌉₊
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : ScaleParameters K α) (D : ℝ), 1 ≤ D →
      let L : ℝ := (3 : ℝ) ^ ⌊(τ / 2) * (Real.log D / Real.log 3)⌋₊
      ∀ {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        [DecidableEq κ] (s : Finset ι) (colour : ℕ → ι → κ) (X : ℕ → ι → Ω → ℝ)
        (m : ℕ → ℝ) (n : ℕ), (s.card : ℝ) = L ^ d →
        (∀ k i, Measurable (X k i)) → (∀ k i, Integrable (X k i) P) →
        (∀ k i, (∫ ω, X k i ω ∂P) = m k) → (∀ i ω, X 0 i ω = 1) →
        (∀ k < n, (↑(s.image (colour k)).card : ℝ) ≤ (27 * S.r (k + 1)) ^ d) →
        (∀ k < n, ∀ i ∈ s, MemLp (fun ω => X (k + 1) i ω - X k i ω) q P) →
        (∀ k < n, ∀ i ∈ s, lpNorm (fun ω => X (k + 1) i ω - X k i ω) q P ≤
          S.r k ^ (K.delta1 α - τ)) →
        (∀ k < n, ∀ c ∈ s.image (colour k),
          iIndepFun (fun i : (s.filter (fun i => colour k i = c)) =>
            fun ω => X (k + 1) i ω - X k i ω) P) →
        MemLp (fun ω => (∑ i ∈ s, X n i ω) / s.card - m n) q P ∧
        lpNorm (fun ω => (∑ i ∈ s, X n i ω) / s.card - m n) q P ≤ C * D ^ (-3 * τ ^ 2 / 8) := by
  dsimp only
  let τ := K.tau α
  let q : ℕ := 2 * ⌈48000 * (d : ℝ) / τ ^ 2⌉₊
  let ν := (τ - K.delta1 α) / (1 + τ / 2)
  let β := (d : ℝ) / 2
  have ht := K.tau_pos hα
  have htmax : τ ≤ 1 / 128 := K.tau_bounds.1
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ : 0 < K.delta1 α := by rw [K.delta1_eq]; exact div_pos ht (by positivity)
  have hδ' : K.delta1 α ≤ τ / 8 := by
    rw [K.delta1_eq]
    exact div_le_div_of_nonneg_left ht.le (by norm_num) (by linarith only [hd'])
  have hdiv : 0 < 1 + τ / 2 := by positivity
  have hνlo : (3 / 4 : ℝ) * τ ≤ ν := by
    apply (le_div_iff₀ hdiv).2
    have hh := mul_le_mul_of_nonneg_left htmax ht.le
    nlinarith only [hh, hδ', ht]
  have hνhi : ν ≤ τ := by
    apply (div_le_iff₀ hdiv).2
    nlinarith only [sq_nonneg τ, hδ]
  have hν : 0 < ν := (by positivity : 0 < (3 / 4 : ℝ) * τ).trans_le hνlo
  have hβ : ν < β := by dsimp [β]; linarith only [hνhi, htmax, hd']
  have hq : 1 ≤ q := by
    have hq₀ : 0 < ⌈48000 * (d : ℝ) / τ ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    dsimp [q]
    omega
  have hq' : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hq
  obtain ⟨C₁, hC₁, hmoment⟩ := exists_coloured_sum_bound q
    ⟨⌈48000 * (d : ℝ) / τ ^ 2⌉₊, by dsimp [q]; omega⟩ hq
  obtain ⟨C₂, hC₂, hsum⟩ := sum_block_factors hν hβ
  let C₃ := 6 * C₁ * (27 : ℝ) ^ β
  have hC₃ : 0 < C₃ := by positivity
  refine ⟨C₃ * C₂ * (3 : ℝ) ^ ν, by positivity, ?_⟩
  intro S D hD Ω ι κ _ P _ _ s colour X m n hcard hmeas hint hmean hzero hcount hmem hinc hind
  let L : ℝ := (3 : ℝ) ^ ⌊(τ / 2) * (Real.log D / Real.log 3)⌋₊
  have hL : 0 < L := by dsimp [L]; positivity
  have hs : s.Nonempty := card_pos.mp (by exact_mod_cast (hcard ▸ pow_pos hL d : 0 < (s.card : ℝ)))
  have hr (k : ℕ) : 0 < S.r k := by unfold ScaleParameters.r; positivity
  have hg (k : ℕ) : 3 * S.r (k + 1) ≤ S.r (k + 1 + 1) := (stage_radius_bounds S _).1
  let I := fun k i ω => X (k + 1) i ω - X k i ω
  let Y := fun k i ω => I k i ω - ∫ η, I k i η ∂P
  let Z := fun k ω => (∑ i ∈ s, Y k i ω) / (s.card : ℝ)
  have hYmem k (hk : k < n) i (hi : i ∈ s) : MemLp (Y k i) q P :=
    (hmem k hk i hi).sub (memLp_const _)
  have hZmem k (hk : k < n) : MemLp (Z k) q P := by
    dsimp only [Z]
    simp only [div_eq_inv_mul (b := (s.card : ℝ))]
    change MemLp ((s.card : ℝ)⁻¹ • (fun ω => ∑ i ∈ s, Y k i ω)) q P
    exact (memLp_finsetSum s (fun i hi => hYmem k hk i hi)).const_smul (s.card : ℝ)⁻¹
  have hnorm k (hk : k < n) :
      lpNorm (Z k) q P ≤ C₃ * (S.r (k + 1) ^ (-ν) * min 1 ((S.r (k + 1) / L) ^ β)) := by
    have hY i : Measurable (Y k i) := ((hmeas _ _).sub (hmeas _ _)).sub measurable_const
    have hzero' i : (∫ ω, Y k i ω ∂P) = 0 := by
      change (∫ ω, I k i ω - (∫ η, I k i η ∂P) ∂P) = 0
      have hh : Integrable (I k i) P := (hint _ _).sub (hint _ _)
      rw [integral_sub hh (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self]
    have hb i (hi : i ∈ s) : lpNorm (Y k i) q P ≤ 2 * S.r k ^ (K.delta1 α - τ) :=
      (lpNorm_center_le hq' (hmem k hk i hi)).trans
        (mul_le_mul_of_nonneg_left (hinc k hk i hi) (by norm_num))
    have hind' c (hc : c ∈ s.image (colour k)) :
        iIndepFun (fun i : (s.filter (fun i => colour k i = c)) => Y k i) P :=
      (hind k hk c hc).comp (fun i t => t - ∫ η, I k i η ∂P)
        (fun _ => measurable_id.sub measurable_const)
    have hmom := hmoment s (colour k) (Y k) (2 * S.r k ^ (K.delta1 α - τ))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (hr k).le _)) hY (hYmem k hk)
      (fun i _ => hzero' i) hb hind'
    have hf := normalized_colour_factor hcard hL (hr (k + 1)) card_image_le (hcount k hk)
    have hcardpos : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
    have hpow : S.r k ^ (K.delta1 α - τ) ≤ 3 * S.r (k + 1) ^ (-ν) := by
      have h := Real.rpow_le_rpow_of_nonpos (hr (k + 1)) (stage_radius_bounds S k).2 (neg_nonpos.mpr hν.le)
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (hr k).le _), ← Real.rpow_mul (hr k).le,
        show (1 + K.tau α / 2) * -ν = K.delta1 α - τ by dsimp [ν, τ]; field_simp; ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)] at h
      have h' : S.r k ^ (K.delta1 α - τ) ≤ (3 : ℝ) ^ ν * S.r (k + 1) ^ (-ν) := by
        rw [inv_mul_eq_div] at h
        exact ((div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) ν)).1 h).trans_eq
          (mul_comm _ _)
      exact h'.trans (mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (show ν ≤ 1 by linarith only [hνhi, htmax])).trans_eq (Real.rpow_one 3))
          (Real.rpow_nonneg (hr _).le _))
    let b := min 1 ((S.r (k + 1) / L) ^ β)
    have hb₀ : 0 ≤ b := le_min zero_le_one (Real.rpow_nonneg (div_nonneg (hr _).le hL.le) _)
    rw [show Z k = fun ω => (∑ i ∈ s, Y k i ω) / (s.card : ℝ) by rfl, lpNorm_div_const _ hcardpos]
    calc
      _ ≤ _ := div_le_div_of_nonneg_right hmom hcardpos.le
      _ = (C₁ * 2) * ((Real.sqrt (s.image (colour k)).card * Real.sqrt s.card) / s.card) *
          S.r k ^ (K.delta1 α - τ) := by ring
      _ ≤ (C₁ * 2) * ((27 : ℝ) ^ β * b) * (3 * S.r (k + 1) ^ (-ν)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity)) hpow
          (Real.rpow_nonneg (hr k).le _) (by positivity)
      _ = _ := by dsimp only [C₃, b]; ring
  have hdecomp := (stationary_block_decomposition s hs X m n hint hmean hzero).2
  have hfun : (fun ω => (∑ i ∈ s, X n i ω) / s.card - m n) = ∑ k ∈ range n, Z k := by
    ext ω
    rw [Finset.sum_apply]
    exact hdecomp ω
  rw [hfun]
  refine ⟨memLp_finsetSum' _ (fun k hk => hZmem k (mem_range.1 hk)), ?_⟩
  calc
    _ ≤ ∑ k ∈ range n, lpNorm (Z k) q P :=
      lpNorm_sum_le (fun k hk => hZmem k (mem_range.1 hk)) hq'
    _ ≤ ∑ k ∈ range n, C₃ * (S.r (k + 1) ^ (-ν) * min 1 ((S.r (k + 1) / L) ^ β)) :=
      sum_le_sum fun k hk => hnorm k (mem_range.1 hk)
    _ ≤ C₃ * (C₂ * L ^ (-ν)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum (fun k => S.r (k + 1)) L (fun k => hr _) hg hL n) hC₃.le
    _ ≤ _ := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity)
        (block_length_lower ht hD) (neg_nonpos.mpr hν.le)
      rw [Real.div_rpow (Real.rpow_nonneg (zero_lt_one.trans_le hD).le _) (by norm_num),
        ← Real.rpow_mul (zero_lt_one.trans_le hD).le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul] at h
      have hdexp : τ / 2 * -ν ≤ -3 * τ ^ 2 / 8 := by
        have hh := mul_le_mul_of_nonneg_left hνlo (half_pos ht).le
        nlinarith only [hh]
      have h' := h.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hD hdexp)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _))
      calc
        _ ≤ C₃ * (C₂ * (D ^ (-3 * τ ^ 2 / 8) * (3 : ℝ) ^ ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' hC₂.le) hC₃.le
        _ = _ := by ring

end IsotropicDrift.CoverProb
