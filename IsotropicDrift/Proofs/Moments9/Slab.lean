/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.EBall
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A slab removes little of a Euclidean ball (Section 14)

"... and less than `.05` to the fills of each of the at most two sparse children `u` receiving the
point, which lie by (b) in slabs `π₁⁻¹(π₁ Σ₀(u))` of total width `1.5 m(u) r_{h-1}`."

`mom9_volume_ball_slab`: the part of the Euclidean ball `B_s(y)` of `ℝ^d` whose first coordinate
lies in a set of length at most `w` has volume at most `(w √d / (1.2 s)) |B_s(y)|`. The sections of
the ball orthogonal to the first axis have at most the area `A` of the central one, and for
`|t - y₀| < s/√d` at least the area `(1 - 1/d)^{(d-1)/2} A ≥ .6 A`.
-/

public section

open MeasureTheory Set PDE
open scoped ENNReal

namespace IsotropicDrift.Proofs.Moments9

/-- The open ball of squared radius `q` of `ℝ^n`. -/
@[expose] def mom9Disc (n : ℕ) (q : ℝ) : Set (Fin n → ℝ) := {z | ∑ i, z i ^ 2 < q}

private theorem mom9_isOpen_disc (n : ℕ) (q : ℝ) : IsOpen (mom9Disc n q) :=
  isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const

private theorem mom9_vecNormSq_eq {d : ℕ} (x : Vec d) : vecNormSq x = ∑ i, x i ^ 2 := by
  unfold vecNormSq vecDot
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

/-- A Euclidean ball is the sublevel set of the sum of squares. -/
theorem mom9_mem_eBall_iff {d : ℕ} {y x : Vec d} {s : ℝ} (hs : 0 < s) :
    x ∈ eBall y s ↔ ∑ i, (x i - y i) ^ 2 < s ^ 2 := by
  change vecEuclideanNorm (x - y) < s ↔ _
  rw [vecEuclideanNorm, Real.sqrt_lt' hs, mom9_vecNormSq_eq]
  simp only [Pi.sub_apply]

/-- Euclidean balls are open. -/
theorem mom9_isOpen_eBall {d : ℕ} (y : Vec d) {s : ℝ} (hs : 0 < s) : IsOpen (eBall y s) := by
  have h : eBall y s = {x : Vec d | ∑ i, (x i - y i) ^ 2 < s ^ 2} := by
    ext x
    exact mom9_mem_eBall_iff hs
  rw [h]
  exact isOpen_lt (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).sub continuous_const).pow 2) continuous_const

/-- A Euclidean ball lies in the sup-norm ball of the same radius. -/
theorem mom9_abs_sub_lt_of_mem_eBall {d : ℕ} {y x : Vec d} {s : ℝ} (hs : 0 < s)
    (hx : x ∈ eBall y s) (i : Fin d) : |x i - y i| < s := by
  rw [mom9_mem_eBall_iff hs] at hx
  have h : (x i - y i) ^ 2 < s ^ 2 :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun i => (x i - y i) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hx
  have h' := abs_lt_of_sq_lt_sq h hs.le
  exact h'

/-- Euclidean balls have positive and finite volume. -/
theorem mom9_volume_eBall_pos_lt_top {d : ℕ} (y : Vec d) {s : ℝ} (hs : 0 < s) :
    0 < volume (eBall y s) ∧ volume (eBall y s) < ⊤ := by
  constructor
  · refine (mom9_isOpen_eBall y hs).measure_pos volume ⟨y, ?_⟩
    rw [mom9_mem_eBall_iff hs]
    simpa using pow_pos hs 2
  · refine lt_of_le_of_lt (measure_mono (t := Set.Icc (fun i => y i - s) (fun i => y i + s))
      fun x hx => ?_) isCompact_Icc.measure_lt_top
    have h := fun i => abs_lt.mp (mom9_abs_sub_lt_of_mem_eBall hs hx i)
    exact ⟨fun i => by linarith only [(h i).1], fun i => by linarith only [(h i).2]⟩

/-- Translating a disc does not change its volume. -/
private theorem mom9_volume_translate_disc (n : ℕ) (c : Fin n → ℝ) (q : ℝ) :
    volume {z : Fin n → ℝ | ∑ i, (z i - c i) ^ 2 < q} = volume (mom9Disc n q) := by
  have h : {z : Fin n → ℝ | ∑ i, (z i - c i) ^ 2 < q} =
      (fun z => -c + z) ⁻¹' mom9Disc n q := by
    ext z
    simp only [mom9Disc, Set.mem_preimage, Set.mem_ofPred_eq, neg_add_eq_sub, Pi.sub_apply]
  rw [h, measure_preimage_add]

/-- `(n/(n+1))^{n/2} ≥ .6`. -/
private theorem mom9_pow_sqrt_ge (n : ℕ) :
    (3 / 5 : ℝ) ≤ Real.sqrt ((n : ℝ) / (n + 1)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (0 : ℝ) ≤ (n : ℝ) / (n + 1) := by positivity
  have h1 : ((n : ℝ) + 1) / n ≤ Real.exp (1 / n) := by
    have h := Real.add_one_le_exp (1 / (n : ℝ))
    have e : ((n : ℝ) + 1) / n = 1 / n + 1 := by
      rw [add_div, div_self hn'.ne', add_comm]
    rwa [e]
  have h2 : (((n : ℝ) + 1) / n) ^ n ≤ Real.exp 1 := by
    refine (pow_le_pow_left₀ (by positivity) h1 n).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    exact mul_one_div_cancel hn'.ne'
  have h3 : (Real.exp 1)⁻¹ ≤ ((n : ℝ) / (n + 1)) ^ n := by
    have h := inv_anti₀ (by positivity) h2
    rwa [← inv_pow, inv_div] at h
  have h4 : (9 / 25 : ℝ) ≤ (Real.exp 1)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have h5 : (Real.sqrt ((n : ℝ) / (n + 1)) ^ n) ^ 2 = ((n : ℝ) / (n + 1)) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hq]
  have h6 : (3 / 5 : ℝ) ^ 2 ≤ (Real.sqrt ((n : ℝ) / (n + 1)) ^ n) ^ 2 := by
    rw [h5]
    exact le_trans (by norm_num) (h4.trans h3)
  exact (sq_le_sq₀ (by norm_num) (pow_nonneg (Real.sqrt_nonneg _) _)).mp h6

/-- The sections near the centre have at least `.6` of the central area. -/
private theorem mom9_volume_disc_ge (n : ℕ) {s τ : ℝ} (hs : 0 < s)
    (hτ : τ ^ 2 < s ^ 2 / (n + 1)) :
    ENNReal.ofReal (3 / 5) * volume (mom9Disc n (s ^ 2)) ≤
      volume (mom9Disc n (s ^ 2 - τ ^ 2)) := by
  set l : ℝ := Real.sqrt ((n : ℝ) / (n + 1)) with hl
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have hsub : (fun z : Fin n → ℝ => l • z) '' mom9Disc n (s ^ 2) ⊆
      mom9Disc n (s ^ 2 - τ ^ 2) := by
    rintro _ ⟨z, hz, rfl⟩
    have e : ∑ i, (l • z) i ^ 2 = l ^ 2 * ∑ i, z i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    have hl2 : l ^ 2 = (n : ℝ) / (n + 1) := Real.sq_sqrt (by positivity)
    have h1 : l ^ 2 * ∑ i, z i ^ 2 ≤ l ^ 2 * s ^ 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hz) (sq_nonneg _)
    have h2 : l ^ 2 * s ^ 2 = s ^ 2 - s ^ 2 / (n + 1) := by
      rw [hl2]
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    change ∑ i, (l • z) i ^ 2 < s ^ 2 - τ ^ 2
    rw [e]
    linarith only [h1, h2, hτ]
  have hvol : volume ((fun z : Fin n → ℝ => l • z) '' mom9Disc n (s ^ 2)) =
      ENNReal.ofReal (l ^ n) * volume (mom9Disc n (s ^ 2)) := by
    have h := Measure.addHaar_smul_of_nonneg (volume : Measure (Fin n → ℝ)) hl0
      (mom9Disc n (s ^ 2))
    rw [Module.finrank_fin_fun] at h
    rw [Set.image_smul]
    exact h
  refine le_trans ?_ (hvol ▸ measure_mono hsub)
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mom9_pow_sqrt_ge n)) _

/-- The slab estimate in dimension `n + 1`. -/
private theorem mom9_volume_ball_slab_succ (n : ℕ) (y : Vec (n + 1)) {s w : ℝ} (hs : 0 < s)
    (T : Set ℝ) (hT : MeasurableSet T) (hw : volume T ≤ ENNReal.ofReal w) (hw0 : 0 ≤ w) :
    volume (eBall y s ∩ {x | x 0 ∈ T}) ≤
      ENNReal.ofReal (w * Real.sqrt (n + 1 : ℕ) / (6 / 5 * s)) * volume (eBall y s) := by
  set Φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with hΦ
  have hmp : MeasurePreserving Φ volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  set y' : Fin n → ℝ := fun i => y (Fin.succ i) with hy'
  set B : Set (ℝ × (Fin n → ℝ)) :=
    {p | (p.1 - y 0) ^ 2 + ∑ i, (p.2 i - y' i) ^ 2 < s ^ 2} with hB
  have hBm : MeasurableSet B := by
    refine (isOpen_lt ?_ continuous_const).measurableSet
    refine ((continuous_fst.sub continuous_const).pow 2).add (continuous_finsetSum _ fun i _ => ?_)
    exact (((continuous_apply i).comp continuous_snd).sub continuous_const).pow 2
  have hpre : ∀ x : Vec (n + 1), Φ x ∈ B ↔ x ∈ eBall y s := by
    intro x
    rw [mom9_mem_eBall_iff hs, Fin.sum_univ_succ]
    change (x 0 - y 0) ^ 2 + ∑ i, (x (Fin.succAbove 0 i) - y' i) ^ 2 < s ^ 2 ↔ _
    simp only [Fin.succAbove_zero, hy']
  have hball : volume (eBall y s) = volume B := by
    rw [← hmp.measure_preimage hBm.nullMeasurableSet]
    congr 1
    ext x
    exact (hpre x).symm
  have hslab : volume (eBall y s ∩ {x | x 0 ∈ T}) = volume (B ∩ Prod.fst ⁻¹' T) := by
    rw [← hmp.measure_preimage (hBm.inter (measurable_fst hT)).nullMeasurableSet]
    congr 1
    ext x
    exact and_congr (hpre x).symm Iff.rfl
  have hsec : ∀ t : ℝ, volume (Prod.mk t ⁻¹' B) =
      volume (mom9Disc n (s ^ 2 - (t - y 0) ^ 2)) := by
    intro t
    rw [← mom9_volume_translate_disc n y']
    congr 1
    ext z
    simp only [hB, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith only [h]
  set A : ℝ≥0∞ := volume (mom9Disc n (s ^ 2)) with hA
  have hup : volume (B ∩ Prod.fst ⁻¹' T) ≤ A * ENNReal.ofReal w := by
    have hsub : B ∩ Prod.fst ⁻¹' T ⊆ T ×ˢ {z | ∑ i, (z i - y' i) ^ 2 < s ^ 2} := by
      rintro ⟨t, z⟩ ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      have h1' : (t - y 0) ^ 2 + ∑ i, (z i - y' i) ^ 2 < s ^ 2 := h1
      change ∑ i, (z i - y' i) ^ 2 < s ^ 2
      linarith only [h1', sq_nonneg (t - y 0)]
    refine (measure_mono hsub).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, mom9_volume_translate_disc, mul_comm]
    exact mul_le_mul_right hw _
  set q : ℝ := s / Real.sqrt (n + 1 : ℕ) with hq
  have hsq : 0 < Real.sqrt (n + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
  have hq0 : 0 < q := div_pos hs hsq
  have hq2 : q ^ 2 = s ^ 2 / (n + 1) := by
    rw [hq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hlow : ENNReal.ofReal (3 / 5) * A * ENNReal.ofReal (2 * q) ≤ volume B := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hBm]
    have hI : volume (Ioo (y 0 - q) (y 0 + q)) = ENNReal.ofReal (2 * q) := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    calc ENNReal.ofReal (3 / 5) * A * ENNReal.ofReal (2 * q)
        = ∫⁻ _ in Ioo (y 0 - q) (y 0 + q), ENNReal.ofReal (3 / 5) * A := by
          rw [setLIntegral_const, hI]
      _ ≤ ∫⁻ t in Ioo (y 0 - q) (y 0 + q), volume (Prod.mk t ⁻¹' B) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
          rw [hsec]
          refine mom9_volume_disc_ge n hs ?_
          rw [← hq2]
          have h1 : |t - y 0| < q := by
            rw [abs_lt]
            exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
          exact sq_lt_sq' (abs_lt.mp h1).1 (abs_lt.mp h1).2
      _ ≤ ∫⁻ t, volume (Prod.mk t ⁻¹' B) := setLIntegral_le_lintegral _ _
  rw [hslab, hball]
  refine hup.trans ?_
  have hc : 0 ≤ w * Real.sqrt (n + 1 : ℕ) / (6 / 5 * s) := by positivity
  refine le_trans ?_ (mul_le_mul_right hlow _)
  have e : w * Real.sqrt (n + 1 : ℕ) / (6 / 5 * s) * (3 / 5 * (2 * q)) = w := by
    rw [hq]
    field_simp
    ring
  have e2 : ENNReal.ofReal (w * Real.sqrt (n + 1 : ℕ) / (6 / 5 * s)) *
      (ENNReal.ofReal (3 / 5) * A * ENNReal.ofReal (2 * q)) = A * ENNReal.ofReal w := by
    conv_rhs => rw [← e]
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    ring
  rw [e2]

/-- **The slab estimate**: the part of `B_s(y)` with first coordinate in a set of length at most
`w` has volume at most `(w √d / (1.2 s)) |B_s(y)|`. -/
theorem mom9_volume_ball_slab {d : ℕ} (hd : 0 < d) (y : Vec d) {s w : ℝ} (hs : 0 < s)
    (T : Set ℝ) (hT : MeasurableSet T) (hw : volume T ≤ ENNReal.ofReal w) (hw0 : 0 ≤ w) :
    volume (eBall y s ∩ {x | x ⟨0, hd⟩ ∈ T}) ≤
      ENNReal.ofReal (w * Real.sqrt d / (6 / 5 * s)) * volume (eBall y s) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact mom9_volume_ball_slab_succ n y hs T hT hw hw0

end IsotropicDrift.Proofs.Moments9

end
