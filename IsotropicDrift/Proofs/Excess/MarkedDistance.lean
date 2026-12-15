/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
import IsotropicDrift.Proofs.Hierarchy.Scales
import IsotropicDrift.Foundations.Params.Exponents
import IsotropicDrift.Foundations.Scales.Entrance

/-! # The marked closure stays within `37 r̄` of its seed (Section 12)

The windows of `d.hierarchy`(ii) grow by a factor at least `72` from one generation to the next,
so the sum in the marked-closure distance bound is `(72/71)` of its last term. -/

public section

open Set PDE
open scoped ENNReal

namespace IsotropicDrift.Construction

variable {d : ℕ} {K : DimensionalConstants d} {α : ℝ}

private theorem radius_pos (S : ScaleParameters K α) (n : ℕ) : 0 < S.r n := by
  unfold ScaleParameters.r
  positivity

private theorem radius_mono' (S : ScaleParameters K α) {i j : ℕ} (hij : i ≤ j) :
    S.r i ≤ S.r j := by
  simp only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent]
  exact pow_le_pow_right₀ (by norm_num)
    ((Scales.exponent_strictMono (K.tau_pos S.one_lt_alpha) S.one_le_mBase).monotone
      (Nat.add_le_add_right hij 2))

/-- The two bounds of Lemma `l.entrance`(a) in the form `r_n^{τ/2} r_n ≤ r_{n+1} ≤ 3 r_n^{τ/2} r_n`
(Section 12). -/
theorem radius_succ_bounds (S : ScaleParameters K α) (hm : 40 ≤ S.mBase) (n : ℕ) :
    S.r n ^ (K.tau α / 2) * S.r n ≤ S.r (n + 1) ∧
      S.r (n + 1) ≤ 3 * S.r n ^ (K.tau α / 2) * S.r n := by
  have ht := K.tau_pos S.one_lt_alpha
  have hi := (Scales.entrance_a ht K.tau_bounds.1 hm).1 (n + 2)
  have hle := (Scales.exponent_strictMono ht S.one_le_mBase).monotone (Nat.le_succ (n + 2))
  have hr : Scales.radius (K.tau α) S.mBase (n + 2) = S.r n := by
    simp only [Scales.radius, ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent]
  have hs : Scales.scaleRatio (K.tau α) S.mBase (n + 2) = S.r (n + 1) / S.r n := by
    rw [Scales.scaleRatio, pow_sub₀ (3 : ℝ) (by norm_num) hle, ← div_eq_mul_inv]
    simp only [ScaleParameters.r, ScaleParameters.m, mShifted_eq_exponent, Nat.add_right_comm,
      Nat.succ_eq_add_one]
  rw [hr, hs] at hi
  exact ⟨(le_div_iff₀ (radius_pos S n)).mp hi.1, (div_le_iff₀ (radius_pos S n)).mp hi.2⟩

/-- The upper window of generation `k + 1` is at least `72` times that of generation `k`. -/
theorem window_growth (S : ScaleParameters K α) (hm : 40 ≤ S.mBase)
    (hbase : 216 ≤ S.r 0 ^ (K.tau α / 4)) (k : ℕ) (hk : 1 ≤ k) :
    72 * (S.r (k - 1) ^ (-(2.25 * K.tau α)) * S.r k) ≤
      S.r k ^ (-(2.25 * K.tau α)) * S.r (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set τ := K.tau α with hτdef
  have hτ : 0 < τ := K.tau_pos S.one_lt_alpha
  have hτm : τ ≤ 1 / 128 := (K.tau_bounds (α := α)).1
  set a := S.r j with ha
  set b := S.r (j + 1) with hb
  have ha0 : 0 < a := radius_pos S j
  have hb0 : 0 < b := radius_pos S (j + 1)
  have hab : a ≤ b := radius_mono' S (Nat.le_succ j)
  have hb1 : 1 ≤ b := by
    rw [hb]; unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hlow : b ^ (τ / 2) * b ≤ S.r (j + 1 + 1) := (radius_succ_bounds S hm (j + 1)).1
  have hup : b ≤ 3 * a ^ (τ / 2) * a := (radius_succ_bounds S hm j).2
  -- the lower bound on the previous radius
  have hprev : b ^ (1 - τ / 2) / 3 ≤ a := by
    have h1 : b ≤ 3 * b ^ (τ / 2) * a := by
      refine hup.trans (mul_le_mul_of_nonneg_right ?_ ha0.le)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha0.le hab (by positivity)) (by norm_num)
    have h2 : b ^ (1 - τ / 2) * b ^ (τ / 2) = b := by
      rw [← Real.rpow_add hb0, sub_add_cancel, Real.rpow_one]
    have h3 : b ^ (1 - τ / 2) * b ^ (τ / 2) ≤ (3 * a) * b ^ (τ / 2) := by
      rw [h2]
      exact h1.trans_eq (by ring)
    have h4 := le_of_mul_le_mul_right h3 (Real.rpow_pos_of_pos hb0 _)
    linarith only [h4]
  have hpow : a ^ (-(2.25 * τ)) ≤ 3 * b ^ (-(2.25 * τ) + 1.125 * τ ^ 2) := by
    have h1 : a ^ (-(2.25 * τ)) ≤ (b ^ (1 - τ / 2) / 3) ^ (-(2.25 * τ)) :=
      Real.rpow_le_rpow_of_nonpos (div_pos (Real.rpow_pos_of_pos hb0 _) (by norm_num)) hprev
        (by linarith only [hτ])
    have h2 : (b ^ (1 - τ / 2) / 3) ^ (-(2.25 * τ)) =
        3 ^ (2.25 * τ) * b ^ (-(2.25 * τ) + 1.125 * τ ^ 2) := by
      rw [Real.div_rpow (Real.rpow_nonneg hb0.le _) (by norm_num), ← Real.rpow_mul hb0.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm]
      congr 2
      ring
    have h3 : (3 : ℝ) ^ (2.25 * τ) ≤ 3 := by
      conv_rhs => rw [← Real.rpow_one 3]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hτm])
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hb0.le _)))
  have hlarge : 216 ≤ b ^ (τ / 4) :=
    hbase.trans (Real.rpow_le_rpow (radius_pos S 0).le (radius_mono' S (Nat.zero_le _))
      (by positivity))
  have habsorb : 216 * b ^ (-(2.25 * τ) + 1.125 * τ ^ 2) ≤
      b ^ (-(2.25 * τ)) * b ^ (τ / 2) := by
    have h1 : b ^ (τ / 4) * b ^ (-(2.25 * τ) + 1.125 * τ ^ 2) ≤
        b ^ (-(2.25 * τ)) * b ^ (τ / 2) := by
      rw [← Real.rpow_add hb0, ← Real.rpow_add hb0]
      refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
      have h2 : τ * τ ≤ τ * (1 / 128) := mul_le_mul_of_nonneg_left hτm hτ.le
      rw [sq]
      linarith only [h2, hτ]
    exact (mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hb0.le _)).trans h1
  calc 72 * (a ^ (-(2.25 * τ)) * b)
      ≤ 72 * ((3 * b ^ (-(2.25 * τ) + 1.125 * τ ^ 2)) * b) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hb0.le) (by norm_num)
    _ = (216 * b ^ (-(2.25 * τ) + 1.125 * τ ^ 2)) * b := by ring
    _ ≤ (b ^ (-(2.25 * τ)) * b ^ (τ / 2)) * b := mul_le_mul_of_nonneg_right habsorb hb0.le
    _ = b ^ (-(2.25 * τ)) * (b ^ (τ / 2) * b) := mul_assoc _ _ _
    _ ≤ b ^ (-(2.25 * τ)) * S.r (j + 1 + 1) :=
        mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg hb0.le _)

private theorem sum_geometric_window (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k)
    (hg : ∀ k, 9 ≤ k → 72 * W k ≤ W (k + 1)) (m : ℕ) :
    ∑ k ∈ Finset.Icc 9 m, W k ≤ 72 / 71 * W m := by
  induction m with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (by norm_num) (hW 0)
  | succ m ih =>
    by_cases h9 : 9 ≤ m + 1
    swap
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact mul_nonneg (by norm_num) (hW _)
    rw [Finset.sum_Icc_succ_top h9]
    by_cases hm : 9 ≤ m
    · have h := hg m hm
      linarith only [ih, h]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_add]
      linarith only [hW (m + 1)]

private theorem cRad_nonneg' : 0 ≤ cRad d := by unfold cRad; positivity

private theorem markedMaxRadius_le_window {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (k : ℕ) :
    markedMaxRadius H k ≤ S.r (k - 1) ^ (-(2.25 * K.tau α)) * S.r k := by
  refine Real.sSup_le ?_ (mul_nonneg (Real.rpow_nonneg (radius_pos S _).le _) (radius_pos S _).le)
  rintro _ ⟨β, ⟨hβ, rfl⟩, rfl⟩
  exact (hH.2.2.1 β hβ).2

private theorem le_markedMaxRadius {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) {β : Label d} (hβ : β ∈ H) :
    cRad d * β.radius ≤ markedMaxRadius H β.generation := by
  refine le_csSup ⟨S.r (β.generation - 1) ^ (-(2.25 * K.tau α)) * S.r β.generation, ?_⟩
    ⟨β, ⟨hβ, rfl⟩, rfl⟩
  rintro _ ⟨γ, ⟨hγ, hg⟩, rfl⟩
  simpa only [hg] using (hH.2.2.1 γ hγ).2

private theorem markedMaxRadius_nonneg {S : ScaleParameters K α} {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S n H) (k : ℕ) : 0 ≤ markedMaxRadius H k := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨β, ⟨hβ, _⟩, rfl⟩
  exact mul_nonneg cRad_nonneg' (hH.1.1 β hβ).1.le

/-- The sum of the marked-closure distance bound, at stage `n + 1`, is at most `37 r̄`,
`r̄ = 3 r_n^{1 - 1.75τ}` (Section 12). -/
theorem excess_sum_markedMaxRadius_le {S : ScaleParameters K α} (hm : 40 ≤ S.mBase)
    (hbase : 216 ≤ S.r 0 ^ (K.tau α / 4)) {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S (n + 1) H) :
    36 * ∑ k ∈ Finset.Icc 9 (n + 1), markedMaxRadius H k ≤
      37 * (3 * S.r n ^ (1 - 1.75 * K.tau α)) := by
  let W (k : ℕ) := S.r (k - 1) ^ (-(2.25 * K.tau α)) * S.r k
  have hW (k : ℕ) : 0 ≤ W k :=
    mul_nonneg (Real.rpow_nonneg (radius_pos S _).le _) (radius_pos S _).le
  have hsum := sum_geometric_window W hW (fun k hk => by
    simpa only [W, Nat.add_sub_cancel] using window_growth S hm hbase k (by omega)) (n + 1)
  have hle : ∑ k ∈ Finset.Icc 9 (n + 1), markedMaxRadius H k ≤
      ∑ k ∈ Finset.Icc 9 (n + 1), W k :=
    Finset.sum_le_sum fun k _ => markedMaxRadius_le_window hH k
  have htop : W (n + 1) ≤ 3 * S.r n ^ (1 - 1.75 * K.tau α) := by
    have hr := radius_pos S n
    have h := mul_le_mul_of_nonneg_left (radius_succ_bounds S hm n).2
      (Real.rpow_nonneg hr.le (-(2.25 * K.tau α)))
    change S.r n ^ (-(2.25 * K.tau α)) * S.r (n + 1) ≤ _
    refine h.trans_eq ?_
    calc S.r n ^ (-(2.25 * K.tau α)) * (3 * S.r n ^ (K.tau α / 2) * S.r n)
        = 3 * (S.r n ^ (-(2.25 * K.tau α)) * S.r n ^ (K.tau α / 2) * S.r n ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 3 * S.r n ^ (1 - 1.75 * K.tau α) := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr]
          congr 2
          ring
  linarith only [hsum, hle, htop, hW (n + 1)]

private theorem eucInfDist_le_add (x y : Vec d) (E : Set (Vec d)) :
    eucInfDist x E ≤ ENNReal.ofReal (vecEuclideanNorm (x - y)) + eucInfDist y E := by
  unfold eucInfDist
  rw [ENNReal.add_iInf]
  refine le_iInf fun s => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hs => iInf₂_le_of_le s hs ?_
  rw [← ENNReal.ofReal_add (vecEuclideanNorm_nonneg _) (vecEuclideanNorm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := vecEuclideanNorm_add_le (x - y) (y - s)
  rwa [sub_add_sub_cancel] at h

private theorem eucInfDist_markedClosureSteps_le {S : ScaleParameters K α} {n : ℕ}
    {H : Set (Label d)} (hH : IsAdmissibleHierarchy S n H) (seed : Set (Vec d)) (j : ℕ) :
    ∀ x ∈ markedClosureSteps H seed n j, eucInfDist x seed ≤
      ENNReal.ofReal (36 * ∑ i ∈ Finset.range j,
        if 9 ≤ n - i then markedMaxRadius H (n - i) else 0) := by
  have hnonneg (i : ℕ) : 0 ≤ if 9 ≤ n - i then markedMaxRadius H (n - i) else 0 := by
    split
    · exact markedMaxRadius_nonneg hH _
    · exact le_rfl
  induction j with
  | zero =>
    intro x hx
    refine (iInf₂_le_of_le x hx ?_)
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, ENNReal.ofReal_zero]
    exact zero_le
  | succ j ih =>
    intro x hx
    rw [markedClosureSteps] at hx
    rcases hx with hx | hx
    · refine (ih x hx).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Finset.sum_range_succ]
      linarith only [hnonneg j]
    obtain ⟨β, ⟨hβ, h9, hgen, y, hy24, hyE⟩, hxβ⟩ := mem_iUnion₂.mp hx
    have hx12 : vecEuclideanNorm (x - β.center) ≤ 12 * (cRad d * β.radius) := hxβ
    have hy' : vecEuclideanNorm (y - β.center) ≤ 24 * (cRad d * β.radius) := hy24
    have hmax := le_markedMaxRadius hH hβ
    rw [hgen] at hmax
    have hxy : vecEuclideanNorm (x - y) ≤ 36 * markedMaxRadius H (n - j) := by
      have h := vecEuclideanNorm_add_le (x - β.center) (β.center - y)
      rw [sub_add_sub_cancel, vecEuclideanNorm_sub_comm β.center y] at h
      linarith only [h, hx12, hy', hmax]
    refine (eucInfDist_le_add x y seed).trans ?_
    refine (add_le_add (ENNReal.ofReal_le_ofReal hxy) (ih y hyE)).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) (markedMaxRadius_nonneg hH _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hnonneg i))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_range_succ]
    simp only [h9, ite_true]
    linarith only []

private theorem sum_descending_eq (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1 - 9), (if 9 ≤ n - i then f (n - i) else 0) =
      ∑ k ∈ Finset.Icc 9 n, f k := by
  refine Finset.sum_bij' (fun i _ => n - i) (fun k _ => n - k) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    have := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro i hi
    have := Finset.mem_range.mp hi
    omega
  · intro k hk
    have := Finset.mem_Icc.mp hk
    omega
  · intro i hi
    have := Finset.mem_range.mp hi
    rw [ite_eq_left (by omega : 9 ≤ n - i)]

/-- Section 12: `F(Σ) ⊆ Σ + B̄_{37 r̄}` for the marked closure at stage `n + 1`, in the form of a
nearby seed point up to an arbitrary error. -/
theorem exists_seed_near_markedClosure {S : ScaleParameters K α} (hm : 40 ≤ S.mBase)
    (hbase : 216 ≤ S.r 0 ^ (K.tau α / 4)) {n : ℕ} {H : Set (Label d)}
    (hH : IsAdmissibleHierarchy S (n + 1) H) (seed : Set (Vec d)) {x : Vec d}
    (hx : x ∈ markedClosure H (n + 1) seed) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ seed, vecEuclideanNorm (x - s) < 37 * (3 * S.r n ^ (1 - 1.75 * K.tau α)) + ε := by
  have h := eucInfDist_markedClosureSteps_le hH seed _ x hx
  rw [sum_descending_eq] at h
  have h' : eucInfDist x seed < ENNReal.ofReal
      (37 * (3 * S.r n ^ (1 - 1.75 * K.tau α)) + ε) := by
    refine h.trans_lt ((ENNReal.ofReal_le_ofReal
      (excess_sum_markedMaxRadius_le hm hbase hH)).trans_lt ?_)
    have h0 : 0 ≤ 37 * (3 * S.r n ^ (1 - 1.75 * K.tau α)) :=
      mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (Real.rpow_nonneg (radius_pos S n).le _))
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [h0, hε])).mpr
      (by linarith only [hε])
  unfold eucInfDist at h'
  obtain ⟨s, hs⟩ := iInf_lt_iff.mp h'
  obtain ⟨hsE, hs⟩ := iInf_lt_iff.mp hs
  exact ⟨s, hsE, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (vecEuclideanNorm_nonneg _)).mp hs⟩

end IsotropicDrift.Construction

end
