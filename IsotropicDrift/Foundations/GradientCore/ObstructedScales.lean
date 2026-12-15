/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.GoodLambda.AllowedBalls
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! # The obstacle controlling the obstructed scales -/

public section

open PDE Set

namespace IsotropicDrift.Foundations.GradientCore

open GoodLambda

variable {d : ℕ}

private theorem cutoff_term_le {ι : Type*} (I : Finset ι)
    (c : ι → Vec d) (a : ι → ℝ) {i : ι} (hi : i ∈ I) (x : Vec d) :
    (1 / 50 : ℝ) * a i ≤ roundInfDist x (eBall (c i) (a i)) +
      8 * (obstacleCutoff I c a x : ℝ) := by
  have h := (Real.le_coe_toNNReal _).trans (NNReal.coe_mono
    (Finset.le_sup (f := fun j => Real.toNNReal
      (((1 / 50 : ℝ) * a j - roundInfDist x (eBall (c j) (a j))) / 8)) hi))
  change ((1 / 50 : ℝ) * a i - roundInfDist x (eBall (c i) (a i))) / 8 ≤
    (obstacleCutoff I c a x : ℝ) at h
  linarith only [h]

private theorem obstacle_bounds {ι : Type*} (I : Finset ι)
    (c : ι → Vec d) (a : ι → ℝ) {i : ι} (hi : i ∈ I) (x : Vec d)
    {K s : ℝ} (hK : 0 < K) (hl : (obstacleCutoff I c a x : ℝ) ≤ s)
    (hlarge : s / K < a i) (hmeet : (eBall (c i) (a i) ∩ eBall x (2 * s)).Nonempty) :
    (1 / 50 : ℝ) * a i < 10 * s ∧ vecEuclideanNorm (c i - x) < (2 * K + 1) * a i := by
  obtain ⟨y, hyi, hyx⟩ := hmeet
  have hyi' : vecEuclideanNorm (y - c i) < a i := hyi
  have hyx' : vecEuclideanNorm (y - x) < 2 * s := hyx
  have hdist : roundInfDist x (eBall (c i) (a i)) < 2 * s := by
    have h := Metric.infDist_le_dist_of_mem (x := Internal.toHilbert x)
      (mem_image_of_mem Internal.toHilbert hyi)
    rw [dist_toHilbert_eq, vecEuclideanNorm_sub_comm x y] at h
    exact h.trans_lt hyx'
  refine ⟨(cutoff_term_le I c a hi x).trans_lt (by linarith only [hdist, hl]), ?_⟩
  have htri := norm_sub_triangle (c i) y x
  rw [vecEuclideanNorm_sub_comm (c i) y] at htri
  have hs := (div_lt_iff₀ hK).1 hlarge
  calc
    _ ≤ vecEuclideanNorm (y - c i) + vecEuclideanNorm (y - x) := htri
    _ < a i + 2 * (a i * K) := by linarith only [hyi', hyx', hs]
    _ = _ := by ring

/-- Any two scales in the range from Section 8 use the same
obstructing ball. The inequality on the gap is the scale-invariant form of
the bound on g-star in Section 8. -/
theorem obstructing_ball_unique {ι : Type*} (I : Finset ι)
    (c : ι → Vec d) (a : ι → ℝ) (k : ι → ℕ) (x : Vec d)
    {r u₀ K ρ g : ℝ} (hK : 0 < K) (hu : 0 < u₀) (hg : 0 ≤ g)
    (hρ : 2 * K + 1 ≤ ρ) (hgap : g * (500 * r) ≤ u₀ / K)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, k i < k j → a i ≤ g * a j)
    (hsame : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → k i = k j →
      ρ * (a i + a j) ≤ vecEuclideanNorm (c i - c j))
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) {s t : ℝ}
    (hsu : u₀ ≤ s) (hsr : s ≤ r) (htu : u₀ ≤ t) (htr : t ≤ r)
    (hls : (obstacleCutoff I c a x : ℝ) ≤ s) (hlt : (obstacleCutoff I c a x : ℝ) ≤ t)
    (his : s / K < a i) (hjt : t / K < a j)
    (hsi : (eBall (c i) (a i) ∩ eBall x (2 * s)).Nonempty)
    (htj : (eBall (c j) (a j) ∩ eBall x (2 * t)).Nonempty) : i = j := by
  obtain ⟨hib, hic⟩ := obstacle_bounds I c a hi x hK hls his hsi
  obtain ⟨hjb, hjc⟩ := obstacle_bounds I c a hj x hK hlt hjt htj
  have hil := (div_le_div_of_nonneg_right hsu hK.le).trans_lt his
  have hjl := (div_le_div_of_nonneg_right htu hK.le).trans_lt hjt
  have hir : a i ≤ 500 * r := by linarith only [hib, hsr]
  have hjr : a j ≤ 500 * r := by linarith only [hjb, htr]
  have hki : ¬ k i < k j := by
    intro h
    exact (not_le_of_gt hil)
      ((hcross i hi j hj h).trans ((mul_le_mul_of_nonneg_left hjr hg).trans hgap))
  have hkj : ¬ k j < k i := by
    intro h
    exact (not_le_of_gt hjl)
      ((hcross j hj i hi h).trans ((mul_le_mul_of_nonneg_left hir hg).trans hgap))
  by_contra hne
  have hk : k i = k j := le_antisymm (le_of_not_gt hkj) (le_of_not_gt hki)
  have hpos := add_nonneg ((div_pos hu hK).trans hil).le ((div_pos hu hK).trans hjl).le
  have hsep := hsame i hi j hj hne hk
  have htri := norm_sub_triangle (c i) x (c j)
  rw [vecEuclideanNorm_sub_comm x (c j)] at htri
  apply (not_lt_of_ge hsep)
  calc
    _ ≤ vecEuclideanNorm (c i - x) + vecEuclideanNorm (c j - x) := htri
    _ < (2 * K + 1) * a i + (2 * K + 1) * a j := add_lt_add hic hjc
    _ = (2 * K + 1) * (a i + a j) := (mul_add _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hρ hpos

private theorem geometric_window_card {ψ r A K : ℝ} (hψ : 0 < ψ) (hψ₁ : ψ < 1)
    (hr : 0 < r) (hK : 0 < K) (hK₀ : 1 ≤ 500 * K) (S : Finset ℕ)
    (hscale : ∀ j ∈ S, A < 500 * (ψ ^ j * r) ∧ ψ ^ j * r < K * A) :
    (S.card : ℝ) ≤ 1 + Real.log (500 * K) / |Real.log ψ| := by
  have hlog : Real.log ψ < 0 := Real.log_neg hψ hψ₁
  have hlogabs : 0 < |Real.log ψ| := abs_pos.mpr hlog.ne
  by_cases hS : S.Nonempty
  · let l := S.min' hS
    let u := S.max' hS
    have hl := S.min'_mem hS
    have hu := S.max'_mem hS
    have hlu : l ≤ u := S.min'_le u hu
    have hcard : S.card ≤ u - l + 1 := by
      have hsub : S ⊆ Finset.Icc l u :=
        fun j hj => Finset.mem_Icc.mpr ⟨S.min'_le j hj, S.le_max' j hj⟩
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h
      omega
    have hs : ψ ^ l * r < (500 * K) * (ψ ^ u * r) := by
      calc
        _ < K * A := (hscale l hl).2
        _ < K * (500 * (ψ ^ u * r)) := mul_lt_mul_of_pos_left (hscale u hu).1 hK
        _ = _ := by ring
    have hwindow : 1 < (500 * K) * ψ ^ (u - l) := by
      have he : ψ ^ u = ψ ^ l * ψ ^ (u - l) := by
        nth_rw 1 [← Nat.add_sub_of_le hlu]
        rw [pow_add]
      rw [he] at hs
      apply (mul_lt_mul_iff_of_pos_right (mul_pos (pow_pos hψ l) hr)).1
      calc
        1 * (ψ ^ l * r) = ψ ^ l * r := one_mul _
        _ < (500 * K) * (ψ ^ l * ψ ^ (u - l) * r) := hs
        _ = _ := by ring
    have hlogbound := Real.log_lt_log zero_lt_one hwindow
    rw [Real.log_one, Real.log_mul (by positivity) (pow_pos hψ _).ne', Real.log_pow] at hlogbound
    have hlen : ((u - l : ℕ) : ℝ) ≤ Real.log (500 * K) / |Real.log ψ| := by
      apply (le_div_iff₀ hlogabs).2
      rw [abs_of_neg hlog, mul_neg]
      linarith only [hlogbound]
    have hcard' : (S.card : ℝ) ≤ ((u - l : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith only [hcard', hlen]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    exact add_nonneg zero_le_one (div_nonneg (Real.log_nonneg hK₀) hlogabs.le)

/-- The bound J for the number of obstructed steps in Section 8. -/
theorem obstructed_scale_count {ι : Type*} (I : Finset ι)
    (c : ι → Vec d) (a : ι → ℝ) (k : ι → ℕ) (x : Vec d)
    {ψ r u₀ K ρ g : ℝ} (hψ : 0 < ψ) (hψ₁ : ψ < 1) (hr : 0 < r)
    (hK : 1 ≤ K) (hu : 0 < u₀) (hg : 0 ≤ g)
    (hρ : 2 * K + 1 ≤ ρ) (hgap : g * (500 * r) ≤ u₀ / K)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, k i < k j → a i ≤ g * a j)
    (hsame : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → k i = k j →
      ρ * (a i + a j) ≤ vecEuclideanNorm (c i - c j))
    (S : Finset ℕ)
    (hscale : ∀ j ∈ S,
      u₀ ≤ ψ ^ j * r ∧ (obstacleCutoff I c a x : ℝ) ≤ ψ ^ j * r ∧
      ∃ i ∈ I, ψ ^ j * r / K < a i ∧ (eBall (c i) (a i) ∩ eBall x (2 * (ψ ^ j * r))).Nonempty) :
    (S.card : ℝ) ≤ 1 + Real.log (500 * K) / |Real.log ψ| := by
  have hK' := zero_lt_one.trans_le hK
  have hK₀ : 1 ≤ 500 * K := by linarith only [hK]
  have hle (j : ℕ) : ψ ^ j * r ≤ r :=
    (mul_le_mul_of_nonneg_right (pow_le_one₀ hψ.le hψ₁.le) hr.le).trans_eq (one_mul r)
  by_cases hS : S.Nonempty
  · obtain ⟨j, hj⟩ := hS
    obtain ⟨hju, hjl, i, hi, hlarge, hmeet⟩ := hscale j hj
    apply geometric_window_card (A := a i) hψ hψ₁ hr hK' hK₀ S
    intro m hm
    obtain ⟨hmu, hml, b, hb, hlarge', hmeet'⟩ := hscale m hm
    have he := obstructing_ball_unique I c a k x hK' hu hg hρ hgap hcross hsame
      hi hb hju (hle j) hmu (hle m) hjl hml hlarge hlarge' hmeet hmeet'
    subst b
    obtain ⟨hbound, _⟩ := obstacle_bounds I c a hi x hK' hml hlarge' hmeet'
    exact ⟨by linarith only [hbound],
      mul_comm (a i) K ▸ (div_lt_iff₀ hK').1 hlarge'⟩
  · apply geometric_window_card (A := 1) hψ hψ₁ hr hK' hK₀ S
    intro j hj
    exact (hS ⟨j, hj⟩).elim

end IsotropicDrift.Foundations.GradientCore

end
