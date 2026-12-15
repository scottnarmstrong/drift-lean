/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.UniformPaths
public import IsotropicDrift.Foundations.Extension.WhitneyPacking

/-!
# Interior chains for nearby Whitney reflections

Section 4 of an earlier version. Discretize a deep interior path by equal-radius
overlapping balls. The balls remain within bounded distance of the base
exterior cell and their depth is comparable to its side length.
-/

public section

open Set Metric PDE PDE.Gehring

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {V : Set (Vec d)}

/-- Uniformly many equal-radius balls join two points of comparable positive
depth near an exterior reference point. Consecutive centers are within one
radius, and every doubled ball stays in the domain. -/
theorem exists_deep_ball_chain {A κ m M : ℝ} (hA : 0 ≤ A)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ N : ℕ, ∀ {V : Set (Vec d)}, HasUniformPaths V A κ → ∀ {r : ℝ}, 0 < r → ∀ {x a b : Vec d}, a ∈ V → b ∈ V →
      dist x a ≤ M * r → dist x b ≤ M * r →
      m * r ≤ infDist a Vᶜ → m * r ≤ infDist b Vᶜ →
      ∃ z : Fin (N + 1) → Vec d,
        z 0 = a ∧ z (Fin.last N) = b ∧
        (∀ k : Fin N, dist (z k.castSucc) (z k.succ) ≤ (κ * m / 4) * r) ∧
        ∀ k, dist (z k) x ≤ ((2 * A + 1) * M) * r ∧
          2 * ((κ * m / 4) * r) ≤ infDist (z k) Vᶜ := by
  have hη : 0 < κ * m / 4 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * A * M / (κ * m / 4))
  have hN₀ : 0 < (N : ℝ) :=
    (div_nonneg (by positivity) hη.le).trans_lt hN
  refine ⟨N, fun {V} hV {r} hr {x a b} ha hb hxa hxb hda hdb => ?_⟩
  obtain ⟨L, γ, hL, hLd, h0, h1, hlip, hdepth⟩ :=
    exists_deep_uniform_path hV hκ hκ₁ (mul_pos hm hr) ha hb hda hdb
  have hLmax : L ≤ (2 * A * M) * r := by
    have hdx := dist_triangle a x b
    rw [dist_comm a x] at hdx
    calc
      L ≤ A * dist a b := hLd
      _ ≤ A * (M * r + M * r) := mul_le_mul_of_nonneg_left
        (hdx.trans (add_le_add hxa hxb)) hA
      _ = _ := by ring
  have hstep : L / N ≤ (κ * m / 4) * r := by
    apply (div_le_iff₀ hN₀).2
    calc
      L ≤ (2 * A * M) * r := hLmax
      _ ≤ ((N : ℝ) * (κ * m / 4)) * r :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).1 hN.le) hr.le
      _ = _ := by ring
  let time (k : Fin (N + 1)) : ℝ := (k.val : ℝ) * (L / N)
  have ht (k : Fin (N + 1)) : time k ∈ Icc 0 L := by
    have hk : (k.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg hL hN₀.le), ?_⟩
    calc
      time k ≤ (N : ℝ) * (L / N) :=
        mul_le_mul_of_nonneg_right hk (div_nonneg hL hN₀.le)
      _ = L := by field_simp
  refine ⟨γ ∘ time, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, time, Fin.val_zero, Nat.cast_zero, zero_mul] using h0
  · have hlast : time (Fin.last N) = L := by
      simp only [time, Fin.val_last]
      field_simp
    change γ (time (Fin.last N)) = b
    rw [hlast, h1]
  · intro k
    have hd := hlip.dist_le_mul (time k.castSucc) (ht _) (time k.succ) (ht _)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hd
    have hdiff : time k.castSucc - time k.succ = -(L / N) := by
      simp only [time, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hL hN₀.le)] at hd
    exact hd.trans hstep
  · intro k
    have hk := ht k
    have hd := hlip.dist_le_mul (time k) hk 0 (left_mem_Icc.mpr hL)
    rw [NNReal.coe_one, one_mul, h0, Real.dist_eq, sub_zero, abs_of_nonneg hk.1] at hd
    have hdist := (dist_triangle (γ (time k)) a x).trans
      (add_le_add (hd.trans (hk.2.trans hLmax)) ((dist_comm _ _).trans_le hxa))
    have heq : 2 * ((κ * m / 4) * r) = κ * (m * r) / 2 := by ring
    exact ⟨hdist.trans_eq (by ring), heq.trans_le (hdepth (time k) hk)⟩

/-- If a positive-depth interior point is within a bounded multiple of the side
of each exterior cube in a family, the number of such cubes is uniformly
bounded. The estimate is independent of the point and of the chart cover. -/
theorem card_le_cells_near_interior_point (WE : WhitneyCover (closure V)ᶜ 4)
    (S : Finset WE.ι) {z : Vec d} {c R : ℝ} (hc : 0 < c)
    (hR : 0 ≤ R) (hz : 0 < infDist z Vᶜ)
    (hdepth : ∀ i ∈ S, c * WE.side i ≤ infDist z Vᶜ)
    (hnear : ∀ i ∈ S, dist z (WE.center i) ≤ R * WE.side i) :
    (S.card : ℝ) ≤ (2 * (R + 1 / 2) * R / c) ^ d := by
  by_cases hR₀ : R = 0
  · have hS : S = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      have hcenter : WE.center i ∈ Vᶜ := by
        have h := WE.closedDilate_subset i
        change closedCenteredAxisCube (WE.center i) (4 * WE.side i) ⊆ _ at h
        rw [closedCenteredAxisCube_eq_closedBall _ (mul_nonneg (by norm_num) (WE.side_pos i).le)] at h
        exact fun hx => h (mem_closedBall_self (mul_nonneg (by norm_num) (WE.side_pos i).le))
          (subset_closure hx)
      have hdi := hnear i hi
      rw [hR₀, zero_mul, dist_le_zero] at hdi
      exact hz.ne' (hdi.symm ▸ infDist_zero_of_mem hcenter)
    rw [hS, Finset.card_empty, Nat.cast_zero]
    positivity
  have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR₀)
  let δ := infDist z Vᶜ
  have hcenter (i : WE.ι) : WE.center i ∈ Vᶜ := by
    have h := WE.dilate_subset (by norm_num : (1 : ℝ) ≤ 2 * 4) i
    have hself : WE.center i ∈ WE.dilate 1 i := by
      intro j _
      have hp := WE.side_pos i
      change WE.center i j - 1 * WE.side i / 2 < WE.center i j ∧
        WE.center i j < WE.center i j + 1 * WE.side i / 2
      constructor <;> linarith
    exact fun hx => h hself (subset_closure hx)
  have hlow (i : WE.ι) (hi : i ∈ S) : δ / R ≤ WE.side i :=
    (div_le_iff₀ hRpos).2 (((infDist_le_dist_of_mem (x := z) (hcenter i)).trans
      (hnear i hi)).trans_eq (mul_comm _ _))
  have hupp (i : WE.ι) (hi : i ∈ S) : WE.side i ≤ δ / c :=
    (le_div_iff₀ hc).2 ((mul_comm _ _).trans_le (hdepth i hi))
  have hpack := card_le_whitney_packing WE S z (div_pos hz hRpos)
    (show 0 ≤ (R + 1 / 2) * (δ / c) by positivity) hlow
    (fun i hi y hy => by
      rw [mem_closedBall]
      calc
        dist y z ≤ dist y (WE.center i) + dist (WE.center i) z := dist_triangle _ _ _
        _ ≤ WE.side i / 2 + R * WE.side i :=
          add_le_add (dist_whitney_center_le WE i hy) ((dist_comm _ _).trans_le (hnear i hi))
        _ = (R + 1 / 2) * WE.side i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hupp i hi) (by positivity))
  change (S.card : ℝ) ≤ (2 * ((R + 1 / 2) * (δ / c)) / (δ / R)) ^ d at hpack
  convert hpack using 2
  have hδ : δ ≠ 0 := hz.ne'
  field_simp [hδ]

end IsotropicDrift.Foundations.Extension
