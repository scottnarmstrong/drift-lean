/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Extension.ExteriorKernel

/-!
# Local Lipschitz regularity inside the obstacle

Section 4 of an earlier version. On an open obstacle patch the integral formulas
for values and masses are locally Lipschitz. These are the weak-gradient
locality inputs for the exterior fill.
-/

public section

open Set Metric PDE MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace IsotropicDrift.Foundations.Extension

variable {d : ℕ} {E : Set (Vec d)} {η : Vec d → ℝ}

/-- The numerator of E.6 is locally Lipschitz using only local (L^1) data
in the fixed ball from the kernel estimate. -/
theorem exists_lipschitzOnWith_exteriorNumerator_near {x : Vec d} {u : Vec d → ℝ}
    (hne : E.Nonempty) (ht : 0 < exteriorDepth E x) {K : ℝ≥0}
    (hη : LipschitzWith K η) (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    (hu : IntegrableOn u (euclideanBall x (4 * exteriorDepth E x) ∩ E)) :
    ∃ (δ : ℝ) (C : ℝ≥0), 0 < δ ∧
      LipschitzOnWith C (fun z => ∫ y in E, exteriorWeight E η z y * u y) (ball x δ) := by
  let t := exteriorDepth E x
  let B := euclideanBall x (4 * t)
  let S := B ∩ E
  let C : ℝ := (K : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / t
  let I := ∫ y in S, |u y|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hI : 0 ≤ I := integral_nonneg (fun y => abs_nonneg (u y))
  obtain ⟨δ, hδ, hnear⟩ := exists_lipschitzOnWith_exteriorWeight_near hne ht hη hzero
  refine ⟨δ, (C * I).toNNReal, hδ, LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_⟩
  have hcut (a : Vec d) (ha : a ∈ ball x δ) :
      (∫ y in E, exteriorWeight E η a y * u y) =
        ∫ y in S, exteriorWeight E η a y * u y := by
    change _ = ∫ y in B ∩ E, exteriorWeight E η a y * u y
    rw [← Measure.restrict_restrict (isOpen_euclideanBall _ _).measurableSet]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [(hnear y).2 hy a ha, zero_mul]
  have hiz := integrableOn_exteriorWeight_mul (E := E) (x := z) hη.continuous hbounds hu
  have hiw := integrableOn_exteriorWeight_mul (E := E) (x := w) hη.continuous hbounds hu
  rw [hcut z hz, hcut w hw, Real.dist_eq, ← integral_sub hiz hiw,
    Real.coe_toNNReal _ (mul_nonneg hC hI)]
  refine abs_integral_le_integral_abs.trans ?_
  have hfactor : 0 ≤ C * dist z w := mul_nonneg hC dist_nonneg
  calc
    _ ≤ ∫ y in S, (C * dist z w) * |u y| := by
      apply integral_mono (hiz.sub hiw).abs (hu.abs.const_mul _)
      intro y
      change |exteriorWeight E η z y * u y - exteriorWeight E η w y * u y| ≤ _
      rw [← sub_mul, abs_mul]
      have h := (hnear y).1.dist_le_mul z hz w hw
      rw [Real.dist_eq, Real.coe_toNNReal _ hC] at h
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = _ := by rw [integral_const_mul]; dsimp only [I]; ring

/-- Quotients of Lipschitz functions are Lipschitz where the numerator is
bounded and the denominator is bounded away from zero. -/
theorem lipschitzOnWith_div_of_bounds {f g : Vec d → ℝ} {W : Set (Vec d)}
    {k l : ℝ≥0} {M m : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hf : LipschitzOnWith k f W) (hg : LipschitzOnWith l g W)
    (hfb : ∀ x ∈ W, |f x| ≤ M) (hgb : ∀ x ∈ W, m ≤ g x) :
    LipschitzOnWith (((k : ℝ) / m + M * l / m ^ 2).toNNReal) (fun x => f x / g x) W := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx₀ := hm.trans_le (hgb x hx)
  have hy₀ := hm.trans_le (hgb y hy)
  have hgxy : m ^ 2 ≤ g x * g y := by
    rw [pow_two]
    exact mul_le_mul (hgb x hx) (hgb y hy) hm.le hx₀.le
  have he : f x / g x - f y / g y =
      (f x - f y) / g x + f y * ((g y - g x) / (g x * g y)) := by
    field_simp
    ring
  rw [Real.dist_eq, he, Real.coe_toNNReal _ (by positivity)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos hx₀, abs_mul, abs_div, abs_of_pos (mul_pos hx₀ hy₀), abs_sub_comm (g y)]
  have hf' := hf.dist_le_mul x hx y hy
  have hg' := hg.dist_le_mul x hx y hy
  rw [Real.dist_eq] at hf' hg'
  calc
    _ ≤ (k : ℝ) * dist x y / m + M * ((l : ℝ) * dist x y / m ^ 2) := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_right hf' hx₀.le).trans
          (div_le_div_of_nonneg_left (by positivity) hm (hgb x hx))
      · exact mul_le_mul (hfb y hy)
          ((div_le_div_of_nonneg_right hg' (mul_pos hx₀ hy₀).le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hgxy))
          (by positivity) hM
    _ = _ := by ring

/-- E.6 is locally Lipschitz inside the obstacle. A single observation ball of
radius (4t) supplies the integrable data needed at its center. -/
theorem exists_lipschitzOnWith_exteriorFill_near {x : Vec d} {u : Vec d → ℝ}
    (hne : E.Nonempty) (hE : MeasurableSet E) (hx : x ∉ closure E)
    {K : ℝ≥0} (hη : LipschitzWith K η) (hbounds : ∀ z, η z ∈ Icc (0 : ℝ) 1)
    (hone : EqOn η 1 (euclideanBall 0 2)) (hzero : EqOn η 0 (euclideanBall 0 3)ᶜ)
    {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal)
    (hu : IntegrableOn u (euclideanBall x (4 * exteriorDepth E x) ∩ E)) :
    ∃ (δ : ℝ) (C : ℝ≥0), 0 < δ ∧ LipschitzOnWith C (exteriorFill E η u) (ball x δ) := by
  let f := fun z => ∫ y in E, exteriorWeight E η z y * u y
  let g := exteriorMass E η
  have ht := exteriorDepth_pos hne hx
  obtain ⟨r, k, hr, hfl⟩ := exists_lipschitzOnWith_exteriorNumerator_near hne ht hη hbounds hzero hu
  have hfi : LipschitzOnWith k f (ball x r) := hfl
  have hfin : volume (euclideanBall x (4 * exteriorDepth E x) ∩ E) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_euclideanBall_ne_top _ (by positivity)) (measure_mono inter_subset_left)
  obtain ⟨s, l, hs, hgl⟩ := exists_lipschitzOnWith_exteriorNumerator_near hne ht hη hbounds hzero
    (integrableOn_const (C := (1 : ℝ)) hfin)
  have hgi : LipschitzOnWith l g (ball x s) := by
    change LipschitzOnWith l (fun z => ∫ y in E, exteriorWeight E η z y) (ball x s)
    simpa only [mul_one] using hgl
  have hfcont : ContinuousAt f x :=
    (hfi.continuousOn x (mem_ball_self hr)).continuousAt (ball_mem_nhds x hr)
  have hgcont : ContinuousAt g x :=
    (hgi.continuousOn x (mem_ball_self hs)).continuousAt (ball_mem_nhds x hs)
  have hgpos : 0 < g x :=
    (mul_pos (div_pos hθ (by positivity))
      (volume_euclideanBall_toReal_pos _ (show 0 < 3 * exteriorDepth E x by positivity))).trans_le
      (exteriorMass_lower_bound hne hE ht hη.continuous hbounds hone hzero hdens)
  let M := |f x| + 1
  let m := g x / 2
  have hMf : ∀ᶠ z in 𝓝 x, |f z| < M :=
    hfcont.abs.eventually (Iio_mem_nhds (by dsimp [M]; linarith))
  have hMg : ∀ᶠ z in 𝓝 x, m < g z :=
    hgcont.eventually (Ioi_mem_nhds (by dsimp [m]; linarith))
  have hn : (((ball x r ∩ ball x s) ∩ (closure E)ᶜ) ∩ {z | |f z| < M}) ∩
      {z | m < g z} ∈ 𝓝 x :=
    inter_mem (inter_mem (inter_mem (inter_mem (ball_mem_nhds x hr) (ball_mem_nhds x hs))
      (isClosed_closure.isOpen_compl.mem_nhds hx)) hMf) hMg
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hn
  have hdiv := lipschitzOnWith_div_of_bounds (m := m) (M := M) (half_pos hgpos)
    (by dsimp [M]; positivity)
    (hfi.mono (fun _ hz => (hδsub hz).1.1.1.1)) (hgi.mono (fun _ hz => (hδsub hz).1.1.1.2))
    (fun _ hz => (hδsub hz).1.2.le) (fun _ hz => (hδsub hz).2.le)
  refine ⟨δ, ((k : ℝ) / m + M * l / m ^ 2).toNNReal, hδ, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  rw [exteriorFill, ite_eq_right (hδsub hz).1.1.2, exteriorFill, ite_eq_right (hδsub hw).1.1.2]
  exact hdiv.dist_le_mul z hz w hw

end IsotropicDrift.Foundations.Extension
