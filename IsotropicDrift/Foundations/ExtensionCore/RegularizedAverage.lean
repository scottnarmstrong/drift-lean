/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.ExtensionCore.RadiusKernel
import IsotropicDrift.Foundations.Extension.ExteriorLocal

/-!
# Positive-radius averages for the weak-gradient limit

Averaging everywhere with radius `max (dist(x,E)) ε` allows weak
differentiation on the whole space before passing to the kernel in
Section 8. The estimate for the regularized gradient uses local
oscillation, as in Section 8.
-/

public section

namespace IsotropicDrift.Foundations.ExtensionCore

open PDE Set MeasureTheory Metric Filter Extension
open scoped ENNReal NNReal Topology

variable {d : ℕ} {E : Set (Vec d)} {ε : ℝ}

/-- A positive-scale approximation to the exterior depth. -/
@[expose] noncomputable def regularizedDepth (E : Set (Vec d)) (ε : ℝ) (x : Vec d) : ℝ :=
  max (exteriorDepth E x) ε

/-- The kernel average at the regularized depth, including on the exterior. -/
@[expose] noncomputable def regularizedAverage (E : Set (Vec d)) (ε : ℝ)
    (u : Vec d → ℝ) (x : Vec d) : ℝ :=
  (∫ y in E, radiusWeight (regularizedDepth E ε) cutoff x y * u y) /
    (∫ y in E, radiusWeight (regularizedDepth E ε) cutoff x y)

private theorem regularizedDepth_lipschitz (hne : E.Nonempty) (z w : Vec d) :
    |regularizedDepth E ε z - regularizedDepth E ε w| ≤ vecEuclideanNorm (z - w) := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [abs_le]
  have h₁ := exteriorDepth_le_add hne z w
  have h₂ := exteriorDepth_le_add hne w z
  rw [vecEuclideanNorm_sub_comm w z] at h₂
  exact ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- At a positive radius the mass is bounded below by a dimensional
fraction of the observation volume. This also applies at exterior points. -/
theorem regularizedMass_lower {x : Vec d} (hne : E.Nonempty) (hEm : MeasurableSet E)
    (hε : 0 < ε) {θ : ℝ}
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal) :
    (θ / (8 : ℝ) ^ d) * (volume (euclideanBall x (4 * regularizedDepth E ε x))).toReal ≤
      ∫ y in E, radiusWeight (regularizedDepth E ε) cutoff x y := by
  obtain ⟨hsm, _, hb, hone, _⟩ := cutoff_properties d
  let t := regularizedDepth E ε x
  have ht : 0 < t := hε.trans_le (le_max_right _ _)
  have ht' : exteriorDepth E x < 3 * t / 2 := by
    have hle : exteriorDepth E x ≤ t := le_max_left _ _
    linarith only [ht, hle]
  obtain ⟨z, hz, hzx⟩ := exists_mem_norm_sub_lt_of_exteriorDepth_lt hne ht'
  rw [vecEuclideanNorm_sub_comm x z] at hzx
  have hsub : euclideanBall z (t / 2) ⊆ euclideanBall x (2 * t) :=
    euclideanBall_subset_of_center_norm_add_le (by positivity) (by positivity) (by linarith only [hzx])
  let S := euclideanBall z (t / 2) ∩ E
  let B := euclideanBall x (4 * t)
  let w := radiusWeight (regularizedDepth E ε) cutoff x
  have hB : MeasurableSet B := (isOpen_euclideanBall _ _).measurableSet
  have hS : MeasurableSet S := (isOpen_euclideanBall _ _).measurableSet.inter hEm
  have hmono (b : ℝ) (hb : 0 < b) (h : b ≤ 4) : euclideanBall x (b * t) ⊆ B := by
    apply euclideanBall_subset_of_center_norm_add_le (by positivity) (by positivity)
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add]
    exact mul_le_mul_of_nonneg_right h ht.le
  have hSsub : S ⊆ B ∩ E := inter_subset_inter_left _ (hsub.trans (hmono 2 (by norm_num) (by norm_num)))
  have hint : IntegrableOn w (B ∩ E) := by
    have hfin := ne_top_of_le_ne_top (volume_euclideanBall_ne_top x
      (by positivity : 0 ≤ 4 * t)) (measure_mono (inter_subset_left : B ∩ E ⊆ B))
    have h := integrableOn_radiusWeight_mul (depth := regularizedDepth E ε) x hsm.continuous hb
      (integrableOn_const (C := (1 : ℝ)) hfin)
    simpa only [mul_one] using h
  have hmass : (∫ y in E, w y) = ∫ y in B ∩ E, w y := by
    rw [← Measure.restrict_restrict hB]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      radiusWeight_eq_zero ht cutoff_eq_zero (fun hm => hy (hmono 3 (by norm_num) (by norm_num) hm))
  have hval : ∫ y in S, w y = (volume S).toReal := by
    rw [setIntegral_congr_fun hS (g := fun _ => (1 : ℝ)) (fun y hy => ?_)]
    · simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ]
    · apply hone
      rw [mem_euclideanBall_iff_vecEuclideanNorm_lt two_pos]
      change vecEuclideanNorm (t⁻¹ • (y - x) - 0) < 2
      rw [sub_zero, vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div, div_lt_iff₀ ht]
      exact (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mp (hsub hy.1)
  have hvol := volume_euclideanBall_toReal_div_eq_div_pow x z
    (show 0 < t / 2 by positivity) (show 0 < 4 * t by positivity)
  have hratio : 4 * t / (t / 2) = 8 := by
    apply (div_eq_iff (show t / 2 ≠ 0 by positivity)).2
    ring
  rw [hratio, div_eq_iff (volume_euclideanBall_toReal_pos _ (show 0 < t / 2 by positivity)).ne'] at hvol
  calc
    _ = θ * (volume (euclideanBall z (t / 2))).toReal := by
      change (θ / (8 : ℝ) ^ d) * (volume B).toReal = _
      rw [hvol]
      have h8 : (8 : ℝ) ^ d ≠ 0 := by positivity
      field_simp
    _ ≤ (volume S).toReal := hdens z hz _ (by positivity)
    _ = ∫ y in S, w y := hval.symm
    _ ≤ ∫ y in B ∩ E, w y :=
      setIntegral_mono_set hint (Eventually.of_forall (fun _ => (hb _).1)) hSsub.eventuallySubset
    _ = _ := hmass.symm

/-- Uniform local Lipschitz control of the regularized average at an arbitrary
point. Subtraction of the constant is inside the oscillation integral. -/
theorem regularizedAverage_lipschitz {x : Vec d} {u : Vec d → ℝ}
    (hne : E.Nonempty) (hE : MeasurableSet E) (hε : 0 < ε) {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal)
    (a : ℝ) (hu : IntegrableOn u (euclideanBall x (4 * regularizedDepth E ε x) ∩ E))
    {L : ℝ≥0} (hL : LipschitzWith L (cutoff (d := d))) :
    ∃ δ > 0, let t := regularizedDepth E ε x
      let v := (volume (euclideanBall x (4 * t))).toReal
      let c := θ / (8 : ℝ) ^ d / 2
      LipschitzOnWith (((L : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) *
        (c⁻¹ + (c ^ 2)⁻¹) / (t * v) * ∫ y in euclideanBall x (4 * t) ∩ E, |u y - a|).toNNReal)
        (regularizedAverage E ε u) (ball x δ) := by
  obtain ⟨_, _, hb, _, _⟩ := cutoff_properties d
  let t := regularizedDepth E ε x
  let B := euclideanBall x (4 * t)
  let S := B ∩ E
  let v := (volume B).toReal
  let c := θ / (8 : ℝ) ^ d / 2
  let k := (L : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) / t
  let I := ∫ y in S, |u y - a|
  let ρ := regularizedDepth E ε
  let w := radiusWeight ρ cutoff
  let f := fun z => ∫ y in E, w z y * (u y - a)
  let g := fun z => ∫ y in E, w z y
  have ht : 0 < t := hε.trans_le (le_max_right _ _)
  have hv : 0 < v := volume_euclideanBall_toReal_pos x (by positivity)
  have hc : 0 < c := by dsimp [c]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hI : 0 ≤ I := integral_nonneg (fun y => abs_nonneg (u y - a))
  have hfin := ne_top_of_le_ne_top (volume_euclideanBall_ne_top x
    (by positivity : 0 ≤ 4 * t)) (measure_mono (inter_subset_left : S ⊆ B))
  have ha : IntegrableOn (fun y => u y - a) S := hu.sub (integrableOn_const hfin)
  have hρ := regularizedDepth_lipschitz (ε := ε) hne
  obtain ⟨r, hr, hf, hfb⟩ := radiusNumerator_on_ball hL hb cutoff_eq_zero hρ ht ha
  obtain ⟨s, hs, hgl, _⟩ := radiusNumerator_on_ball hL hb cutoff_eq_zero hρ ht
    (integrableOn_const (C := (1 : ℝ)) hfin)
  have h1 : (∫ y in S, |(1 : ℝ)|) ≤ v := by
    simp only [abs_one, integral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply_univ]
    exact ENNReal.toReal_mono (volume_euclideanBall_ne_top x (by positivity))
      (measure_mono inter_subset_left)
  have hg : LipschitzOnWith ((k * v).toNNReal) g (ball x s) := by
    apply (show LipschitzOnWith ((k * ∫ y in S, |(1 : ℝ)|).toNNReal) g (ball x s) by
      simpa only [g, w, mul_one] using hgl).weaken
    exact Real.toNNReal_mono (mul_le_mul_of_nonneg_left h1 hk)
  have hgc := (hg.continuousOn x (mem_ball_self hs)).continuousAt (ball_mem_nhds x hs)
  have hmass := regularizedMass_lower hne hE hε hdens (x := x)
  have hmass' : c * v < g x := by
    rw [show θ / (8 : ℝ) ^ d = 2 * c by dsimp [c]; ring] at hmass
    linarith only [hmass, mul_pos hc hv]
  have hmass_n := hgc.eventually (Ioi_mem_nhds hmass')
  obtain ⟨t₀, ht₀, hnear⟩ := exists_lipschitzOnWith_radiusWeight_near hρ ht hL cutoff_eq_zero
  have hn : (ball x r ∩ ball x s ∩ {z | c * v < g z}) ∩ ball x t₀ ∈ 𝓝 x :=
    inter_mem (inter_mem (inter_mem (ball_mem_nhds x hr) (ball_mem_nhds x hs)) hmass_n)
      (ball_mem_nhds x ht₀)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hn
  have hδr : ball x δ ⊆ ball x r := hδsub.trans (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))
  have hδs : ball x δ ⊆ ball x s := hδsub.trans (inter_subset_left.trans (inter_subset_left.trans inter_subset_right))
  have hδg (z : Vec d) (hz : z ∈ ball x δ) : c * v ≤ g z := (hδsub hz).1.2.le
  have hquot := lipschitzOnWith_div_of_bounds (mul_pos hc hv) hI (hf.mono hδr) (hg.mono hδs)
    (fun z hz => hfb z (hδr hz)) hδg
  rw [Real.coe_toNNReal _ (mul_nonneg hk hI), Real.coe_toNNReal _ (mul_nonneg hk hv.le)] at hquot
  have halgebra : k * I / (c * v) + I * (k * v) / (c * v) ^ 2 =
      (L : ℝ) * (2 + 20 * Real.sqrt (d : ℝ)) * (c⁻¹ + (c ^ 2)⁻¹) / (t * v) * I := by
    dsimp only [k]
    field_simp [ht.ne', hv.ne', hc.ne']
  rw [halgebra] at hquot
  refine ⟨δ, hδ, ?_⟩
  have heq : EqOn (regularizedAverage E ε u) (fun z => f z / g z + a) (ball x δ) := by
    intro z hz
    have hzpos := (mul_pos hc hv).trans_le (hδg z hz)
    have hU : IntegrableOn (fun y => w z y * u y) S :=
      integrableOn_radiusWeight_mul z hL.continuous hb hu
    have hW : IntegrableOn (w z) S := by
      simpa only [mul_one] using integrableOn_radiusWeight_mul z hL.continuous hb
        (integrableOn_const (C := (1 : ℝ)) hfin)
    have hcut (b : Vec d → ℝ) : (∫ y in E, w z y * b y) = ∫ y in S, w z y * b y := by
      rw [← Measure.restrict_restrict (isOpen_euclideanBall _ _).measurableSet]
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [show w z y = 0 from (hnear y).2 hy z (hδsub hz).2, zero_mul]
    change (∫ y in E, w z y * u y) / g z = f z / g z + a
    rw [show f z = ∫ y in E, w z y * (u y - a) by rfl, hcut (fun y => u y - a), hcut u]
    simp_rw [mul_sub]
    rw [integral_sub hU (hW.mul_const a), integral_mul_const]
    have hge : (∫ y in S, w z y) = g z := by
      simpa only [mul_one] using (hcut (fun _ => 1)).symm
    rw [hge, sub_div, mul_comm (g z), mul_div_cancel_right₀ a hzpos.ne']
    ring
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz y hy
  rw [heq hz, heq hy, Real.dist_eq, add_sub_add_right_eq_sub]
  exact (Real.dist_eq _ _ ▸ hquot.dist_le_mul z hz y hy)

/-- The difference from any constant is controlled by the corresponding
local mean absolute deviation in the observation ball. -/
theorem regularizedAverage_abs_sub_le {x : Vec d} {u : Vec d → ℝ}
    (hne : E.Nonempty) (hE : MeasurableSet E) (hε : 0 < ε) {θ : ℝ} (hθ : 0 < θ)
    (hdens : ∀ z ∈ E, ∀ r > 0, θ * (volume (euclideanBall z r)).toReal ≤
      (volume (euclideanBall z r ∩ E)).toReal)
    (a : ℝ) (hu : IntegrableOn u (euclideanBall x (4 * regularizedDepth E ε x) ∩ E)) :
    let B := euclideanBall x (4 * regularizedDepth E ε x)
    |regularizedAverage E ε u x - a| ≤
      ((8 : ℝ) ^ d / θ) * ((volume B).toReal⁻¹ * ∫ y in B ∩ E, |u y - a|) := by
  obtain ⟨hsm, ⟨L, hL⟩, hb, _, _⟩ := cutoff_properties d
  let t := regularizedDepth E ε x
  let B := euclideanBall x (4 * t)
  let S := B ∩ E
  let v := (volume B).toReal
  let w := radiusWeight (regularizedDepth E ε) cutoff x
  let g := ∫ y in E, w y
  let c := θ / (8 : ℝ) ^ d
  have ht : 0 < t := hε.trans_le (le_max_right _ _)
  have hv : 0 < v := volume_euclideanBall_toReal_pos x (by positivity)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcv := mul_pos hc hv
  have hg : c * v ≤ g := regularizedMass_lower hne hE hε hdens
  have hgpos := hcv.trans_le hg
  have hfin := ne_top_of_le_ne_top (volume_euclideanBall_ne_top x
    (by positivity : 0 ≤ 4 * t)) (measure_mono (inter_subset_left : S ⊆ B))
  have hW : IntegrableOn w S := by
    simpa only [mul_one] using integrableOn_radiusWeight_mul (depth := regularizedDepth E ε) x
      hsm.continuous hb (integrableOn_const (C := (1 : ℝ)) hfin)
  have hU : IntegrableOn (fun y => w y * u y) S :=
    integrableOn_radiusWeight_mul x hsm.continuous hb hu
  obtain ⟨δ, hδ, hnear⟩ := exists_lipschitzOnWith_radiusWeight_near
    (regularizedDepth_lipschitz (ε := ε) hne) ht hL cutoff_eq_zero
  have hcut (b : Vec d → ℝ) : (∫ y in E, w y * b y) = ∫ y in S, w y * b y := by
    rw [← Measure.restrict_restrict (isOpen_euclideanBall _ _).measurableSet]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [show w y = 0 from (hnear y).2 hy x (mem_ball_self hδ), zero_mul]
  have hgs : (∫ y in S, w y) = g := by simpa only [mul_one] using (hcut (fun _ => 1)).symm
  have hshift : regularizedAverage E ε u x - a = (∫ y in S, w y * (u y - a)) / g := by
    change (∫ y in E, w y * u y) / g - a = _
    rw [hcut u]
    simp_rw [mul_sub]
    rw [integral_sub hU (hW.mul_const a), integral_mul_const, hgs, sub_div, mul_comm g,
      mul_div_cancel_right₀ a hgpos.ne']
  rw [hshift, abs_div, abs_of_pos hgpos]
  let I := ∫ y in S, |u y - a|
  have hI : 0 ≤ I := integral_nonneg (fun _ => abs_nonneg _)
  have ha : IntegrableOn (fun y => u y - a) S := hu.sub (integrableOn_const hfin)
  have hbound : |∫ y in S, w y * (u y - a)| ≤ I := by
    refine abs_integral_le_integral_abs.trans ?_
    apply integral_mono (integrableOn_radiusWeight_mul x hsm.continuous hb ha).abs ha.abs
    intro y
    change |cutoff _ * (u y - a)| ≤ |u y - a|
    rw [abs_mul, abs_of_nonneg (hb _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb _).2
  calc
    _ ≤ I / (c * v) := (div_le_div_of_nonneg_right hbound hgpos.le).trans
      (div_le_div_of_nonneg_left hI hcv hg)
    _ = ((8 : ℝ) ^ d / θ) * (v⁻¹ * I) := by
      rw [div_eq_mul_inv, mul_inv_rev, show c⁻¹ = (8 : ℝ) ^ d / θ by simp only [c, inv_div]]
      ac_rfl

end IsotropicDrift.Foundations.ExtensionCore

end
