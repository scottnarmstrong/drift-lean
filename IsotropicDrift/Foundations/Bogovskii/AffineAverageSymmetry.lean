/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.AffineAverage
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convex.Topology

/-!
# Endpoint symmetry and support of affine averages

For the affine path in Section 2 of an earlier version and Section 4 of an earlier version.
Interchanging the endpoints lets the smooth-data argument use only
affine maps with a bounded dilation. The same geometry gives support.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The density at an intermediate time is unchanged on interchanging
source and centre and using complementary time. -/
theorem integral_affineDensity_swap {d : ℕ} (f θ : Vec d → ℝ) (x : Vec d)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∫ z, affineDensity f θ s x z) = ∫ y, affineDensity θ f (1 - s) x y := by
  let r := (1 - s) / s
  have hs₀ : 0 < s := hs.1
  have h₁s : 0 < 1 - s := sub_pos.mpr hs.2
  have hr : 0 < r := div_pos h₁s hs₀
  have harg (z : Vec d) : z + s⁻¹ • (x - z) = x + r • (x - z) := by
    ext i
    simp only [r, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  let g : Vec d → ℝ := fun y => θ y * f (y + (1 - s)⁻¹ • (x - y))
  have hg (z : Vec d) :
      f z * θ (z + s⁻¹ • (x - z)) = g (x + r • (x - z)) := by
    have hback : (x + r • (x - z)) + (1 - s)⁻¹ • (x - (x + r • (x - z))) = z := by
      simp only [sub_add_cancel_left, smul_neg, smul_smul]
      rw [← neg_smul, add_assoc, ← add_smul, show r + -((1 - s)⁻¹ * r) = -1 by
        dsimp only [r]
        field_simp
        ring]
      rw [neg_one_smul, neg_sub, add_sub_cancel]
    simp only [g, hback, harg, mul_comm]
  have hchange : (∫ z : Vec d, g (x + r • (x - z))) =
      (r ^ d)⁻¹ * ∫ y, g y := by
    rw [integral_sub_left_eq_self (fun y : Vec d => g (x + r • y)) volume x]
    rw [Measure.integral_comp_smul_of_nonneg (f := fun y : Vec d => g (x + y)) volume r (hR := hr.le)]
    rw [Module.finrank_fin_fun, smul_eq_mul, integral_add_left_eq_self]
  simp_rw [affineDensity, hg, integral_const_mul]
  rw [hchange, ← mul_assoc, ← mul_inv, ← mul_pow]
  rw [show s * r = 1 - s by dsimp only [r]; field_simp]

/-- If both endpoints belong to a convex set, the spatial affine
density vanishes outside that set for time between zero and one. -/
theorem affineDensity_eq_zero_of_notMem_convex {d : ℕ}
    {K : Set (Vec d)} (hK : Convex ℝ K) {f θ : Vec d → ℝ}
    (hf : ∀ z ∉ K, f z = 0) (hθ : ∀ y ∉ K, θ y = 0)
    {x : Vec d} (hx : x ∉ K) (z : Vec d) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    affineDensity f θ s x z = 0 := by
  by_cases hz : z ∈ K
  · let y := z + s⁻¹ • (x - z)
    have hy : y ∉ K := by
      intro hy
      have hmem := hK hz hy (sub_nonneg.mpr hs.2) hs.1.le (sub_add_cancel 1 s)
      have he : (1 - s) • z + s • y = x := by
        dsimp only [y]
        rw [smul_add, smul_smul, mul_inv_cancel₀ hs.1.ne', one_smul,
          ← add_assoc, ← add_smul, sub_add_cancel, one_smul, add_sub_cancel]
      exact hx (he ▸ hmem)
    unfold affineDensity
    rw [hθ _ hy, mul_zero, mul_zero]
  · simp only [affineDensity, hf _ hz, zero_mul, mul_zero]

/-- A time average is supported in any closed convex region containing
both endpoint supports. -/
theorem tsupport_affineAverage_subset {d : ℕ}
    {K : Set (Vec d)} (hK : Convex ℝ K) (hKc : IsClosed K) {f θ : Vec d → ℝ}
    (hf : tsupport f ⊆ K) (hθ : tsupport θ ⊆ K) {T : Set ℝ}
    (hT : MeasurableSet T) (hs : T ⊆ Ioc 0 1) (a : ℝ → ℝ) :
    tsupport (affineAverage T a f θ) ⊆ K := by
  apply closure_minimal _ hKc
  intro x hx
  by_contra h
  apply hx
  rw [affineAverage, setIntegral_congr_fun hT (g := fun _ => 0), integral_zero]
  intro s hst
  simp only [affineDensity_eq_zero_of_notMem_convex hK
    (fun z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hf h)))
    (fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hθ h))) h _ (hs hst),
    integral_zero, mul_zero]

/-- Compactly supported endpoint densities give a compactly supported
average. -/
theorem hasCompactSupport_affineAverage {d : ℕ} {f θ : Vec d → ℝ}
    (hf : HasCompactSupport f) (hθ : HasCompactSupport θ)
    {T : Set ℝ} (hT : MeasurableSet T) (hs : T ⊆ Ioc 0 1) (a : ℝ → ℝ) :
    HasCompactSupport (affineAverage T a f θ) := by
  obtain ⟨R, hR⟩ := (hf.union hθ).isBounded.subset_closedBall (0 : Vec d)
  exact (isCompact_closedBall (0 : Vec d) R).of_isClosed_subset isClosed_closure
    (tsupport_affineAverage_subset (convex_closedBall _ _) Metric.isClosed_closedBall
      (subset_union_left.trans hR) (subset_union_right.trans hR) hT hs a)

end IsotropicDrift.Foundations.Bogovskii
