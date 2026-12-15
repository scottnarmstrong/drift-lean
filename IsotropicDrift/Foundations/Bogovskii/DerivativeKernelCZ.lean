/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.TruncatedDerivative
public import IsotropicDrift.Foundations.Bogovskii.KernelStopping
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Difference estimates for the derivative kernel and its transpose
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

private theorem vecEuclideanNorm_sub_le_ballDiameter {d : ℕ} {c x z : Vec d} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ euclideanBall c R) (hz : z ∈ euclideanBall c R) :
    vecEuclideanNorm (x - z) ≤ 2 * R := by
  have h₁ := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
  have h₂ := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hz
  have h := vecEuclideanNorm_add_le (x - c) (c - z)
  rw [show x - c + (c - z) = x - z by abel, vecEuclideanNorm_sub_comm c z] at h
  exact h.trans (by linarith only [h₁, h₂])

private theorem half_distance_le_of_perturb {d : ℕ} (x y z : Vec d)
    (h : 2 * vecEuclideanNorm (z - y) ≤ vecEuclideanNorm (x - y)) :
    vecEuclideanNorm (x - y) / 2 ≤ vecEuclideanNorm (x - z) := by
  have h' := vecEuclideanNorm_add_le (x - z) (z - y)
  rw [show x - z + (z - y) = x - y by abel] at h'
  linarith only [h, h']

private theorem exists_lipschitz_vecEuclideanNorm_of_contDiff {d : ℕ} {g : Vec d → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |g x - g y| ≤ C * vecEuclideanNorm (x - y) := by
  obtain ⟨C, hC⟩ := (hg.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hgc.fderiv (𝕜 := ℝ))
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC₀, fun x y => ?_⟩
  have h := (convex_univ (𝕜 := ℝ) (E := Vec d)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg.differentiable_one z) (fun z _ => hC z) (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_le_vecEuclideanNorm _) hC₀)

/-- A compact smooth density gives cutoff-independent difference constants
for the differentiated kernel in both variables. The bound on the kernel
itself may depend on the truncation. -/
theorem exists_truncatedRay_kernelSourceDifference {d : ℕ} (hd : 0 < d)
    {V : Set (Vec d)} {c : Vec d} {R : ℝ} (hR : 0 < R) (hV : V ⊆ euclideanBall c R)
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ euclideanBall c R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {a : ℝ → ℝ}, Measurable a →
      (∀ s ∈ Ioc (0 : ℝ) 1, |a s| ≤ 1) → ∀ {ε : ℝ}, 0 < ε →
      ∃ M : ℝ, 0 ≤ M ∧
        KernelSourceDifference V (scalarRayIntegral (d - 1) (truncatedRayWeight ε a) g) A M ∧
        KernelSourceDifference V (fun x z => scalarRayIntegral (d - 1)
          (truncatedRayWeight ε a) g z x) A M := by
  obtain ⟨C, hC, hLip⟩ := exists_lipschitz_vecEuclideanNorm_of_contDiff hg hgc
  let D := (2 : ℝ) ^ d * (2 * R) ^ (d + 1) * C
  let A := D * (2 : ℝ) ^ (d + 1)
  have hA : 0 ≤ A := by dsimp only [A, D]; positivity
  refine ⟨A, hA, ?_⟩
  intro a ha ha₁ ε hε
  let b := truncatedRayWeight ε a
  let K := scalarRayIntegral (d - 1) b g
  have hb := measurable_truncatedRayWeight ha ε
  have hb₁ (v : ℝ) (_ : 0 < v) := abs_truncatedRayWeight_le_one ha₁ hε.le v
  have hbL (v : ℝ) (hv : ε⁻¹ < v) : b v = 0 := by
    have hv₀ : 0 < v := (inv_pos.mpr hε).trans hv
    have h : (1 + v)⁻¹ ≤ ε := by
      rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < 1 + v)]
      have hc := (inv_lt_iff_one_lt_mul₀ hε).mp hv
      nlinarith only [hc, hε]
    exact indicator_of_notMem (fun he => (not_lt.mpr h) (show ε < (1 + v)⁻¹ from he.1)) a
  obtain ⟨M₀, hM₀⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have hM₀' : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  let M := ε⁻¹ * ((1 + ε⁻¹) ^ (d - 1) * M₀)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hK (x z : Vec d) : |K x z| ≤ M :=
    abs_scalarRayIntegral_le_of_weight_support hg.continuous
      (fun x => by simpa only [Real.norm_eq_abs] using hM₀ x) hb hb₁ (inv_nonneg.mpr hε.le) hbL _ x z
  have hm : Measurable (Function.uncurry K) := measurable_scalarRayIntegral hg.continuous _ hb
  have hg0 (x : Vec d) (hx : x ∉ euclideanBall c R) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => hx (hgs hh))
  have hdiff {x x' z z' : Vec d} (hx : x ∈ V) (hx' : x' ∈ V)
      {r : ℝ} (hr : 0 < r) (hrR : r ≤ 2 * R)
      (h₁ : r ≤ vecEuclideanNorm (x - z)) (h₂ : r ≤ vecEuclideanNorm (x' - z')) :
      |K x z - K x' z'| ≤ D *
        (vecEuclideanNorm (x - x') + vecEuclideanNorm (z - z')) / r ^ (d + 1) := by
    have h := abs_scalarRayIntegral_sub_le hg.continuous hR hr hrR hg0 hC hLip
      (hV hx) (hV hx') h₁ h₂ (d - 1) hb hb₁
    rwa [show d - 1 + 1 = d by omega, show d - 1 + 2 = d + 1 by omega, ← mul_assoc] at h
  have himage {x y z : Vec d} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
      (hxy : 0 < vecEuclideanNorm (x - y))
      (hpert : 2 * vecEuclideanNorm (z - y) ≤ vecEuclideanNorm (x - y)) :
      vecEuclideanNorm (x - y) / 2 ≤ 2 * R ∧
        vecEuclideanNorm (x - y) / 2 ≤ vecEuclideanNorm (x - y) ∧
        vecEuclideanNorm (x - y) / 2 ≤ vecEuclideanNorm (x - z) := by
    have h := vecEuclideanNorm_sub_le_ballDiameter hR (hV hx) (hV hy)
    exact ⟨by linarith only [hR, h], by linarith only [hxy], half_distance_le_of_perturb x y z hpert⟩
  have hcalc (r u : ℝ) :
      D * u / (r / 2) ^ (d + 1) = A * u / r ^ (d + 1) := by
    rw [div_pow, div_div_eq_mul_div]
    dsimp only [A]
    ring
  refine ⟨M, hM, ⟨hm, fun x _ z _ => hK x z, hA, ?_⟩,
    ⟨hm.comp measurable_swap, fun x _ z _ => hK z x, hA, ?_⟩⟩
  · intro x hx y hy z hz hxy hpert
    obtain ⟨hrR, hr₁, hr₂⟩ := himage hx hy hz hxy hpert
    have h := hdiff hx hx (half_pos hxy) hrR hr₂ hr₁
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, zero_add, hcalc] at h
    exact h
  · intro x hx y hy z hz hxy hpert
    obtain ⟨hrR, hr₁, hr₂⟩ := himage hx hy hz hxy hpert
    have hr₁' : vecEuclideanNorm (x - y) / 2 ≤ vecEuclideanNorm (y - x) :=
      hr₁.trans_eq (vecEuclideanNorm_sub_comm x y)
    have hr₂' : vecEuclideanNorm (x - y) / 2 ≤ vecEuclideanNorm (z - x) :=
      hr₂.trans_eq (vecEuclideanNorm_sub_comm x z)
    have h := hdiff hz hy (half_pos hxy) hrR hr₂' hr₁'
    rw [sub_self, vecEuclideanNorm_eq_zero_iff.mpr rfl, add_zero, hcalc] at h
    exact h

end IsotropicDrift.Foundations.Bogovskii
