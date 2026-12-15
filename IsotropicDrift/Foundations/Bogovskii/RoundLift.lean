/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.Bogovskii.RoundLpInverse

/-!
# Euclidean value estimate for the annular gauge lift

For the Bogovskiĭ operators and Section 2 of an earlier version.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.Foundations.Bogovskii

open PDE

/-- The componentwise (L^p) estimates control the Euclidean norm
of a finite-dimensional representative. -/
theorem eLpNorm_vecEuclideanNorm_le_sum {d : ℕ} {μ : Measure (Vec d)}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {F : Vec d → Vec d}
    (hF : ∀ i, AEStronglyMeasurable (fun x => F x i) μ) :
    eLpNorm (fun x => vecEuclideanNorm (F x)) p μ ≤
      ∑ i, eLpNorm (fun x => F x i) p μ := by
  let H := fun (i : Fin d) (x : Vec d) => |F x i|
  have hS := continuous_vecEuclideanNorm.comp_aestronglyMeasurable
    (AEMeasurable.of_eval (fun i => (hF i).aemeasurable)).aestronglyMeasurable
  calc
    _ ≤ eLpNorm (∑ i, H i) p μ := by
      apply eLpNorm_mono hS
      intro x
      rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg _), Finset.sum_apply,
        Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))]
      exact vecEuclideanNorm_le_sum_abs _
    _ ≤ ∑ i, eLpNorm (H i) p μ := eLpNorm_sum_le hp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [H, ← Real.norm_eq_abs]
      exact eLpNorm_norm _ (hF i)

/-- For the two gauge radii, one zero-trace lifting of (F) has both
the (L^{2d}) derivative bound and the (L^2) value bound with the
prescribed power of the gauge radius. -/
theorem exists_annular_gauge_lift {d : ℕ} (hd : 1 < d) :
    let p := ENNReal.ofReal (2 * (d : ℝ))
    ∃ C B : ℝ≥0∞, C ≠ ⊤ ∧ B ≠ ⊤ ∧ ∀ (c : Vec d) {G : ℝ}, 0 < G →
      let U := roundAnnulus c (1.51 * G) (1.67 * G)
      ∀ {f : Vec d → ℝ}, MemLp f p (volumeOn U) → (∫ x in U, f x) = 0 →
        ∃ w : Fin d → W1pFunction U p, (∀ i, (w i).HasSupportedSmoothApproximation) ∧
          (∀ᵐ x ∂volumeOn U, ∑ i, (w i).grad x i = f x) ∧
          (∀ i j, eLpNorm (fun x => (w i).grad x j) p (volumeOn U) ≤ C * eLpNorm f p (volumeOn U)) ∧
          eLpNorm (fun x => vecEuclideanNorm (fun i => w i x)) 2 (volumeOn U) ≤
            (ENNReal.ofReal G * B) * eLpNorm f 2 (volumeOn U) := by
  have hq : (2 : ℝ) < 2 * (d : ℝ) := by exact_mod_cast (show 2 < 2 * d by omega)
  obtain ⟨C, B, hC, hB, hsol⟩ := exists_annular_bogovskii_high hd hq
    (a := 1.51 / 1.67) (by norm_num) (by norm_num)
  refine ⟨C, d * ENNReal.ofReal 1.67 * B, hC,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ENNReal.ofReal_ne_top) hB, ?_⟩
  intro c G hG
  dsimp only
  have hr : 0 < 1.67 * G := mul_pos (by norm_num) hG
  have hscale : 1.67 * G * (1.51 / 1.67) = 1.51 * G := by ring
  have hs := @hsol c (1.67 * G) hr
  rw [hscale] at hs
  intro f hf hm
  obtain ⟨w, hw, hdiv, hgrad, hval⟩ := hs hf hm
  refine ⟨w, hw, hdiv, hgrad, ?_⟩
  apply (eLpNorm_vecEuclideanNorm_le_sum (by norm_num)
    (fun i => (w i).memLp.aestronglyMeasurable)).trans
  apply (Finset.sum_le_sum fun i _ => hval i).trans_eq
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
  ring

end IsotropicDrift.Foundations.Bogovskii
