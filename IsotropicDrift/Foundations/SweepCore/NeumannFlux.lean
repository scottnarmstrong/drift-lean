/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Foundations.NeumannForms.NeumannSolveFamily

/-!
# The Neumann current in one sweep ball

The zero-extended Neumann gradient in Section 8 has divergence
minus the mean-zero collar source. Both unnormalized estimates hold
for the same gradient because the Neumann equation determines it a.e.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace IsotropicDrift.Foundations.SweepCore

open PDE NeumannForms IsotropicDrift.Construction

variable {d : ℕ}

private theorem neumann_unnormalized {U : Set (Vec d)}
    (hpos : 0 < volume U) (hfin : volume U < ∞) {p : ℝ≥0∞}
    (g : Vec d → ℝ) (w : Vec d → Vec d) {K : ℝ}
    (h : euclideanFieldELpMeanNormOn U p w ≤ ENNReal.ofReal K * eLpMeanNormOn U p g) :
    vecLpNorm p U w ≤ ENNReal.ofReal K * eLpNorm g p (volume.restrict U) := by
  change euclideanFieldELpNormOn U p w ≤ ENNReal.ofReal K * eLpNormOn U p g
  rw [euclideanFieldELpNormOn_eq_volume_rpow_mul hpos hfin,
    eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hpos hfin, ← mul_left_comm]
  exact mul_le_mul_right h _

private theorem eq_weakSolution {U : Set (Vec d)} {u : H1Function U}
    {g : Vec d → ℝ} (hg : MemLp g 2 (volumeOn U))
    (h : ∀ v : H1Function U, (∫ x in U, vecDot (u.grad x) (v.grad x)) = ∫ x in U, g x * v x) :
    Neumann.IsWeakSolution u g 0 := by
  refine ⟨hg, fun _ => MemLp.zero, fun v => ?_⟩
  rw [h v]
  simp [vecDot]

/-- The mean-zero Neumann solve gives both printed unnormalized bounds
on a single solution (Section 8), uniformly over the ball. -/
theorem exists_sweepNeumann (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R →
      let U := euclideanBall c R
      ∀ {g : Vec d → ℝ}, MemLp g (2 * d : ℕ) (volumeOn U) → MeanZeroOn U g →
      ∃ u : H1Function U, Neumann.IsWeakSolution u g 0 ∧
        VecMemLp (2 * d : ℕ) U u.grad ∧
        (∀ p ∈ ({2, ((2 * d : ℕ) : ℝ≥0∞)} : Set ℝ≥0∞),
          vecLpNorm p U u.grad ≤ ENNReal.ofReal (C * R) * eLpNorm g p (volumeOn U)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (2 : ℝ) ≤ 2 * d := by linarith only [hd']
  have hcast : ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ≥0∞) :=
    by exact_mod_cast (ENNReal.ofReal_natCast (2 * d))
  obtain ⟨C₂, hC₂, hsolve₂⟩ := exists_neumannSolve hd (s := 2) (q := 2)
    (by norm_num) (by norm_num) (by simp)
  obtain ⟨Cq, hCq, hsolveq⟩ := exists_neumannSolve hd (s := 2 * d) (q := 2 * d)
    (lt_of_lt_of_le one_lt_two hp) hp (by simp)
  let C := max C₂ Cq
  refine ⟨C, hC₂.trans (le_max_left _ _), ?_⟩
  intro c R hR U g hg hg₀
  have h₂ : (2 : ℝ≥0∞) ≤ ((2 * d : ℕ) : ℝ≥0∞) :=
    by exact_mod_cast (show 2 ≤ 2 * d by omega)
  let : IsFiniteMeasure (volumeOn U) := isFiniteMeasure_volumeOn_euclideanBall c hR.le
  have hg₂ := hg.mono_exponent h₂
  have hpos : 0 < volume U := volume_euclideanBall_pos c hR
  have hfin : volume U < ∞ := (isOpenBoundedConvexDomain_euclideanBall c hR).volume_lt_top
  have hsolve :
      NeumannSolve U (2 * d) (2 * d) (Cq * R) := (hsolveq c hR).1
  obtain ⟨⟨u, _, heq⟩, hq⟩ := hsolve g (hcast.symm ▸ hg) hg₀
  obtain ⟨hmem, hqbound⟩ := hq u heq
  have h₂solve : NeumannSolve U 2 2 (C₂ * R) := (hsolve₂ c hR).1
  obtain ⟨_, h₂bound⟩ := h₂solve g (by simpa only [ENNReal.ofReal_ofNat] using hg₂) hg₀
  obtain ⟨_, h₂norm⟩ := h₂bound u heq
  refine ⟨u, eq_weakSolution hg₂ heq, hcast ▸ hmem, fun p hp_mem => ?_⟩
  rcases hp_mem with (h₂p | hqp)
  · rw [h₂p]
    have hraw := neumann_unnormalized hpos hfin g u.grad h₂norm
    rw [ENNReal.ofReal_ofNat] at hraw
    exact hraw.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le)) _)
  · rw [mem_singleton_iff] at hqp
    rw [hqp]
    have hraw := neumann_unnormalized hpos hfin g u.grad hqbound
    rw [hcast] at hraw
    exact hraw.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le)) _)

/-- The zero extension of the Neumann gradient gives the ambient
divergence sign in Section 8. -/
theorem sweepNeumann_zeroExtension_identity {c : Vec d} {R : ℝ}
    {g : Vec d → ℝ} {u : H1Function (euclideanBall c R)}
    (hu : Neumann.IsWeakSolution u g 0) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ x, vecDot ((euclideanBall c R).indicator u.grad x) (classicalGradient φ x)) =
      ∫ x in euclideanBall c R, g x * φ x := by
  let v : H1Function (univ : Set (Vec d)) :=
    (W1pFunction.ofContDiff isOpen_univ (hφ.of_le (by simp)) hφc 2).toH1Function
  have h := hu.zeroExtension_identity (isOpen_euclideanBall c R) (subset_univ _) v
  simp only [setIntegral_univ, Pi.zero_apply, sub_zero] at h
  change (∫ x, vecDot ((euclideanBall c R).indicator u.grad x) (classicalGradient φ x)) =
    ∫ x, (euclideanBall c R).indicator g x * φ x at h
  rw [h, ← integral_indicator (measurableSet_euclideanBall c R)]
  congr 1
  funext x
  by_cases hx : x ∈ euclideanBall c R <;> simp [hx]

end IsotropicDrift.Foundations.SweepCore
