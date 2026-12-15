/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.NlW1
import IsotropicDrift.Foundations.SobolevAdapt.LocalProduct

/-!
# `NlW1` from local `W^{1,2d}` information

`NlW1 u Du` follows from `UpdResH1 u Du` together with `u, ∂ᵢu ∈ L^{2d}_loc` (Morrey on balls), and a
function in `W^{1,2d}` of every ball centred at the origin is `NlW1` for some gradient
(Section 11, used for the skew potential `𝕛_ν`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- `UpdResH1` together with `L^{2d}_loc` bounds on the function and its gradient is `NlW1`
(`d ≥ 3`, Morrey). -/
theorem nlW1_of_h1_lp (hd : 3 ≤ d) {u : Vec d → ℝ} {Du : Vec d → Vec d} (h : UpdResH1 u Du)
    (hu : MemLpLocOn univ (2 * d : ℕ) u)
    (hDu : ∀ i, MemLpLocOn univ (2 * d : ℕ) (fun x => Du x i)) : NlW1 u Du := by
  refine ⟨⟨h, ?_⟩, hDu⟩
  have hp : (2 * d : ℕ) = ENNReal.ofReal (2 * d) := by
    have : (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) := by push_cast; ring
    rw [this, ENNReal.ofReal_natCast]
  have hloc : W1pLoc univ (ENNReal.ofReal (2 * d)) u := by
    intro V _ hVc _
    refine ⟨⟨u, Du, ?_, fun i => ?_, h.weak.restrict ?_ (subset_univ _)⟩,
      Eventually.of_forall fun _ => rfl⟩
    · rw [← hp]
      exact (hu _ hVc (subset_univ _)).mono_measure
        (Measure.restrict_mono_set _ subset_closure)
    · rw [← hp]
      exact (hDu i _ hVc (subset_univ _)).mono_measure
        (Measure.restrict_mono_set _ subset_closure)
    · assumption
  intro K hK _
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Vec d)
  have hB := SobolevAdapt.memLp_top_of_w1pLoc (by omega : 0 < d) (U := univ)
    (V := Metric.ball (0 : Vec d) R) isOpen_univ Metric.isOpen_ball
    (Metric.isBounded_ball.isCompact_closure) (subset_univ _) hloc
  exact hB.mono_measure (Measure.restrict_mono_set _ hR)

private theorem exists_ball_cover {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ k : ℕ, K ⊆ euclideanBall (0 : Vec d) (k + 1) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuous_vecEuclideanNorm (d := d)).continuousOn
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨k, fun x hx => ?_⟩
  have h := mem_euclideanBall_iff_vecEuclideanNorm_lt (d := d) (x₀ := 0) (x := x)
    (show (0 : ℝ) < k + 1 by positivity)
  rw [h, sub_zero]
  have := hC x hx
  rw [Real.norm_of_nonneg (vecEuclideanNorm_nonneg x)] at this
  linarith only [this, hk]

/-- A function of `W^{1,2d}(B_{k+1}(0))` for every `k` is `NlW1` for some gradient. -/
theorem exists_nlW1_of_balls (hd : 3 ≤ d) {u : Vec d → ℝ}
    (h : ∀ k : ℕ, MemW1p (euclideanBall (0 : Vec d) (k + 1)) (2 * d : ℕ) u) :
    ∃ Du : Vec d → Vec d, NlW1 u Du := by
  have h2 : (2 : ℝ≥0∞) ≤ (2 * d : ℕ) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
  have h1 : (1 : ℝ≥0∞) ≤ (2 * d : ℕ) := one_le_two.trans h2
  obtain ⟨Du, hDu⟩ := updRes_exists_h1_of_balls h2 h
  choose v hv using h
  refine ⟨Du, nlW1_of_h1_lp hd hDu ?_ ?_⟩
  · intro K hK _
    obtain ⟨k, hk⟩ := exists_ball_cover hK
    have := (v k).memLp
    rw [hv k] at this
    exact this.mono_measure (Measure.restrict_mono_set _ hk)
  · intro i K hK _
    obtain ⟨k, hk⟩ := exists_ball_cover hK
    have hBo : IsOpen (euclideanBall (0 : Vec d) (k + 1)) := isOpen_euclideanBall _ _
    have hweak : HasWeakGradientOn (euclideanBall (0 : Vec d) (k + 1)) u (v k).grad := by
      have := (v k).hasWeakGradient
      rwa [hv k] at this
    have hl : LocallyIntegrableOn (fun x => (v k).grad x i) (euclideanBall (0 : Vec d) (k + 1))
        volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (((v k).gradMemLp i).locallyIntegrable h1)
    have hae := HasWeakPartialDerivOn.ae_eq hBo
      ((hDu.locallyIntegrable_grad i).locallyIntegrableOn _) hl
      ((hDu.weak.restrict hBo (subset_univ _)) i) (hweak i)
    refine (((v k).gradMemLp i).mono_measure (Measure.restrict_mono_set _ hk)).ae_eq ?_
    rw [volumeOn] at hae
    exact EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hk hae)

end IsotropicDrift.Construction

end
