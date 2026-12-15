/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NewtonGreen.BallKernelEnergy
public import SobolevStatements.Sobolev
public import PDEFoundation.Sobolev.Ch4.H10ToW1p

/-! # Energy of a Poisson solve with a small source region

Section 9 of an earlier version, equation A.3. Sobolev duality controls the gradient by the
load at the dual Sobolev exponent, with no factor of the solve radius.
-/

@[expose] public section

namespace IsotropicDrift.Foundations.NewtonGreen

open PDE MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The Sobolev duality energy bound for the Dirichlet Poisson equation on a ball.
The constant is independent of the solve radius. -/
theorem eLpNorm_poisson_grad_le_sobolev_dual (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ {f : Vec d → ℝ},
      MemLp f (ENNReal.ofReal ((2 * (d : ℝ)) / ((d : ℝ) + 2))) (volumeOn (euclideanBall c R)) →
      ∀ (u : H10Function (euclideanBall c R)),
        IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
          u.toH1Function f 0 →
        (eLpNorm (fun x => vecEuclideanNorm (u.toH1Function.grad x)) 2
          (volumeOn (euclideanBall c R))).toReal ≤
          C * (eLpNorm f (ENNReal.ofReal ((2 * (d : ℝ)) / ((d : ℝ) + 2)))
            (volumeOn (euclideanBall c R))).toReal := by
  obtain ⟨K, hK, hSob⟩ := exists_sobolev_constant d (by omega)
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  let C := K * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 2))
  have hC : 0 ≤ C :=
    mul_nonneg hK.le (div_nonneg (by linarith) (by linarith))
  refine ⟨C, hC, fun c R hR f hf u hu => ?_⟩
  let B := euclideanBall c R
  let P := sobolevConjugate d 2
  let Q := 2 * (d : ℝ) / ((d : ℝ) + 2)
  have hP : 1 < P := by
    change 1 < (d : ℝ) * 2 / ((d : ℝ) - 2)
    exact (lt_div_iff₀ (by linarith)).2 (by linarith)
  have hden : P - 1 = ((d : ℝ) + 2) / ((d : ℝ) - 2) := by
    change (d : ℝ) * 2 / ((d : ℝ) - 2) - 1 = _
    field_simp [show (d : ℝ) - 2 ≠ 0 by linarith]
    ring
  have hQ : P / (P - 1) = Q := by
    rw [hden]
    change ((d : ℝ) * 2 / ((d : ℝ) - 2)) / (((d : ℝ) + 2) / ((d : ℝ) - 2)) = _
    rw [div_div_div_cancel_right₀ (by linarith : (d : ℝ) - 2 ≠ 0)]
    exact congrArg (fun r : ℝ => r / ((d : ℝ) + 2)) (mul_comm _ _)
  have hconj : Real.HolderConjugate P Q := by
    rw [← hQ]
    exact Real.HolderConjugate.conjExponent hP
  have hfin := volume_euclideanBall_ne_top c hR.le
  let W := Ch4Infra.h1ToW1p hfin (p := ENNReal.ofReal 2) (by norm_num) u.toH1Function
  have hW : W.HasSupportedSmoothApproximation :=
    ⟨Ch4Infra.h10SupportedSmoothApproximationW1p hfin (by norm_num) (by norm_num) u⟩
  let g : Vec d → ℝ := fun x => vecEuclideanNorm (u.toH1Function.grad x)
  let t := (eLpNorm g 2 (volumeOn B)).toReal
  have hg : MemLp g 2 (volumeOn B) := GradMemLpOn.memLp_vecEuclideanNorm u.toH1Function.gradMemL2
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  have hU := (hSob 2 (by norm_num) hd').2 B (isOpen_euclideanBall c R) W hW
  change eLpNorm u.toH1Function.toFun (ENNReal.ofReal P) (volumeOn B) ≤
    ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal 2) (volumeOn B) at hU
  have hU' : eLpNorm u.toH1Function.toFun (ENNReal.ofReal P) (volumeOn B) ≤ ENNReal.ofReal (C * t) := by
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
    simpa using hU
  have hpair := abs_integral_mul_le_of_eLpNorm hconj.symm hf hU' (mul_nonneg hC ht)
  have hswap : (∫ x in B, u.toH1Function.toFun x * f x) = ∫ x in B, f x * u x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  change |∫ x in B, u.toH1Function.toFun x * f x| ≤ _ at hpair
  rw [hswap, ← integral_grad_pair_eq_load hu u] at hpair
  have hs : t ^ 2 = ∫ x in B, vecNormSq (u.toH1Function.grad x) := by
    simpa only [t, g, vecEuclideanNorm_sq] using toReal_eLpNorm_two_sq_eq_integral_sq hg
  change |∫ x in B, vecNormSq (u.toH1Function.grad x)| ≤ _ at hpair
  rw [← hs, abs_of_nonneg (sq_nonneg _)] at hpair
  change t ≤ C * (eLpNorm f (ENNReal.ofReal Q) (volumeOn B)).toReal
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    positivity
  · apply (le_of_mul_le_mul_right ?_ h)
    calc
      t * t = t ^ 2 := (pow_two _).symm
      _ ≤ _ := hpair
      _ = _ := by ring

/-- A load carried by a smaller region pays its own volume in the energy
estimate. For volume comparable to D^d and a normalized L^{2d} test,
the right side has size D^(1−d/2), as in Section 9 of an earlier version, equation A.3. -/
theorem eLpNorm_poisson_grad_le_sourceVolume (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Vec d) {R : ℝ}, 0 < R → ∀ {A : Set (Vec d)},
      MeasurableSet A → A ⊆ euclideanBall c R → ∀ {f : Vec d → ℝ},
      MemLp f (ENNReal.ofReal (2 * (d : ℝ))) (volumeOn A) →
      ∀ (u : H10Function (euclideanBall c R)),
        IsWeakDivergenceFormH10SolutionOn (fun _ => (1 : Mat d)) (euclideanBall c R)
          u.toH1Function (A.indicator f) 0 →
        (eLpNorm (fun x => vecEuclideanNorm (u.toH1Function.grad x)) 2
          (volumeOn (euclideanBall c R))).toReal ≤
          C * (volume A).toReal ^ (((d : ℝ) + 1) / (2 * (d : ℝ))) *
            (eLpNorm f (ENNReal.ofReal (2 * (d : ℝ))) (volumeOn A)).toReal := by
  obtain ⟨C, hC, he⟩ := eLpNorm_poisson_grad_le_sobolev_dual hd
  refine ⟨C, hC, fun c R hR A hA hAB f hf u hu => ?_⟩
  let B := euclideanBall c R
  let P := 2 * (d : ℝ)
  let Q := P / ((d : ℝ) + 2)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : 0 < P := by dsimp [P]; linarith
  have hQ : 0 < Q := div_pos hP (by linarith)
  have hQP : ENNReal.ofReal Q ≤ ENNReal.ofReal P :=
    ENNReal.ofReal_le_ofReal (div_le_self hP.le (by linarith))
  let s := ((d : ℝ) + 1) / (2 * (d : ℝ))
  have hs : 0 ≤ s := div_nonneg (by linarith : 0 ≤ (d : ℝ) + 1) hP.le
  have hv := ne_top_of_le_ne_top (volume_euclideanBall_ne_top c hR.le) (measure_mono hAB)
  let : IsFiniteMeasure (volumeOn A) := Ch4Infra.isFiniteMeasure_volumeOn_of_ne_top hv
  have hfQ : MemLp (A.indicator f) (ENNReal.ofReal Q) (volumeOn B) :=
    ((memLp_indicator_iff_restrict hA).2 (hf.mono_exponent hQP)).mono_measure Measure.restrict_le_self
  have hnorm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hQP hf.aestronglyMeasurable
  have hq : 1 / Q - 1 / P = s := by
    dsimp [Q, P, s]
    field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) + 2 ≠ 0 by linarith]
    ring
  have hvol : volumeOn A univ = volume A := by simp [volumeOn]
  rw [ENNReal.toReal_ofReal hQ.le, ENNReal.toReal_ofReal hP.le, hq, hvol] at hnorm
  have hb : (eLpNorm f (ENNReal.ofReal Q) (volumeOn A)).toReal ≤
      (eLpNorm f (ENNReal.ofReal P) (volumeOn A)).toReal * (volume A).toReal ^ s := by
    have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hf.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg hs hv)) hnorm
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at ht
  have hN : eLpNorm (A.indicator f) (ENNReal.ofReal Q) (volumeOn B) =
      eLpNorm f (ENNReal.ofReal Q) (volumeOn A) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hA]
    change eLpNorm f (ENNReal.ofReal Q) ((volume.restrict B).restrict A) = _
    rw [Measure.restrict_restrict_of_subset hAB]
  have h := he c hR hfQ u hu
  change _ ≤ C * (eLpNorm (A.indicator f) (ENNReal.ofReal Q) (volumeOn B)).toReal at h
  rw [hN] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hb hC).trans_eq ?_)
  change C * ((eLpNorm f (ENNReal.ofReal P) (volumeOn A)).toReal * (volume A).toReal ^ s) =
    C * (volume A).toReal ^ s * _
  ring

end

end IsotropicDrift.Foundations.NewtonGreen
