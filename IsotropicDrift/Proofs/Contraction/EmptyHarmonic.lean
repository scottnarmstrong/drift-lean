/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Frozen.Defs.Cube
public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Sobolev.ClassicalLaplacian
public import PDEFoundation.Sobolev.Mean
public import PDEFoundation.Ambient.MatrixPerturbation
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Proofs.Contraction.HarmonicReplacement
import IsotropicDrift.Proofs.Contraction.HarmonicInterior
import PDEFoundation.PDE.PerturbationL2
import PDEFoundation.Sobolev.H1.ZeroExtension

/-! # The harmonic input with no obstacle

On the central ball the original solution and its harmonic replacement
have the same boundary class. Restricting the error to the inner ball
costs only a fixed ratio of volumes.
-/

public section

open PDE MeasureTheory Set
open scoped ContDiff

namespace IsotropicDrift.Proofs.Contraction

variable {d : ℕ}

private theorem restrict_h10_flux {U V : Set (Vec d)}
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) (F : Vec d → Vec d)
    (h : ∀ ψ : H10Function U, ∫ x in U, vecDot (F x) (ψ.grad x) = 0)
    (ψ : H10Function V) : ∫ x in V, vecDot (F x) (ψ.grad x) = 0 := by
  have htest := h (ψ.zeroExtend hU hV hVU)
  rw [H10Function.zeroExtend_grad] at htest
  have hpoint (x : Vec d) : vecDot (F x) (V.indicator ψ.grad x) =
      V.indicator (fun y => vecDot (F y) (ψ.grad y)) x := by
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      simp [vecDot]
  simp only [hpoint] at htest
  rwa [integral_indicator hV.measurableSet, Measure.restrict_restrict_of_subset hVU] at htest

private theorem weakSolution_of_h10_flux {V : Set (Vec d)} (hV : IsOpen V)
    {b : CoeffField d} {κ : ℝ}
    (hb : ∀ i j, AEMeasurable (fun x => b x i j) (volumeOn V))
    (hclose : ∀ᵐ x ∂volumeOn V, IsMatrixPerturbationLE κ (b x) 1)
    (u : H1Function V)
    (hsol : ∀ ψ : H10Function V,
      ∫ x in V, vecDot (matVecMul (b x) (u.grad x)) (ψ.grad x) = 0) :
    IsWeakDivergenceFormSolutionOn b V u 0 0 := by
  intro ψ
  have hf := memVectorL2On_matVecMul_of_isMatrixPerturbationLE hb hclose u.gradMemL2
  have htest := hsol (H10Function.ofContDiff hV ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset)
  have hgrad (x : Vec d) :
      (H10Function.ofContDiff hV ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset).grad x =
        ψ.grad x := rfl
  have hzero (v : Vec d) : vecDot 0 v = 0 := by simp [vecDot]
  have hforce : IntegrableOn (fun x => vecDot ((0 : Vec d → Vec d) x) (ψ.grad x)) V := by
    simp only [Pi.zero_apply, hzero]
    exact integrable_zero (Vec d) ℝ (volume.restrict V)
  refine ⟨⟨integrableOn_vecDot_of_memVectorL2On hf ψ.grad_memVectorL2On,
    by simp, hforce⟩, ?_⟩
  simpa only [Pi.zero_apply, zero_mul, hzero, integral_zero, sub_zero, hgrad] using htest

/-- The dimensional comparison required at Section 10, specialized to the
obstacle-free case of Section 10. -/
theorem exists_empty_harmonic_comparison (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Vec d) {s κ : ℝ}, 0 < s → 0 ≤ κ →
      ∀ (b : CoeffField d),
      (∀ i j, AEMeasurable (fun x => b x i j) (volumeOn (cube w (16 * s)))) →
      (∀ᵐ x ∂volumeOn (cube w (16 * s)), IsMatrixPerturbationLE κ (b x) 1) →
      ∀ (v : H1Function (cube w (16 * s))),
      (∀ ψ : H10Function (cube w (16 * s)),
        ∫ x in cube w (16 * s), vecDot (matVecMul (b x) (v.grad x)) (ψ.grad x) = 0) →
      let N := Real.sqrt (integralAverage (euclideanBall w (4 * s))
        (fun x => vecEuclideanNorm (v.grad x) ^ 2))
      ∃ g : Vec d → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) g (euclideanBall w (1.55 * s)) ∧
        (∀ x ∈ euclideanBall w (1.55 * s), euclideanCoordLaplacian g x = 0) ∧
        (∀ x ∈ euclideanBall w (1.51 * s), vecEuclideanNorm (classicalGradient g x) ≤ C * N) ∧
        (∀ x ∈ euclideanBall w s, ∀ v₀ : Vec d,
          vecEuclideanNorm (fderiv ℝ (classicalGradient g) x v₀) ≤
            C * s⁻¹ * N * vecEuclideanNorm v₀) ∧
        Real.sqrt (integralAverage (euclideanBall w (1.45 * s)) (fun x =>
          vecEuclideanNorm (v.grad x - classicalGradient g x) ^ 2)) ≤ C * κ * N := by
  obtain ⟨C, hC, hbound⟩ := exists_harmonic_interior_bounds hd
  let B := Real.sqrt ((4 / 1.45 : ℝ) ^ d)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨max C B, le_max_of_le_left hC, ?_⟩
  intro w s κ hs hκ b hb hclose v hsol N
  let W := cube w (16 * s)
  let V := euclideanBall w (4 * s)
  have hW : IsOpen W := Foundations.PoincareForms.isOpen_cube _ _
  have hV : IsOpen V := isOpen_euclideanBall _ _
  have hR : 0 < 4 * s := by positivity
  have hVU : V ⊆ W := by
    change V ⊆ cube w (16 * s)
    rw [Foundations.PoincareForms.cube_eq_metric_ball w (by positivity)]
    exact (euclideanBall_subset_supBall hR).trans (Metric.ball_subset_ball (by linarith only [hs]))
  have hμ := Measure.restrict_mono hVU
    (le_refl (volume : Measure (Vec d)))
  let vV := v.restrict hV hVU
  have hvV : IsWeakDivergenceFormSolutionOn b V vV 0 0 :=
    weakSolution_of_h10_flux hV (fun i j => (hb i j).mono_measure hμ)
      (hclose.filter_mono (ae_mono hμ)) vV
      (restrict_h10_flux hW hV hVU _ hsol)
  obtain ⟨g, hg, hharm, hgmem, henergy, herror⟩ :=
    exists_smooth_harmonic_replacement hd hR hκ vV
      (fun i j => (hb i j).mono_measure hμ) (hclose.filter_mono (ae_mono hμ)) hvV
  have hC' := le_max_left C B
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hvgrad (x : Vec d) : vV.grad x = v.grad x := rfl
  have hnorm : Real.sqrt (integralAverage V (fun x => vecNormSq (classicalGradient g x))) ≤ N :=
    Real.sqrt_le_sqrt (by simpa only [vecEuclideanNorm_sq, N, hvgrad, V] using henergy)
  obtain ⟨hgrad, hess⟩ := hbound w hs g hg hharm hgmem
  have hsub : euclideanBall w (1.55 * s) ⊆ V :=
    euclideanBall_mono (by positivity) (by linarith only [hs])
  refine ⟨g, hg.mono hsub, fun x hx => hharm x (hsub hx), ?_, ?_, ?_⟩
  · exact fun x hx => (hgrad x hx).trans (mul_le_mul hC' hnorm (Real.sqrt_nonneg _)
      (hC.trans hC'))
  · intro x hx v₀
    exact (hess x hx v₀).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hC' (inv_nonneg.mpr hs.le)) hnorm
        (Real.sqrt_nonneg _) (mul_nonneg (hC.trans hC') (inv_nonneg.mpr hs.le)))
      (vecEuclideanNorm_nonneg _))
  · have hsmall : euclideanBall w (1.45 * s) ⊆ V :=
      euclideanBall_mono (by positivity) (by linarith only [hs])
    have herrmem : MemVectorL2On V (fun x => v.grad x - classicalGradient g x) :=
      fun i => MemLp.sub (vV.gradMemL2 i) (hgmem i)
    have hrestrict := sqrt_integralAverage_vecNormSq_mono_set hsmall
      (volume_euclideanBall_toReal_pos w hR) herrmem
    have hratio : Real.sqrt (volume V).toReal /
        Real.sqrt (volume (euclideanBall w (1.45 * s))).toReal = B := by
      rw [← Real.sqrt_div ENNReal.toReal_nonneg,
        volume_euclideanBall_toReal_div_eq_div_pow w w (by positivity) hR]
      have heq : 4 * s / (1.45 * s) = (4 / 1.45 : ℝ) := by field_simp
      rw [heq]
    rw [hratio] at hrestrict
    simp only [vecEuclideanNorm_sq]
    have he : Real.sqrt (integralAverage V (fun x =>
        vecNormSq (v.grad x - classicalGradient g x))) ≤ κ * N := by
      simpa only [hvgrad, V, N, vecEuclideanNorm_sq] using herror
    calc
      _ ≤ B * Real.sqrt (integralAverage V (fun x =>
          vecNormSq (v.grad x - classicalGradient g x))) := hrestrict
      _ ≤ B * (κ * N) := mul_le_mul_of_nonneg_left he hB
      _ = B * κ * N := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C B) hκ) hN

end IsotropicDrift.Proofs.Contraction

end
