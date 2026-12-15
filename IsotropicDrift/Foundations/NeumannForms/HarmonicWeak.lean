/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.NeumannForms.Hessian
public import IsotropicDrift.Foundations.Scaling.DistributionalWeyl
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Classically harmonic functions are distributionally harmonic

Section 8 (`p.harmonic`): the `L²(B)` harmonic functions are exactly the functions orthogonal to
`Δφ`, `φ ∈ C_c^∞(B)`. This file proves the elementary direction: a smooth function on an
open set `U` with vanishing Laplacian pairs to zero with `Δφ` for every test function `φ` supported in
`U`, by two integrations by parts.
-/

@[expose] public section

open MeasureTheory PDE
open scoped ContDiff

namespace IsotropicDrift.Foundations.NeumannForms

variable {d : ℕ}

theorem euclideanCoordLaplacian_eq_lap (f : Vec d → ℝ) : euclideanCoordLaplacian f = lap f := rfl

private theorem integrable_mul_of_tsupport {U : Set (Vec d)} {f h : Vec d → ℝ}
    (hf : ContinuousOn f U) (hh : Continuous h) (hc : HasCompactSupport h)
    (hU : tsupport h ⊆ U) : Integrable (fun x => f x * h x) := by
  have hK : IsCompact (tsupport h) := hc
  have h1 : IntegrableOn (fun x => f x * h x) (tsupport h) :=
    ((hf.mono hU).mul hh.continuousOn).integrableOn_compact hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp h1
  intro x hx
  exact subset_tsupport _ (right_ne_zero_of_mul hx)

private theorem contDiffOn_pd {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (i : Fin d) : ContDiffOn ℝ (⊤ : ℕ∞) (pd i f) U :=
  (hf.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const

theorem integral_mul_pd_of_isOpen {U : Set (Vec d)} (hU : IsOpen U) (i : Fin d)
    {f g : Vec d → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : IsTest g)
    (hgU : tsupport g ⊆ U) :
    ∫ x, f x * pd i g x = -∫ x, pd i f x * g x := by
  have hgi : tsupport (pd i g) ⊆ U := (tsupport_fderiv_apply_subset ℝ _).trans hgU
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_mul_of_tsupport (contDiffOn_pd hU hf i).continuousOn hg.smooth.continuous hg.compact hgU)
    (integrable_mul_of_tsupport hf.continuousOn (hg.pd i).smooth.continuous (hg.pd i).compact hgi)
    (integrable_mul_of_tsupport hf.continuousOn hg.smooth.continuous hg.compact hgU)
    (fun x hx => ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hgU hx))))
    (fun x _ => (hg.smooth.differentiable (by simp)) x)

/-- Green's identity against a test function supported in the open set `U`. -/
theorem integral_mul_lap_of_isOpen {U : Set (Vec d)} (hU : IsOpen U) {v φ : Vec d → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (hφ : IsTest φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, v x * lap φ x = ∫ x, lap v x * φ x := by
  have h1 (i : Fin d) : ∫ x, v x * pd i (pd i φ) x = ∫ x, pd i (pd i v) x * φ x := by
    have hpd : tsupport (pd i φ) ⊆ U := (tsupport_fderiv_apply_subset ℝ _).trans hφU
    rw [integral_mul_pd_of_isOpen hU i hv (hφ.pd i) hpd,
      integral_mul_pd_of_isOpen hU i (contDiffOn_pd hU hv i) hφ hφU, neg_neg]
  have hi1 (i : Fin d) : Integrable (fun x => v x * pd i (pd i φ) x) :=
    integrable_mul_of_tsupport hv.continuousOn ((hφ.pd i).pd i).smooth.continuous
      ((hφ.pd i).pd i).compact
      ((tsupport_fderiv_apply_subset ℝ _).trans ((tsupport_fderiv_apply_subset ℝ _).trans hφU))
  have hi2 (i : Fin d) : Integrable (fun x => pd i (pd i v) x * φ x) :=
    integrable_mul_of_tsupport (contDiffOn_pd hU (contDiffOn_pd hU hv i) i).continuousOn
      hφ.smooth.continuous hφ.compact hφU
  have e1 : (fun x => v x * lap φ x) = fun x => ∑ i, v x * pd i (pd i φ) x := by
    funext x; simp only [lap, Finset.mul_sum]
  have e2 : (fun x => lap v x * φ x) = fun x => ∑ i, pd i (pd i v) x * φ x := by
    funext x; simp only [lap, Finset.sum_mul]
  rw [e1, e2, integral_finsetSum _ fun i _ => hi1 i, integral_finsetSum _ fun i _ => hi2 i]
  exact Finset.sum_congr rfl fun i _ => h1 i

/-- A smooth function with vanishing Laplacian on an open `U` pairs to zero with `Δφ`, `φ ∈ C_c^∞(U)`. -/
theorem integral_harmonic_mul_lap {U : Set (Vec d)} (hU : IsOpen U) {v φ : Vec d → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (hharm : ∀ z ∈ U, lap v z = 0) (hφ : IsTest φ)
    (hφU : tsupport φ ⊆ U) : ∫ x, v x * lap φ x = 0 := by
  rw [integral_mul_lap_of_isOpen hU hv hφ hφU]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · simp [hharm x (hφU hx)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

end IsotropicDrift.Foundations.NeumannForms
