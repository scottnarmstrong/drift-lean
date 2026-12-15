/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Hessian and the Laplacian have the same `L²` norm on `C_c^∞`

Section 8 (`p.harmonic`, the projection-error step): `‖D²φ‖₂ = ‖Δφ‖₂` for
`φ ∈ C_c^∞(ℝ^d)`. The proof is two integrations by parts.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace IsotropicDrift.Foundations.NeumannForms

open PDE

variable {d : ℕ}

/-- The `i`-th classical partial derivative. -/
noncomputable def pd (i : Fin d) (f : Vec d → ℝ) : Vec d → ℝ :=
  fun x => fderiv ℝ f x (Pi.single i 1)

/-- The classical Laplacian `∑ᵢ ∂ᵢ∂ᵢ f`. -/
noncomputable def lap (f : Vec d → ℝ) : Vec d → ℝ :=
  fun x => ∑ i, pd i (pd i f) x

/-- A smooth compactly supported test function on `ℝ^d`. -/
structure IsTest (f : Vec d → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) f
  compact : HasCompactSupport f

namespace IsTest

variable {f g : Vec d → ℝ}

theorem pd (hf : IsTest f) (i : Fin d) : IsTest (NeumannForms.pd i f) :=
  ⟨(hf.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const,
    hf.compact.fderiv_apply ℝ _⟩

theorem mul (hf : IsTest f) (hg : IsTest g) : IsTest (fun x => f x * g x) :=
  ⟨hf.smooth.mul hg.smooth, hg.compact.mul_left⟩

theorem integrable (hf : IsTest f) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact

end IsTest

theorem integral_mul_pd (i : Fin d) {f g : Vec d → ℝ} (hf : IsTest f) (hg : IsTest g) :
    ∫ x, f x * pd i g x = -∫ x, pd i f x * g x := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hf.pd i |>.mul hg |>.integrable) (hf.mul (hg.pd i) |>.integrable) (hf.mul hg).integrable
    (fun x _ => ?_) (fun x _ => ?_)
  · exact (hf.smooth.differentiable (by simp)) x
  · exact (hg.smooth.differentiable (by simp)) x

theorem pd_comm (i j : Fin d) {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Vec d) :
    pd i (pd j φ) x = pd j (pd i φ) x := by
  have hs := ContDiffAt.isSymmSndFDerivAt (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (hφ.contDiffAt (x := x))
    (by simp)
  have h1 (i k : Fin d) : pd i (pd k φ) x = fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single k 1) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) x
    show fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single k 1)) x (Pi.single i 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, h1]
  exact hs _ _

theorem integral_pd_mul_pd (i : Fin d) {f g : Vec d → ℝ} (hf : IsTest f) (hg : IsTest g) :
    ∫ x, pd i f x * pd i g x = -∫ x, f x * pd i (pd i g) x := by
  rw [integral_mul_pd i hf (hg.pd i), neg_neg]

theorem integral_sq_pd_pd (i j : Fin d) {φ : Vec d → ℝ} (hφ : IsTest φ) :
    ∫ x, (pd i (pd j φ) x) ^ 2 = ∫ x, pd j (pd j φ) x * pd i (pd i φ) x := by
  have h1 : ∫ x, (pd i (pd j φ) x) ^ 2 = -∫ x, pd j φ x * pd i (pd i (pd j φ)) x := by
    rw [← integral_pd_mul_pd i (hφ.pd j) (hφ.pd j)]
    simp only [sq]
  have h2 : ∀ x, pd i (pd i (pd j φ)) x = pd j (pd i (pd i φ)) x := fun x => by
    have e : pd i (pd i (pd j φ)) = pd i (pd j (pd i φ)) :=
      funext fun y => congrArg (fun f => pd i f y) (funext fun z => pd_comm i j hφ.smooth z)
    rw [e]; exact pd_comm i j (hφ.pd i).smooth x
  rw [h1]
  simp_rw [h2]
  rw [integral_mul_pd j (hφ.pd j) ((hφ.pd i).pd i), neg_neg]

/-- `∑ᵢⱼ ∫ (∂ᵢ∂ⱼ φ)² = ∫ (Δφ)²` for `φ ∈ C_c^∞(ℝ^d)`. -/
theorem sum_integral_sq_hessian {φ : Vec d → ℝ} (hφ : IsTest φ) :
    ∑ i, ∑ j, ∫ x, (pd i (pd j φ) x) ^ 2 = ∫ x, (lap φ x) ^ 2 := by
  have hint (i j : Fin d) : Integrable (fun x => pd j (pd j φ) x * pd i (pd i φ) x) :=
    (((hφ.pd j).pd j).mul ((hφ.pd i).pd i)).integrable
  simp_rw [integral_sq_pd_pd _ _ hφ]
  have : ∀ x, (lap φ x) ^ 2 = ∑ i, ∑ j, pd j (pd j φ) x * pd i (pd i φ) x := fun x => by
    simp only [lap, sq, Finset.sum_mul_sum, mul_comm]
  simp_rw [this]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]

/-- `‖D²φ‖₂ = ‖Δφ‖₂` for `φ ∈ C_c^∞(ℝ^d)`. -/
theorem sqrt_sum_integral_sq_hessian {φ : Vec d → ℝ} (hφ : IsTest φ) :
    Real.sqrt (∑ i, ∑ j, ∫ x, (pd i (pd j φ) x) ^ 2) = Real.sqrt (∫ x, (lap φ x) ^ 2) := by
  rw [sum_integral_sq_hessian hφ]

end IsotropicDrift.Foundations.NeumannForms
