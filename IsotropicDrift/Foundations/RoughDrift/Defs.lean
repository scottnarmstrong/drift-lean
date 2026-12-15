/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import PDEFoundation.Ambient.EuclideanNorm
public import PDEFoundation.Ambient.Matrix
public import PDEFoundation.PDE.WeakDivergenceForm
public import PDEFoundation.Sobolev.H1.ZeroBoundary

/-!
# Weak solutions with a rough drift

The weak formulation of `-∇·c∇u + e·∇u = f - ∇·F` and the Dirichlet condition `u - g ∈ H¹₀(U)`
used in Lemma `l.rough`(i) of the paper (Section 6).
-/

@[expose] public section

open MeasureTheory

namespace IsotropicDrift.Foundations

variable {d : ℕ}

/-- weak solution of `-∇·c∇u + e·∇u = f - ∇·F` tested against `H¹₀(U)` -/
def IsWeakSol (U : Set (PDE.Vec d)) (c : PDE.Vec d → PDE.Mat d) (e : PDE.Vec d → PDE.Vec d)
    (f : PDE.Vec d → ℝ) (F : PDE.Vec d → PDE.Vec d) (u : PDE.H1Function U) : Prop :=
  ∀ φ : PDE.H10Function U,
    IntegrableOn (fun x => PDE.vecDot (PDE.matVecMul (c x) (u.grad x)) (φ.grad x)) U ∧
    IntegrableOn (fun x => PDE.vecDot (e x) (u.grad x) * φ.toFun x) U ∧
    (∫ x in U, PDE.vecDot (PDE.matVecMul (c x) (u.grad x)) (φ.grad x)) +
        (∫ x in U, PDE.vecDot (e x) (u.grad x) * φ.toFun x) =
      (∫ x in U, f x * φ.toFun x) + ∫ x in U, PDE.vecDot (F x) (φ.grad x)

/-- `u - g ∈ H¹₀(U)` -/
def SameTrace {U : Set (PDE.Vec d)} (u g : PDE.H1Function U) : Prop :=
  ∃ v : PDE.H10Function U, (∀ᵐ x ∂volume.restrict U, u.toFun x - g.toFun x = v.toFun x) ∧
    ∀ᵐ x ∂volume.restrict U, u.grad x - g.grad x = v.grad x

end IsotropicDrift.Foundations
