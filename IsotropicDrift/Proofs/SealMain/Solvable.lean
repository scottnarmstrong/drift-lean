/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
import IsotropicDrift.Foundations.MainDeduction.Data
import IsotropicDrift.Foundations.MainDeduction.Restoration
import IsotropicDrift.Foundations.MainDeduction.Solvability
import IsotropicDrift.Foundations.RoughDrift.WellPosed

/-!
# Unique solvability of the two Dirichlet problems for an `H¹` source

For an environment whose realization lies in the realization space (an almost sure property under
(A2)-(A3)), both the physical problem and the homogenized problem have a unique solution for every
source `f ∈ H¹(□_m)`, without any restriction on the scale (Section 6, Lemma `l.rough`(i)),
here for the environment divided by `λ` (Section 5).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace IsotropicDrift.SealMain

open IsotropicDrift.Construction IsotropicDrift.MainDeduction

variable {d : ℕ}

private theorem sealMain_physical_unique (hd : 3 ≤ d) (m : ℕ) {Lam : ℝ} (hLam : 1 ≤ Lam)
    {a : PDE.Vec d → PDE.Mat d} {b : PDE.Vec d → PDE.Vec d}
    (hReal : InRealizationSpace Lam ⟨a, fun _ => b⟩)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (g : PDE.W1pFunction (triadicCube d m) p) {f : PDE.Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (triadicCube d m))) :
    UniquelySolvable (fun u => HasBoundaryValues u g ∧
      IsWeakSolution (triadicCube d m) a b f u) := by
  refine rough_dirichlet_uniquelySolvable m hLam hReal hp g hf ?_
  intro U ha hM hell hb f' hf' g'
  have hell' : ∀ᵐ x ∂volume.restrict U, ∀ ξ : PDE.Vec d,
      1 * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul (a x) ξ) :=
    hell.mono fun x hx ξ => by simpa only [one_mul] using hx ξ
  have h := Foundations.existsUnique_weakSol (U := U) (c := a) (e := b) (M := Lam) (κ := 1) hd
    (triadicCube_isOpen m) (triadicCube_isBounded m) ha one_pos hM hell' hb hf'
    (F := 0) (fun _ => MemLp.zero) g'
  exact ⟨h.1, fun u v hu hu' hv hv' => (h.2 u v hu hu' hv hv').1⟩

/-- Both problems of the explicit Theorem A are uniquely solvable for an `H¹` source, when the
environment divided by `λ` is in the realization space. -/
theorem sealMain_h1_solvable (hd : 3 ≤ d) (m : ℕ) {lam Lam ahom : ℝ} (hlam : 0 < lam)
    (hlamLam : lam ≤ Lam) (hL : 1 ≤ Lam / lam) (ha₁ : 1 / 4 ≤ ahom) (ha₂ : ahom ≤ 4)
    {a : PDE.Vec d → PDE.Mat d} {b : PDE.Vec d → PDE.Vec d}
    (hReal : InRealizationSpace (Lam / lam)
      ⟨fun x => lam⁻¹ • a x, fun _ => lam⁻¹ • b⟩)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (g : PDE.W1pFunction (triadicCube d m) p)
    (f : PDE.H1Function (triadicCube d m)) :
    UniquelySolvable (fun u => HasBoundaryValues u g ∧
      IsWeakSolution (triadicCube d m) a b f.toFun u) ∧
    UniquelySolvable (fun u => HasBoundaryValues u g ∧
      IsWeakSolution (triadicCube d m) (fun _ => (lam * ahom) • (1 : PDE.Mat d)) 0 f.toFun u) := by
  obtain ⟨-, -, -, -, esA, esH⟩ :=
    dirichlet_normalized hlam hlamLam ha₁ ha₂ a b g f.toFun
  have hf : MemLp (fun x => lam⁻¹ * f.toFun x) 2 (volume.restrict (triadicCube d m)) :=
    f.memL2.const_mul lam⁻¹
  refine ⟨esA.mpr (sealMain_physical_unique hd m hL hReal hp g hf), esH.mpr ?_⟩
  exact constant_dirichlet_uniquelySolvable hd (triadicCube_isOpen m) (triadicCube_isBounded m)
    (triadicCube_lt_top m).ne hp g hf (by linarith)

end IsotropicDrift.SealMain

end
