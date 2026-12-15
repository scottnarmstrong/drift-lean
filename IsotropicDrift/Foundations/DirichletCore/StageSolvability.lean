/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
import IsotropicDrift.Foundations.DirichletCore.StageCoefficients
import IsotropicDrift.Foundations.DirichletCore.WellPosed
import IsotropicDrift.Foundations.PoincareForms.Domains
import IsotropicDrift.Foundations.SobolevAdapt.Multiplier

/-!
# Well posedness of both stage Dirichlet problems

The paper, Section 4 and
Section 15.
-/

public section

open MeasureTheory PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.Foundations.DirichletCore

variable {d : ℕ}

/-- The solvability clauses of t.dirichlet for any square-integrable source,
including both source classes in Section 4. -/
theorem stage_dirichlet_uniquelySolvable (hd : 3 ≤ d)
    {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (m : ℕ)
    {Lam : ℝ} (hLam : 1 ≤ Lam) {a h : Vec d → Mat d} {b Dρ : Vec d → Vec d}
    {ρ : Vec d → ℝ} {Dh : Fin d → Fin d → Vec d → Vec d} {H : Set (Label d)}
    {σ ρbar : ℝ}
    (hReal : InRealizationSpace Lam ⟨a, fun _ => b⟩)
    (hStage : IsStageData S (S.stage m) σ ρ Dρ h Dh H)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (g : W1pFunction (triadicCube d m) p)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (triadicCube d m))) :
    let U := triadicCube d m
    let c := gaugedCoeff a ρ h
    let e := gaugedDrift a b ρ Dρ Dh
    UniquelySolvable (fun u => HasBoundaryValues u g ∧
      IsWeakSolution U c e (fun x => ρ x * f x) u) ∧
    UniquelySolvable (fun w => HasBoundaryValues w g ∧
      IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 (fun x => ρbar * f x) w) := by
  intro U c e
  have hR : 0 < (3 : ℝ) ^ m := by positivity
  have hD := PoincareForms.isOpenBoundedConvexDomain_cube (0 : Vec d) ((3 : ℝ) ^ m)
  have hvol := (PoincareForms.volume_cube_lt_top (0 : Vec d) hR).ne
  have hne : U.Nonempty := ⟨0, PoincareForms.center_mem_cube 0 hR⟩
  obtain ⟨hσ, _, hρCont, hρPos, hρ, hsk, hh, _⟩ := hStage
  obtain ⟨hρTop, he, _, hc, k, M, hk, hC⟩ := stage_coefficients_qualitative hd
    hD.isOpen hD.isBoundedDomain.isBounded hne hLam hReal hρPos hρCont hρ hh hsk
  let G := SobolevAdapt.w1pToH1 hvol hp g
  have hF : MemLp (fun x => ρ x * f x) 2 (volume.restrict U) := hρTop.fun_mul hf
  have hFb : MemLp (fun x => ρbar * f x) 2 (volume.restrict U) := hf.const_mul _
  constructor
  · exact uniquelySolvable_weakSolution hd hD.isOpen hD.isBoundedDomain.isBounded hc
      hk hC.bound hC.coercive he hF G
  · exact uniquelySolvable_scalar_weakSolution hd hD.isOpen hD.isBoundedDomain.isBounded
      (lt_of_lt_of_le (by norm_num) hσ) hFb G

end IsotropicDrift.Foundations.DirichletCore
