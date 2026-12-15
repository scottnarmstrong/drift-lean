/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.HolderSeminorm
public import IsotropicDrift.Frozen.Defs.UniquelySolvable
public import IsotropicDrift.Frozen.Defs.HasBoundaryValues
public import IsotropicDrift.Frozen.Defs.IsWeakSolution
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.GaugedDrift

/-!
# The two conclusions of `t.dirichlet`

The paper, Section 4. The conclusion for a Hölder
source and the conclusion for an `H¹` source, for a given multiplier `Cp`, as in the
statement of `dirichlet_comparison`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The conclusion of `t.dirichlet` for a Hölder source (multiplier `Cp`, exponents `p`, `s`). -/
def HolderClaim {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (CB : ℝ)
    (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d) (σ ρbar : ℝ)
    (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d) (h : PDE.Vec d → PDE.Mat d)
    (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d) (H : Set (Label d)) (m : ℕ)
    (p s Cp : ℝ) (g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p)) : Prop :=
  let U := triadicCube d m
  let c := gaugedCoeff a ρ h
  let e := gaugedDrift a b ρ Dρ Dh
  let lhs := fun u w : PDE.H1Function U =>
    ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * avgLpNorm 2 U (fun x => u.toFun x - w.toFun x)
  let dg := avgLpNorm (ENNReal.ofReal p) U (fun x => PDE.vecEuclideanNorm (g.grad x))
  let Solves := fun (f : PDE.Vec d → ℝ) =>
    UniquelySolvable (fun u => HasBoundaryValues u g ∧
      IsWeakSolution U c e (fun x => ρ x * f x) u) ∧
    UniquelySolvable (fun w => HasBoundaryValues w g ∧
      IsWeakSolution U (fun _ => σ • (1 : PDE.Mat d)) 0 (fun x => ρbar * f x) w)
  ∀ f : PDE.Vec d → ℝ, holderSeminorm (closure U) s f < ⊤ →
    ((∃ x ∈ closure U, f x ≠ 0) →
      StructureSourceBoundsAt S CB a b σ ρ Dρ h Dh H ρbar m) →
    Solves f ∧ ∀ u w : PDE.H1Function U,
      HasBoundaryValues u g → IsWeakSolution U c e (fun x => ρ x * f x) u →
      HasBoundaryValues w g →
      IsWeakSolution U (fun _ => σ • (1 : PDE.Mat d)) 0 (fun x => ρbar * f x) w →
      lhs u w ≤
        ENNReal.ofReal (Cp * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m))) *
          (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f +
            ENNReal.ofReal ((3 : ℝ) ^ ((1 + s) * m)) * holderSeminorm U s f)

/-- The conclusion of `t.dirichlet` for an `H¹` source (`s = 1`, multiplier `Cp`). -/
def H1Claim {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) (CB : ℝ)
    (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d) (σ ρbar : ℝ)
    (ρ : PDE.Vec d → ℝ) (Dρ : PDE.Vec d → PDE.Vec d) (h : PDE.Vec d → PDE.Mat d)
    (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d) (H : Set (Label d)) (m : ℕ)
    (p Cp : ℝ) (g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p)) : Prop :=
  let U := triadicCube d m
  let c := gaugedCoeff a ρ h
  let e := gaugedDrift a b ρ Dρ Dh
  let lhs := fun u w : PDE.H1Function U =>
    ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * avgLpNorm 2 U (fun x => u.toFun x - w.toFun x)
  let dg := avgLpNorm (ENNReal.ofReal p) U (fun x => PDE.vecEuclideanNorm (g.grad x))
  let Solves := fun (f : PDE.Vec d → ℝ) =>
    UniquelySolvable (fun u => HasBoundaryValues u g ∧
      IsWeakSolution U c e (fun x => ρ x * f x) u) ∧
    UniquelySolvable (fun w => HasBoundaryValues w g ∧
      IsWeakSolution U (fun _ => σ • (1 : PDE.Mat d)) 0 (fun x => ρbar * f x) w)
  ∀ f : PDE.H1Function U,
    (¬ f.toFun =ᵐ[volume.restrict U] 0 →
      StructureSourceBoundsAt S CB a b σ ρ Dρ h Dh H ρbar m) →
    Solves f.toFun ∧ ∀ u w : PDE.H1Function U,
      HasBoundaryValues u g → IsWeakSolution U c e (fun x => ρ x * f.toFun x) u →
      HasBoundaryValues w g →
      IsWeakSolution U (fun _ => σ • (1 : PDE.Mat d)) 0 (fun x => ρbar * f.toFun x) w →
      lhs u w ≤
        ENNReal.ofReal (Cp * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) *
          (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f.toFun +
            ENNReal.ofReal ((3 : ℝ) ^ (2 * (m : ℝ))) *
              avgLpNorm 2 U (fun x => PDE.vecEuclideanNorm (f.grad x)))

/-- The Hölder conclusion is monotone in the multiplier. -/
theorem HolderClaim.mono {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {CB : ℝ} {a : PDE.Vec d → PDE.Mat d} {b : PDE.Vec d → PDE.Vec d} {σ ρbar : ℝ}
    {ρ : PDE.Vec d → ℝ} {Dρ : PDE.Vec d → PDE.Vec d} {h : PDE.Vec d → PDE.Mat d}
    {Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d} {H : Set (Label d)} {m : ℕ} {p s Cp Cp' : ℝ}
    {g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p)} (hC : Cp ≤ Cp')
    (hcl : HolderClaim S CB a b σ ρbar ρ Dρ h Dh H m p s Cp g) :
    HolderClaim S CB a b σ ρbar ρ Dρ h Dh H m p s Cp' g := by
  unfold HolderClaim at hcl ⊢
  intro U c e lhs dg Solves f hf hsrc
  obtain ⟨hsol, hb⟩ := hcl f hf hsrc
  refine ⟨hsol, fun u w hu hue hw hwe => (hb u w hu hue hw hwe).trans ?_⟩
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by norm_num) _)

/-- The `H¹` conclusion is monotone in the multiplier. -/
theorem H1Claim.mono {K : DimensionalConstants d} {α : ℝ} {S : ScaleParameters K α}
    {CB : ℝ} {a : PDE.Vec d → PDE.Mat d} {b : PDE.Vec d → PDE.Vec d} {σ ρbar : ℝ}
    {ρ : PDE.Vec d → ℝ} {Dρ : PDE.Vec d → PDE.Vec d} {h : PDE.Vec d → PDE.Mat d}
    {Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d} {H : Set (Label d)} {m : ℕ} {p Cp Cp' : ℝ}
    {g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p)} (hC : Cp ≤ Cp')
    (hcl : H1Claim S CB a b σ ρbar ρ Dρ h Dh H m p Cp g) :
    H1Claim S CB a b σ ρbar ρ Dρ h Dh H m p Cp' g := by
  unfold H1Claim at hcl ⊢
  intro U c e lhs dg Solves f hsrc
  obtain ⟨hsol, hb⟩ := hcl f hsrc
  refine ⟨hsol, fun u w hu hue hw hwe => (hb u w hu hue hw hwe).trans ?_⟩
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by norm_num) _)

end IsotropicDrift.Construction
