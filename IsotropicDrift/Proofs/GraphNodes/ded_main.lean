/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.MainDeduction.Main
import IsotropicDrift.Foundations.MainDeduction.Data
import IsotropicDrift.Foundations.RoughDrift.WellPosed

/-!
# Graph node `ded#main`: the rough Dirichlet premise discharged

Section 5.  `MainDeduction.main_deduction` takes the Dirichlet clause of
Section 6 (`l.rough`(i)) as the premise `hRough`.  That clause is the library
`Foundations.existsUnique_weakSol`; `graphNode_ded_main` is the same deduction without it.
The remaining premises are `hDir` (`t.dirichlet`) and `hB` (`t.structure`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace IsotropicDrift.GraphNodes

open PDE Construction Foundations MainDeduction

universe u

/-- The `hRough` premise of `MainDeduction.main_deduction`: unique solvability of the Dirichlet
problem with rough drift on `□_m` (`l.rough`(i), Section 6). -/
theorem graphNode_rough_dirichlet_clause {d : ℕ} (hd : 3 ≤ d) (m : ℕ) {a : Vec d → Mat d}
    {b : Vec d → Vec d} {M : ℝ} :
    let U := triadicCube d m
    AEStronglyMeasurable a (volume.restrict U) →
    (∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d,
      vecEuclideanNorm (matVecMul (a x) ξ) ≤ M * vecEuclideanNorm ξ) →
    (∀ᵐ x ∂volume.restrict U, ∀ ξ : Vec d, vecNormSq ξ ≤ vecDot ξ (matVecMul (a x) ξ)) →
    (∀ i : Fin d, MemLp (fun x => b x i) (2 * d : ℕ) (volume.restrict U)) →
    ∀ (f : Vec d → ℝ), MemLp f 2 (volume.restrict U) → ∀ g : H1Function U,
    (∃ u : H1Function U, SameTrace u g ∧ IsWeakSol U a b f 0 u) ∧
    ∀ u v : H1Function U, SameTrace u g → IsWeakSol U a b f 0 u →
      SameTrace v g → IsWeakSol U a b f 0 v →
      u.toFun =ᵐ[volume.restrict U] v.toFun := by
  intro U ha hM hell hb f hf g
  have h := existsUnique_weakSol hd (triadicCube_isOpen m) (triadicCube_isBounded m) ha
    one_pos hM (hell.mono fun x hx ξ => by simpa only [one_mul] using hx ξ) hb hf (F := 0)
    (fun _ => MemLp.zero) g
  exact ⟨h.1, fun u v h1 h2 h3 h4 => (h.2 u v h1 h2 h3 h4).1⟩

/-- Theorem A from Theorem B and the finite-stage Dirichlet comparison at common parameters
(Section 5): `MainDeduction.main_deduction` with `hRough` discharged.
The input hB is Theorem B's used output (Section 3).
The input hDir is the used conclusion of Section 4. -/
theorem graphNode_ded_main (d : ℕ) (hd : 3 ≤ d) {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (η₀ CB c C₀ RD : ℝ) (hc : 0 < c) (hη₀ : η₀ ≤ K.c0)
    (C : ℝ → ℝ → ℝ)
    (hDir : ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ (Lam : ℝ), 1 ≤ Lam → Lam ≤ 1 + K.c0 →
      ∀ (a : Vec d → Mat d) (b : Vec d → Vec d), InRealizationSpace Lam ⟨a, fun _ => b⟩ →
      ∀ m : ℕ, 1 ≤ m → RD ≤ (3 : ℝ) ^ m →
      ∀ (σ ρbar : ℝ) (ρ : Vec d → ℝ) (Dρ : Vec d → Vec d)
        (h : Vec d → Mat d) (Dh : Fin d → Fin d → Vec d → Vec d) (H : Set (Label d)),
      IsStageData S (S.stage m) σ ρ Dρ h Dh H → 1 / 2 ≤ ρbar → ρbar ≤ 2 →
      StructureBoundsAt S CB a b σ ρ Dρ h Dh H m →
      ∀ g : W1pFunction (triadicCube d m) (ENNReal.ofReal p),
      let U := triadicCube d m
      let lhs := fun u w : H1Function U =>
        ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * avgLpNorm 2 U (fun x => u.toFun x - w.toFun x)
      let dg := avgLpNorm (ENNReal.ofReal p) U (fun x => vecEuclideanNorm (g.grad x))
      let stageSol := fun (f : Vec d → ℝ) (u : H1Function U) =>
        HasBoundaryValues u g ∧ IsWeakSolution U (gaugedCoeff a ρ h) (gaugedDrift a b ρ Dρ Dh)
          (fun x => ρ x * f x) u
      let compSol := fun (f : Vec d → ℝ) (w : H1Function U) =>
        HasBoundaryValues w g ∧
          IsWeakSolution U (fun _ => σ • (1 : Mat d)) 0 (fun x => ρbar * f x) w
      (∀ f : Vec d → ℝ, holderSeminorm (closure U) s f < ⊤ →
        ((∃ x ∈ closure U, f x ≠ 0) → StructureSourceBoundsAt S CB a b σ ρ Dρ h Dh H ρbar m) →
        (∃ w, compSol f w) ∧ ∀ u w : H1Function U, stageSol f u → compSol f w →
          lhs u w ≤ ENNReal.ofReal (C p s * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m))) *
            (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f +
              ENNReal.ofReal ((3 : ℝ) ^ ((1 + s) * m)) * holderSeminorm U s f)) ∧
      ∀ f : H1Function U,
        (¬ f.toFun =ᵐ[volume.restrict U] 0 →
          StructureSourceBoundsAt S CB a b σ ρ Dρ h Dh H ρbar m) →
        (∃ w, compSol f.toFun w) ∧ ∀ u w : H1Function U, stageSol f.toFun u → compSol f.toFun w →
          lhs u w ≤ ENNReal.ofReal (C p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) *
            (dg + ENNReal.ofReal ((3 : ℝ) ^ m) * avgLpNorm 2 U f.toFun +
              ENNReal.ofReal ((3 : ℝ) ^ (2 * (m : ℝ))) *
                avgLpNorm 2 U (fun x => vecEuclideanNorm (f.grad x))))
    (hB : ∀ Lam η : ℝ, 1 ≤ Lam → 0 < η → η ≤ η₀ → Lam ≤ 1 + η →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → Vec d → Mat d) (bs : ℕ → Ω → Vec d → Vec d) (b : Ω → Vec d → Vec d),
        IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P 1 Lam a →
        ScaleDecomposition P 1 η α a bs → SignedPermutationSymmetry P a bs → IsDriftLimit P bs b →
      ∃ ρbar ahom : ℝ, 1 / 2 ≤ ρbar ∧ ρbar ≤ 2 ∧ 1 / 4 ≤ ahom ∧ ahom ≤ 4 ∧
      ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧
        (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
        (∀ R : ℝ, 1 ≤ R →
          P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
          P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∃ (σ : ℕ → ℝ) (ρ : ℕ → Ω → Vec d → ℝ) (Dρ : ℕ → Ω → Vec d → Vec d)
        (h : ℕ → Ω → Vec d → Mat d) (Dh : ℕ → Ω → Fin d → Fin d → Vec d → Vec d)
        (H : ℕ → Ω → Set (Label d)),
        (∀ n ω, IsStageData S n (σ n) (ρ n ω) (Dρ n ω) (h n ω) (Dh n ω) (H n ω)) ∧
        (∀ n, |σ n / (ρbar * ahom) - 1| ≤ S.r n ^ (-(K.tau α / 2))) ∧
        (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → Xbd ω ≤ (3 : ℝ) ^ m →
          let n := S.stage m
          StructureBoundsAt S CB (a ω) (b ω) (σ n) (ρ n ω) (Dρ n ω) (h n ω) (Dh n ω) (H n ω) m) ∧
        (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → X ω ≤ (3 : ℝ) ^ m →
          let n := S.stage m
          StructureSourceBoundsAt S CB (a ω) (b ω) (σ n) (ρ n ω) (Dρ n ω)
            (h n ω) (Dh n ω) (H n ω) ρbar m)) :
    ∃ C₁ : ℝ, ∃ C' : ℝ → ℝ → ℝ,
      ∀ lam Lam η : ℝ, 0 < lam → lam ≤ Lam → 0 < η → η ≤ η₀ → Lam ≤ (1 + η) * lam →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (a : Ω → Vec d → Mat d) (bs : ℕ → Ω → Vec d → Vec d) (b : Ω → Vec d → Vec d),
        IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P lam Lam a →
        ScaleDecomposition P lam η α a bs → SignedPermutationSymmetry P a bs → IsDriftLimit P bs b →
      ∃ ahom : ℝ, lam / 4 ≤ ahom ∧ ahom ≤ 4 * Lam ∧
      ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧
        (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
        (∀ R : ℝ, 1 ≤ R →
          P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₁ * Real.exp (-c * Real.log R ^ 2)) ∧
          P {ω | R < X ω} ≤ ENNReal.ofReal (C₁ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → ∀ g : W1pFunction (triadicCube d m) (ENNReal.ofReal p),
      let U := triadicCube d m
      let lhs := fun u w : H1Function U =>
        ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ * avgLpNorm 2 U (fun x => u.toFun x - w.toFun x)
      let dg := avgLpNorm (ENNReal.ofReal p) U (fun x => vecEuclideanNorm (g.grad x))
      let SolA := fun (f : Vec d → ℝ) (u : H1Function U) =>
        HasBoundaryValues u g ∧ IsWeakSolution U (a ω) (b ω) f u
      let SolH := fun (f : Vec d → ℝ) (w : H1Function U) =>
        HasBoundaryValues w g ∧ IsWeakSolution U (fun _ => ahom • (1 : Mat d)) 0 f w
      (∀ f : Vec d → ℝ, holderSeminorm (closure U) s f < ⊤ →
        UniquelySolvable (SolA f) ∧ UniquelySolvable (SolH f) ∧
        ∀ u uhom : H1Function U, SolA f u → SolH f uhom →
          (Xbd ω ≤ (3 : ℝ) ^ m → (∀ x ∈ closure U, f x = 0) →
            lhs u uhom ≤ ENNReal.ofReal
              (C' p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) * dg) ∧
          (X ω ≤ (3 : ℝ) ^ m →
            lhs u uhom ≤ ENNReal.ofReal (C' p s * (3 : ℝ) ^ (-(mainRate d (K.tau α) p s * m))) *
              (dg + ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 U f +
                ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ ((1 + s) * m)) * holderSeminorm U s f))) ∧
      ∀ f : H1Function U, UniquelySolvable (SolA f.toFun) ∧ UniquelySolvable (SolH f.toFun) ∧
        ∀ u uhom : H1Function U, SolA f.toFun u → SolH f.toFun uhom →
        X ω ≤ (3 : ℝ) ^ m →
          lhs u uhom ≤ ENNReal.ofReal (C' p 1 * (3 : ℝ) ^ (-(mainRate d (K.tau α) p 1 * m))) *
            (dg + ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 U f.toFun +
              ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ (2 * (m : ℝ))) *
                avgLpNorm 2 U (fun x => vecEuclideanNorm (f.grad x))) := by
  exact main_deduction.{u} d hd S η₀ CB c C₀ RD hc hη₀ C hDir hB
    (fun m {_ _ _} => graphNode_rough_dirichlet_clause hd m)

end IsotropicDrift.GraphNodes

end
