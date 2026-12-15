/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import Comparator.AEXP.SolutionBasic
public import IsotropicDrift.Frozen.TheoremAExplicit

/-!
# Comparator solution: `quantitative_dirichlet_homogenization_explicit`

The vocabulary of `Comparator/AEXP/SolutionBasic.lean` is the Challenge's, under the namespace
`DriftChallenge`.  This file proves the Challenge theorem from the theorem
`IsotropicDrift.quantitative_dirichlet_homogenization_explicit`: structure-valued data are transported along the evident
field-by-field maps (`Bridge`), and every definition of the vocabulary unfolds to the same term as
the project's.
-/

@[expose] public section

namespace DriftChallenge

section
open scoped ENNReal

namespace Bridge

variable {d : ℕ} {U : Set (PDE.Vec d)}

/-- The project's `H¹` function with the same data. -/
def toH1 (u : PDE.H1Function U) : _root_.PDE.H1Function U :=
  ⟨u.toFun, u.grad, u.memL2, u.gradMemL2, u.hasWeakGradient⟩

/-- The vocabulary's `H¹` function with the same data. -/
def ofH1 (u : _root_.PDE.H1Function U) : PDE.H1Function U :=
  ⟨u.toFun, u.grad, u.memL2, u.gradMemL2, u.hasWeakGradient⟩

/-- The project's `W^{1,p}` function with the same data. -/
def toW {p : ℝ≥0∞} (g : PDE.W1pFunction U p) : _root_.PDE.W1pFunction U p :=
  ⟨g.toFun, g.grad, g.memLp, g.gradMemLp, g.hasWeakGradient⟩

/-- The project's `H¹₀` function with the same data. -/
def toH10 (v : PDE.H10Function U) : _root_.PDE.H10Function U :=
  { toH1 v.toH1Function with
    approx := v.approx
    approx_smooth := v.approx_smooth
    approx_hasCompactSupport := v.approx_hasCompactSupport
    approx_support_subset := v.approx_support_subset
    tendsto_approx := v.tendsto_approx
    tendsto_approx_grad := v.tendsto_approx_grad }

/-- The vocabulary's `H¹₀` function with the same data. -/
def ofH10 (v : _root_.PDE.H10Function U) : PDE.H10Function U :=
  { ofH1 v.toH1Function with
    approx := v.approx
    approx_smooth := v.approx_smooth
    approx_hasCompactSupport := v.approx_hasCompactSupport
    approx_support_subset := v.approx_support_subset
    tendsto_approx := v.tendsto_approx
    tendsto_approx_grad := v.tendsto_approx_grad }

/-- The vocabulary's `W^{1,p}` function with the same data. -/
def ofW {p : ℝ≥0∞} (g : _root_.PDE.W1pFunction U p) : PDE.W1pFunction U p :=
  ⟨g.toFun, g.grad, g.memLp, g.gradMemLp, g.hasWeakGradient⟩

end Bridge
end

section
open scoped ENNReal

namespace Bridge

variable {d : ℕ} {U : Set (PDE.Vec d)}

theorem hasBoundaryValues_iff {p : ℝ≥0∞} (u : PDE.H1Function U) (g : PDE.W1pFunction U p) :
    IsotropicDrift.HasBoundaryValues u g ↔
      _root_.IsotropicDrift.HasBoundaryValues (toH1 u) (toW g) := by
  constructor
  · rintro ⟨v, h1, h2⟩
    exact ⟨toH10 v, h1, h2⟩
  · rintro ⟨v, h1, h2⟩
    exact ⟨ofH10 v, h1, h2⟩

theorem isWeakSolution_iff (a : PDE.Vec d → PDE.Mat d) (b : PDE.Vec d → PDE.Vec d)
    (f : PDE.Vec d → ℝ) (u : PDE.H1Function U) :
    IsotropicDrift.IsWeakSolution U a b f u ↔
      _root_.IsotropicDrift.IsWeakSolution U a b f (toH1 u) := by
  constructor
  · intro h φ
    exact h (ofH10 φ)
  · intro h φ
    exact h (toH10 φ)

theorem uniquelySolvable_iff (Sol : PDE.H1Function U → Prop)
    (Sol' : _root_.PDE.H1Function U → Prop) (h : ∀ u, Sol u ↔ Sol' (toH1 u)) :
    IsotropicDrift.UniquelySolvable Sol ↔ _root_.IsotropicDrift.UniquelySolvable Sol' := by
  constructor
  · rintro ⟨⟨u, hu⟩, huniq⟩
    refine ⟨⟨toH1 u, (h u).mp hu⟩, fun v w hv hw => ?_⟩
    exact huniq (ofH1 v) (ofH1 w) ((h _).mpr hv) ((h _).mpr hw)
  · rintro ⟨⟨u, hu⟩, huniq⟩
    refine ⟨⟨ofH1 u, (h _).mpr hu⟩, fun v w hv hw => ?_⟩
    exact huniq (toH1 v) (toH1 w) ((h v).mp hv) ((h w).mp hw)

end Bridge
end

namespace Bridge

/-- The vocabulary's dimensional constants with the same data. -/
def ofDC {d : ℕ} (K : _root_.IsotropicDrift.DimensionalConstants d) : IsotropicDrift.DimensionalConstants d :=
  ⟨K.gammaA, K.gammaA_pos, K.gammaA_le, K.cEff, K.cEff_pos, K.cEff_le, K.rSep, K.rSep_ge, K.cShell,
    K.two_le_cShell, K.c0, K.c0_pos, K.c0_le, K.c0_le_cEff⟩

end Bridge

section

open MeasureTheory

universe u

namespace IsotropicDrift

/-- **Theorem A, explicit exponent**: Theorem A with the explicit exponent
`γ = min{s τ²/8, τ (1 - d/p) / (128 d)}`, `s = 1` in the first estimate, and the estimate of the second
kind also for forcing `f ∈ H¹`, with `‖∇f‖` in place of the Hölder seminorm. -/
theorem quantitative_dirichlet_homogenization_explicit (d : ℕ) (hd : 3 ≤ d) :
    ∃ K : DimensionalConstants d,
    ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    ∃ η₀ c C₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < c ∧
    ∃ C : ℝ → ℝ → ℝ,
    ∀ lam Lam η : ℝ, 0 < lam → lam ≤ Lam → 0 < η → η ≤ η₀ → Lam ≤ (1 + η) * lam →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (b : Ω → PDE.Vec d → PDE.Vec d),
      IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P lam Lam a →
      ScaleDecomposition P lam η α a bs → SignedPermutationSymmetry P a bs →
      IsDriftLimit P bs b →
    ∃ ahom : ℝ, lam / 4 ≤ ahom ∧ ahom ≤ 4 * Lam ∧
    ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧ (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
      (∀ R : ℝ, 1 ≤ R →
        P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
      ∀ p s : ℝ, (d : ℝ) < p → 0 < s → s ≤ 1 →
      ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
      ∀ g : PDE.W1pFunction (triadicCube d m) (ENNReal.ofReal p),
        (∀ f : PDE.Vec d → ℝ,
          holderSeminorm (closure (triadicCube d m)) s f < ⊤ →
          UniquelySolvable (fun u => HasBoundaryValues u g ∧
            IsWeakSolution (triadicCube d m) (a ω) (b ω) f u) ∧
          UniquelySolvable (fun u => HasBoundaryValues u g ∧
            IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f u) ∧
          ∀ u uhom : PDE.H1Function (triadicCube d m),
            HasBoundaryValues u g → IsWeakSolution (triadicCube d m) (a ω) (b ω) f u →
            HasBoundaryValues uhom g →
            IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f uhom →
            (Xbd ω ≤ 3 ^ m → (∀ x ∈ closure (triadicCube d m), f x = 0) →
              ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                  avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
                ENNReal.ofReal (C p 1 * (3 : ℝ) ^
                    (-(min (K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) * m))) *
                  avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                    (fun x => PDE.vecEuclideanNorm (g.grad x))) ∧
            (X ω ≤ 3 ^ m →
              ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                  avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
                ENNReal.ofReal (C p s * (3 : ℝ) ^
                    (-(min (s * K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) * m))) *
                  (avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                      (fun x => PDE.vecEuclideanNorm (g.grad x)) +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ ((1 + s) * m)) *
                      holderSeminorm (triadicCube d m) s f))) ∧
        ∀ f : PDE.H1Function (triadicCube d m),
          UniquelySolvable (fun u => HasBoundaryValues u g ∧
            IsWeakSolution (triadicCube d m) (a ω) (b ω) f.toFun u) ∧
          UniquelySolvable (fun u => HasBoundaryValues u g ∧
            IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f.toFun u) ∧
          ∀ u uhom : PDE.H1Function (triadicCube d m),
            HasBoundaryValues u g → IsWeakSolution (triadicCube d m) (a ω) (b ω) f.toFun u →
            HasBoundaryValues uhom g →
            IsWeakSolution (triadicCube d m) (fun _ => ahom • (1 : PDE.Mat d)) 0 f.toFun uhom →
            X ω ≤ 3 ^ m →
              ENNReal.ofReal ((3 : ℝ) ^ m)⁻¹ *
                  avgLpNorm 2 (triadicCube d m) (fun x => u.toFun x - uhom.toFun x) ≤
                ENNReal.ofReal (C p 1 * (3 : ℝ) ^
                    (-(min (K.tau α ^ 2 / 8) (K.tau α * (1 - d / p) / (128 * d)) * m))) *
                  (avgLpNorm (ENNReal.ofReal p) (triadicCube d m)
                      (fun x => PDE.vecEuclideanNorm (g.grad x)) +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ m) * avgLpNorm 2 (triadicCube d m) f.toFun +
                    ENNReal.ofReal (lam⁻¹ * (3 : ℝ) ^ (2 * m)) *
                      avgLpNorm 2 (triadicCube d m)
                        (fun x => PDE.vecEuclideanNorm (f.grad x))) := by
  obtain ⟨K, H⟩ := _root_.IsotropicDrift.quantitative_dirichlet_homogenization_explicit d hd
  refine ⟨Bridge.ofDC K, ?_⟩
  intro α hα hαd
  obtain ⟨η₀, c, C₀, h1, h2, h3, C, H⟩ := H α hα hαd
  refine ⟨η₀, c, C₀, h1, h2, h3, C, ?_⟩
  intro lam Lam η hl hlL hη hηη hLη Ω _ P _ a bs b hA hS hE hD hP hDL
  obtain ⟨ahom, ha1, ha2, Xbd, X, hXm, hXm', hX, htail, Hmain⟩ :=
    H lam Lam η hl hlL hη hηη hLη Ω P a bs b hA hS hE hD hP hDL
  refine ⟨ahom, ha1, ha2, Xbd, X, hXm, hXm', hX, htail, ?_⟩
  intro p s hp hs0 hs1
  filter_upwards [Hmain p s hp hs0 hs1] with ω hω
  intro m hm g
  obtain ⟨hf, hH⟩ := hω m hm (Bridge.toW g)
  refine ⟨fun f hfh => ?_, fun f => ?_⟩
  · obtain ⟨hu1, hu2, hu3⟩ := hf f hfh
    refine ⟨?_, ?_, ?_⟩
    · exact (Bridge.uniquelySolvable_iff _ _ fun u =>
        and_congr (Bridge.hasBoundaryValues_iff u g) (Bridge.isWeakSolution_iff _ _ _ u)).mpr hu1
    · exact (Bridge.uniquelySolvable_iff _ _ fun u =>
        and_congr (Bridge.hasBoundaryValues_iff u g) (Bridge.isWeakSolution_iff _ _ _ u)).mpr hu2
    · intro u uhom hbu hwu hbv hwv
      exact hu3 (Bridge.toH1 u) (Bridge.toH1 uhom) ((Bridge.hasBoundaryValues_iff u g).mp hbu)
        ((Bridge.isWeakSolution_iff _ _ _ u).mp hwu) ((Bridge.hasBoundaryValues_iff uhom g).mp hbv)
        ((Bridge.isWeakSolution_iff _ _ _ uhom).mp hwv)
  · obtain ⟨hu1, hu2, hu3⟩ := hH (Bridge.toH1 f)
    refine ⟨?_, ?_, ?_⟩
    · exact (Bridge.uniquelySolvable_iff _ _ fun u =>
        and_congr (Bridge.hasBoundaryValues_iff u g) (Bridge.isWeakSolution_iff _ _ _ u)).mpr hu1
    · exact (Bridge.uniquelySolvable_iff _ _ fun u =>
        and_congr (Bridge.hasBoundaryValues_iff u g) (Bridge.isWeakSolution_iff _ _ _ u)).mpr hu2
    · intro u uhom hbu hwu hbv hwv
      exact hu3 (Bridge.toH1 u) (Bridge.toH1 uhom) ((Bridge.hasBoundaryValues_iff u g).mp hbu)
        ((Bridge.isWeakSolution_iff _ _ _ u).mp hwu) ((Bridge.hasBoundaryValues_iff uhom g).mp hbv)
        ((Bridge.isWeakSolution_iff _ _ _ uhom).mp hwv)

end IsotropicDrift
end

end DriftChallenge

end
