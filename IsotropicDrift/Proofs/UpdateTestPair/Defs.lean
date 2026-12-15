/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdateRel

/-!
# Test pairs of `p.update`, Step 5 (Section 11)

The objects of the deterministic comparison, for the ball `U = B_{6S}(z₀)`, `S = s_{ν+1}`:

* `TestPair`: a test pair `(a, 𝐕)` with the field `F = 𝐕 + ∇Ψ̄` and the printed bound
  `|F| + S^{1/2}[F]_{C^{0,1/2}(U)} + S|∇𝐕| ≤ C S^{1-d}` (Section 11), the constant `C` being a
  parameter. The sup of the three terms is expressed by three nonnegative constants `K₁, K₂, K₃`
  (bounds for `|F|`, `[F]`, `|∇𝐕|`) whose weighted sum is at most `C S^{1-d}`.
* `testHoleSet`: `⋃ D_i`, the union of the intersections with `U` of the components of `H(3.6)`
  meeting `U` (Section 11).
* `testPW`: `p_W = ⨍_{3W/2} F` (Section 11).
* `testVtilde`: `Ṽ = Π𝐕 - Σ_{i∈I_{z₀}} [𝐕(p_i)·(y - x̄_i)] ∇λ_i` with `x̄_i` the mean of `y` on
  `A_i ∩ V_ext` (Section 11).
* `testQstar`, `testWstar`, `testJq`: `𝐪* = f_ν + a_n^{Z,t}∇φ*`, `𝐰*_i = L_{A_i}(∇λ_i·𝐪*)`
  and `𝒥𝐪* = Π𝐪* - Σ_{i ∈ I_{z₀}} 𝐰*_i` of the uncapped trial (Section 11).
-/

@[expose] public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- The Jacobian matrix `(∇𝐕)_{ij} = ∂_j 𝐕_i`. -/
noncomputable def jacobianMat (V : Vec d → Vec d) (x : Vec d) : Mat d :=
  Matrix.of fun i j => fderiv ℝ (fun y => V y i) x (basisVec j)

/-- `⋃ D_i`: the union over the components `D̂` of `H(3.6)` meeting `U` of `D̂ ∩ U`
(Section 11); `H(3.6) = fillBalls st.labels 3.6`. -/
def testHoleSet (st : State d) (U : Set (Vec d)) : Set (Vec d) :=
  ⋃ x ∈ fillBalls st.labels 3.6 ∩ U, connectedComponentIn (fillBalls st.labels 3.6) x ∩ U

/-- `p_W = ⨍_{3W/2} F` for the cell `W = x_W + H □₀`, `H = r_{n-1}` (Section 11). -/
noncomputable def testPW (p : ConstructionParams d) (n : ℕ) (xW : Vec d) (F : Vec d → Vec d) :
    Vec d :=
  ⨍ y in cube xW (1.5 * p.rShifted (n + 1)), F y

/-- The mean `x̄_i` of `y` on `A_i ∩ V_ext` (Section 11). -/
noncomputable def annMean (p : ConstructionParams d) (st : State d) (i : Label d) : Vec d :=
  ⨍ y in clearA i.center i.radius ∩ Vext p st.labels, y

/-- `Ṽ = Π𝐕 - Σ_{i∈I_{z₀}} [𝐕(p_i)·(y - x̄_i)] ∇λ_i` (Section 11); `S = s_{ν+1}`, `dlam i` the weak
gradient of `λ_i`. -/
noncomputable def testVtilde (p : ConstructionParams d) (st : State d) (S : ℝ) (z₀ : Fin d → ℤ)
    (dlam : Label d → Vec d → Vec d) (V : Vec d → Vec d) (y : Vec d) : Vec d :=
  piAnn p st y • V y - ∑ᶠ i ∈ annIndex p st S z₀,
    vecDot (V i.center) (y - annMean p st i) • dlam i y

/-- `𝐪* = f_ν + a_n^{Z,t}∇φ*` for the uncapped trial `(φ*, ∇φ*)` (Section 11). -/
noncomputable def testQstar (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d)
    (f dphi : Vec d → Vec d) (x : Vec d) : Vec d :=
  f x + matTVec (trialCoeff σ Pm st ω x) (dphi x)

/-- `𝐰*_i = L_{A_i}(∇λ_i·𝐪*)` (Section 11). -/
noncomputable def testWstar (p : ConstructionParams d) (kit : Kit d) (σ : ℝ) (Pm : Set (Vec d))
    (st : State d) (ω : Realization d) (f dphi : Vec d → Vec d)
    (dlam : Label d → Vec d → Vec d) (i : Label d) : Vec d → Vec d :=
  kit.lift (oldBalls p st.labels) i.center i.radius i.generation
    (fun y => vecDot (dlam i y) (testQstar σ Pm st ω f dphi y))

/-- `𝒥𝐪* = Π𝐪* - Σ_{i∈I_{z₀}} 𝐰*_i` (Section 11). -/
noncomputable def testJq (p : ConstructionParams d) (kit : Kit d) (S : ℝ) (z₀ : Fin d → ℤ)
    (σ : ℝ) (Pm : Set (Vec d)) (st : State d) (ω : Realization d) (f dphi : Vec d → Vec d)
    (dlam : Label d → Vec d → Vec d) (x : Vec d) : Vec d :=
  piAnn p st x • testQstar σ Pm st ω f dphi x -
    ∑ᶠ i ∈ annIndex p st S z₀, testWstar p kit σ Pm st ω f dphi dlam i x

/-- **A test pair** `(a, 𝐕)` of Step 5 (Section 11) on `U = B_{6S}(z₀)` for the reference scalar
`σ = σ_n` and the constant `C`: `a ∈ L^{2d}(U)` vanishing on `⋃ D_i`; `𝐕 ∈ C¹_c(B_{2S}(z₀); ℝ^d)`;
`Ψ̄ ∈ H¹₀(U)` with `-σ_nΔΨ̄ = a + σ_n∇·𝐕` (the weak form `-∇·σ_n(𝐕 + ∇Ψ̄) = a`); `F = 𝐕 + ∇Ψ̄`
(a representative); and `|F| + S^{1/2}[F]_{C^{0,1/2}(U)} + S|∇𝐕| ≤ C S^{1-d}`. -/
structure TestPair (p : ConstructionParams d) (st : State d) (σ S C : ℝ) (z₀ : Fin d → ℤ) where
  /-- the source `a` -/
  a : Vec d → ℝ
  /-- the vector field `𝐕` -/
  V : Vec d → Vec d
  /-- `Ψ̄` -/
  psiBar : Vec d → ℝ
  /-- `∇Ψ̄` -/
  dpsiBar : Vec d → Vec d
  /-- `F = 𝐕 + ∇Ψ̄` -/
  F : Vec d → Vec d
  a_memLp : MemLp a (2 * d : ℕ) (volume.restrict (eBall (latticePoint z₀) (6 * S)))
  a_zero : ∀ᵐ x ∂volume, x ∈ testHoleSet st (eBall (latticePoint z₀) (6 * S)) → a x = 0
  V_contDiff : ContDiff ℝ 1 V
  V_compact : HasCompactSupport V
  V_support : tsupport V ⊆ eBall (latticePoint z₀) (2 * S)
  psiBar_solves : IsDirichletSolution (eBall (latticePoint z₀) (6 * S))
    (fun _ => σ • (1 : Mat d)) (fun x => σ • V x) a (fun _ => 0) (fun _ => 0) psiBar dpsiBar
  F_eq : ∀ᵐ x ∂volume.restrict (eBall (latticePoint z₀) (6 * S)), F x = V x + dpsiBar x
  bound : ∃ K₁ K₂ K₃ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧
    (∀ x ∈ eBall (latticePoint z₀) (6 * S), vecEuclideanNorm (F x) ≤ K₁) ∧
    (∀ x ∈ eBall (latticePoint z₀) (6 * S), ∀ y ∈ eBall (latticePoint z₀) (6 * S),
      vecEuclideanNorm (F y - F x) ≤ K₂ * vecEuclideanNorm (y - x) ^ (1 / 2 : ℝ)) ∧
    (∀ x, OpNormLe (jacobianMat V x) K₃) ∧
    K₁ + S ^ (1 / 2 : ℝ) * K₂ + S * K₃ ≤ C * S ^ (1 - (d : ℝ))

end IsotropicDrift.Construction

end
