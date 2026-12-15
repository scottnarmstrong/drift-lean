/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.Configurations
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Construction.Reference
public import IsotropicDrift.Frozen.Defs.IsCGData
public import IsotropicDrift.Frozen.Defs.ExcessAtMost
public import IsotropicDrift.Frozen.Defs.MatrixExcess
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParametersM
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Frozen.Defs.ScaleParametersMShifted
public import IsotropicDrift.Frozen.Defs.NSub
public import IsotropicDrift.Frozen.Defs.AvgLpNorm
public import IsotropicDrift.Frozen.Defs.Cube
public import IsotropicDrift.Frozen.Defs.LatticePoint
public import Mathlib.Data.Set.Card

/-!
# The stage-zero event, failure sites, cap, increment event and the contraction test (Section 6, Section 10)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `𝒢_0(z)` (Section 6): every integer-centered cube `Q ⊆ z + 4r_0□₀` of side `r_j`,
`j = -k ∈ {-2,-1,0}`, has `𝓔(Q; a, σ₀) ≤ ε_{0,j}`, and every cube `Q ⊆ z + 4r_0□₀` of side `r_0`
(any center) has `r_0 ‖b_{m_0}‖_{L̲^{2d}(Q)} ≤ 10⁻⁴ ε_0 L_0^{-5/4}`. -/
def stageZeroGood (p : ConstructionParams d) (run : Run d) (z : Fin d → ℤ) (ω : Realization d) :
    Prop :=
  (∀ k : ℕ, k ≤ 2 → ∀ y : Fin d → ℤ,
      cube (latticePoint y) (p.rShifted (2 - k)) ⊆ cube (latticePoint z) (4 * p.S.r 0) →
      ExcessAtMost (cube (latticePoint y) (p.rShifted (2 - k))) ω.a (run.sigma 0)
        (p.epsLadder 0 k)) ∧
  ∀ x : PDE.Vec d, cube x (p.S.r 0) ⊆ cube (latticePoint z) (4 * p.S.r 0) →
    ENNReal.ofReal (p.S.r 0) * avgLpNorm (2 * d : ℕ) (cube x (p.S.r 0))
        (fun y => PDE.vecEuclideanNorm (ω.b (p.S.m 0) y)) ≤
      ENNReal.ofReal (p.S.eps 0 * p.S.bigL 0 ^ (-(5 / 4 : ℝ)) / 10 ^ 4)

/-- The failure event `F_j(w) = 𝒢_j(w)ᶜ ∪ {sup_{w+2r_j□₀} (ρ_j ∨ ρ_j⁻¹) > r_j^{δ₁}}`
(Section 6; Section 3), where `Gj` is the family `𝒢_j`. -/
def failure (p : ConstructionParams d) (run : Run d) (j : ℕ)
    (Gj : (Fin d → ℤ) → Realization d → Prop) (w : Fin d → ℤ) (ω : Realization d) : Prop :=
  ¬ Gj w ω ∨ ∃ x ∈ cube (latticePoint w) (2 * p.S.r j),
    p.S.r j ^ p.K.delta1 p.α <
      max ((run.state j ω).fields.rho x) ((run.state j ω).fields.rho x)⁻¹

/-- The cap `𝒞_n(z)` (Section 6): for each `j` with `max{0,n-9} ≤ j ≤ n-1`, there are no
`N_{j+8}` points of `ℤ^d ∩ (z + 59 r_n □₀)` at mutual `ℓ^∞` distance at least `65 r_j` which all
satisfy `F_j`. The distance `dist` on `Fin d → ℝ` is the sup distance. -/
def capEvent (p : ConstructionParams d) (run : Run d) (n : ℕ)
    (good : ∀ j, j < n → (Fin d → ℤ) → Realization d → Prop) (z : Fin d → ℤ)
    (ω : Realization d) : Prop :=
  ∀ (j : ℕ) (hj : j < n), n ≤ j + 9 →
    ¬ ∃ W : Finset (Fin d → ℤ), W.card = p.S.capN (j + 8) ∧
      (∀ w ∈ W, latticePoint w ∈ cube (latticePoint z) (59 * p.S.r n)) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → 65 * p.S.r j ≤ dist (latticePoint w) (latticePoint w')) ∧
      ∀ w ∈ W, failure p run j (good j hj) w ω

/-- The increment event `ℐ_n(z)` (Section 6):
`‖b_{m_{n+1}} - b_{m_n}‖_{L̲^{2d}(Q)} ≤ C_b η r_n^{-α+2δ₁}` for every cube `Q = y + r_n□₀`,
`y ∈ z + r_nℤ^d`, which meets `z + 59.5 r_{n+1}□₀`. -/
def incrementEvent (p : ConstructionParams d) (n : ℕ) (z : Fin d → ℤ) (ω : Realization d) : Prop :=
  ∀ k : Fin d → ℤ,
    (cube (latticePoint z + p.S.r n • latticePoint k) (p.S.r n) ∩
        cube (latticePoint z) (59.5 * p.S.r (n + 1))).Nonempty →
    avgLpNorm (2 * d : ℕ) (cube (latticePoint z + p.S.r n • latticePoint k) (p.S.r n))
        (fun x => PDE.vecEuclideanNorm (ω.b (p.S.m (n + 1)) x - ω.b (p.S.m n) x)) ≤
      ENNReal.ofReal (p.E.cDrift * p.η * p.S.r n ^ (-p.α + 2 * p.K.delta1 p.α))

/-- The exponent `k` with `H = r_n 3^k`, `k = ⌊3(m_{n+1}-m_n)/4⌋` (Section 10). -/
noncomputable def contrExp (p : ConstructionParams d) (n : ℕ) : ℕ :=
  3 * (p.S.m (n + 1) - p.S.m n) / 4

/-- The tile side `H = r_n 3^{⌊3(m_{n+1}-m_n)/4⌋}` of the contraction test
(Section 10). -/
noncomputable def contrSide (p : ConstructionParams d) (n : ℕ) : ℝ :=
  p.S.r n * 3 ^ contrExp p n

/-- The indices `j` of the tiling of a cube of side `T = r_{n+1}` by the `(T/H)^d` cubes of side
`H`, centered at `y + Hj` with `|j_i| ≤ (T/H - 1)/2`; here `T/H` is a power of `3`
(Section 10). -/
noncomputable def contrTiles (p : ConstructionParams d) (n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ =>
    Finset.Icc (-(((3 ^ (p.S.m (n + 1) - p.S.m n - contrExp p n) - 1) / 2 : ℕ) : ℤ))
      (((3 ^ (p.S.m (n + 1) - p.S.m n - contrExp p n) - 1) / 2 : ℕ) : ℤ)

/-- The cube of side `H` centered at `x` is *stopped* (Section 10): `2V` contains
`N_{n+8}` points of `ℤ^d` at mutual sup distance at least `65 r_n` at each of which `F_n`
occurs. -/
def IsStopped (p : ConstructionParams d) (run : Run d) (n : ℕ)
    (Gn : (Fin d → ℤ) → Realization d → Prop) (x : PDE.Vec d) (ω : Realization d) : Prop :=
  ∃ W : Finset (Fin d → ℤ), W.card = p.S.capN (n + 8) ∧
    (∀ w ∈ W, latticePoint w ∈ cube x (2 * contrSide p n)) ∧
    (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → 65 * p.S.r n ≤ dist (latticePoint w) (latticePoint w')) ∧
    ∀ w ∈ W, failure p run n Gn w ω

/-- The Loewner order `X ≤ Y` of (symmetric) `2d × 2d` matrices, as the order of their quadratic
forms (Section 10). -/
def LoewnerLE (X Y : Mat2 d) : Prop :=
  ∀ v : Vec2 d, dotProduct v (Matrix.mulVec X v) ≤ dotProduct v (Matrix.mulVec Y v)

/-- The contraction test `Contr_n(z)` (`e.contr.test`, Section 10): every cube
`Q = y + T□₀ ⊆ z + 4T□₀`, `y ∈ ℤ^d`, satisfies `(H/T)^d ∑_V Ã(V) ≤ (1 + ε_{n+1}/40) B_{σ_{n+1}}`,
where `Ã(V) = B_{σ_n}` on stopped tiles and `Ã(V) = A(V; a_n^{∂V})` otherwise. The matrices are
asserted to exist; they are unique where defined. `Gn` is the family `𝒢_n`. -/
def contrTest (p : ConstructionParams d) (run : Run d) (n : ℕ)
    (Gn : (Fin d → ℤ) → Realization d → Prop) (z : Fin d → ℤ) (ω : Realization d) : Prop :=
  ∀ y : Fin d → ℤ,
    cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)) →
    ∃ A : (Fin d → ℤ) → Mat2 d,
      (∀ j ∈ contrTiles p n,
        let x := latticePoint y + contrSide p n • latticePoint j
        let V := cube x (contrSide p n)
        let c := cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω
          (run.sigma n) V
        (IsStopped p run n Gn x ω → A j = bSigma (run.sigma n)) ∧
        (¬ IsStopped p run n Gn x ω → IsCGData V c ∧ IsCoarseGrainedMatrix V c (A j))) ∧
      LoewnerLE ((contrSide p n / p.S.r (n + 1)) ^ d • ∑ j ∈ contrTiles p n, A j)
        ((1 + p.S.eps (n + 1) / 40) • bSigma (run.sigma (n + 1)))


end IsotropicDrift.Construction

end
