/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.KitSpec
public import IsotropicDrift.Construction.KitFill

/-!
# The substep test `𝒯^sub_{n,ν}(z)` (Section 11)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} (p : ConstructionParams d) (kit : Kit d)

-- NOTE: `contrTest`, `incrementEvent`, `stageTest`, `stageEvents` and the tiling notions
-- (`tileSide`, `tileCount`, `tileCenter`, `IsStoppedCube`) are not defined here.

/-! #### The substep tests -/

/-- `l_ν = s_{ν+1}/s_ν` (Section 11). -/
noncomputable def substepRatio (n ν : ℕ) : ℝ := substepScale p n (ν + 1) / substepScale p n ν

/-- `d_0 = 2 ε_n L^{-5/4}`, `d_{ν+1} = r^{4δ₁} l_ν^{-1/2} d_ν` (Section 11). -/
noncomputable def substepD (n : ℕ) : ℕ → ℝ
  | 0 => 2 * p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ))
  | ν + 1 => p.S.r n ^ (4 * p.K.delta1 p.α) * substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD n ν

/-- The working side `R_ν` (Section 11): `R_{n_sub - 1} = 34 T`,
`R_μ = 53 T + 20 Σ_{j=μ+1}^{n_sub-2} s_{j+1}` for `μ ≤ n_sub - 2`. -/
noncomputable def workSide (n ν : ℕ) : ℝ :=
  if ν + 1 = (nSub d) then 34 * p.S.r (n + 1)
  else 53 * p.S.r (n + 1) + 20 * ∑ j ∈ Finset.Ico (ν + 1) ((nSub d) - 1), substepScale p n (j + 1)

/-- The lattice `𝒩(x₀, ϱ) = x₀ + ϱ (2⌈l²⌉ + 1)^{-1} ℤ^d` (Section 11). -/
def latticeNet (x₀ : PDE.Vec d) (ϱ l : ℝ) : Set (PDE.Vec d) :=
  {x | ∃ k : Fin d → ℤ, x = x₀ + (ϱ / (2 * (⌈l ^ 2⌉₊ : ℝ) + 1)) • latticePoint k}

/-- The gradient of the Newtonian kernel, `∇Γ(v)` for `v ≠ 0`. (Section 11) -/
noncomputable def newtonGrad (d : ℕ) (v : PDE.Vec d) : PDE.Vec d :=
  fun j => fderiv ℝ (newtonKernel d) v (PDE.basisVec j)

/-- `∇_y G(y, x)` for the Dirichlet Green function `G` of `-Δ` on `B_R(c)`:
`G(y, x) = Γ(y - x) - (R/|x - c|)^{d-2} Γ(y - x*)`, `x* = c + R²(x - c)/|x - c|²`; at `x = c` the
image term is constant in `y`, so `∇_y G(y, c) = ∇Γ(y - c)`. (Section 11) -/
-- NOTE: the Dirichlet Green function of the ball is not given in the paper; the standard Kelvin-image formula is used.
noncomputable def greenGrad (c : PDE.Vec d) (R : ℝ) (x y : PDE.Vec d) : PDE.Vec d := by
  classical
  exact if x = c then newtonGrad d (y - c) else
    newtonGrad d (y - x) - (R / PDE.vecEuclideanNorm (x - c)) ^ (d - 2) •
      newtonGrad d (y - (c + (R ^ 2 / PDE.vecEuclideanNorm (x - c) ^ 2) • (x - c)))

/-- The cell `W = x_W + H □₀`, `x_W = z + H k`, `H = r_{n-1}` (Section 11). -/
noncomputable def cellCenter (n : ℕ) (z k : Fin d → ℤ) : PDE.Vec d :=
  latticePoint z + p.rShifted (n + 1) • latticePoint k

/-- `W ∈ 𝒮_{z'}`: `2W ⊆ B_{6S-4H}(z')` (Section 11). -/
def inSelector (n ν : ℕ) (z' : PDE.Vec d) (xW : PDE.Vec d) : Prop :=
  cube xW (2 * p.rShifted (n + 1)) ⊆
    eBall z' (6 * substepScale p n (ν + 1) - 4 * p.rShifted (n + 1))

/-- The weights of the family *Green differences* (Section 11). -/
def IsGreenWeight (n ν : ℕ) (z : Fin d → ℤ) (a : (Fin d → ℤ) → PDE.Vec d) : Prop :=
  let S := substepScale p n (ν + 1)
  ∃ (z₀ z' : Fin d → ℤ) (x : PDE.Vec d),
    latticePoint z₀ ∈ cube (latticePoint z) (workSide p n ν + 1.2 * S) ∧
    PDE.vecEuclideanNorm (latticePoint z' - latticePoint z₀) ≤ 2.1 * S ∧
    x ∈ latticeNet (latticePoint z₀) S (substepRatio p n ν) ∧
    x ∈ eBall (latticePoint z₀) (2 * S) ∧
    ∀ k, ∃ (u u' : PDE.Vec d), a k = u - u' ∧
      (inSelector p n ν (latticePoint z') (cellCenter p n z k) →
        u = ⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)),
          greenGrad (latticePoint z') (6 * S) x y) ∧
      (¬ inSelector p n ν (latticePoint z') (cellCenter p n z k) → u = 0) ∧
      (inSelector p n ν (latticePoint z₀) (cellCenter p n z k) →
        u' = ⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)),
          greenGrad (latticePoint z₀) (6 * S) x y) ∧
      (¬ inSelector p n ν (latticePoint z₀) (cellCenter p n z k) → u' = 0)

/-- The weights of the family *smooth currents* (Section 11): `𝐕 = S Φ_S(x - ·) e_i`, `x ∈
𝒩(z, S) ∩ Q_{R_ν + 2S}`, `z₀` an integer point nearest to `x`, and `∇(-Δ_{B_{6S}(z₀)})^{-1}∇·𝐕 =
∇w` with `w ∈ H¹₀(B_{6S}(z₀))`, `-Δw = ∇·𝐕`. -/
-- NOTE: 'the integer point nearest to x' has ties; every nearest point is allowed (stronger test).
def IsCurrentWeight (n ν : ℕ) (z : Fin d → ℤ) (a : (Fin d → ℤ) → PDE.Vec d) : Prop :=
  let S := substepScale p n (ν + 1)
  ∃ (x : PDE.Vec d) (i : Fin d) (z₀ : Fin d → ℤ) (w : PDE.Vec d → ℝ) (Dw : PDE.Vec d → PDE.Vec d),
    x ∈ latticeNet (latticePoint z) S (substepRatio p n ν) ∧
    x ∈ cube (latticePoint z) (workSide p n ν + 2 * S) ∧
    (∀ z'' : Fin d → ℤ, PDE.vecEuclideanNorm (x - latticePoint z₀) ≤
      PDE.vecEuclideanNorm (x - latticePoint z'')) ∧
    IsDirichletSolution (eBall (latticePoint z₀) (6 * S)) (fun _ => 1)
      (fun y => (S * mollifierScaled kit.mollifier S (x - y)) • (Pi.single i (1 : ℝ) : PDE.Vec d))
      (fun _ => 0) (fun _ => 0) (fun _ => 0) w Dw ∧
    ∀ k, (inSelector p n ν (latticePoint z₀) (cellCenter p n z k) →
        a k = ⨍ y in cube (cellCenter p n z k) (1.5 * p.rShifted (n + 1)),
          ((S * mollifierScaled kit.mollifier S (x - y)) • (Pi.single i (1 : ℝ) : PDE.Vec d) + Dw y)) ∧
      (¬ inSelector p n ν (latticePoint z₀) (cellCenter p n z k) → a k = 0)

/-- The reflection of the real line into `[a, b]` by even extension, `a < b`. (Section 11) -/
noncomputable def foldInterval (a b t : ℝ) : ℝ :=
  a + min ((t - a) - 2 * (b - a) * ⌊(t - a) / (2 * (b - a))⌋)
    (2 * (b - a) - ((t - a) - 2 * (b - a) * ⌊(t - a) / (2 * (b - a))⌋))

/-- The even reflection of `ℝ^d` into the closed cube `x + s□₀`. (Section 11) -/
noncomputable def foldCube (x : PDE.Vec d) (s : ℝ) (y : PDE.Vec d) : PDE.Vec d :=
  fun i => foldInterval (x i - s / 2) (x i + s / 2) (y i)

/-- The *free fill* `G` of `g` on the open cube `U = cube x s` (t.constitutive, Section 11): on the
union `D̂` of the components of `H(3.6)` meeting `U` (`I` their labels), the fill `Φ_{D̂}` of the
even reflection of `g`; `g` elsewhere. -/
-- NOTE: `G` is defined on the components of `H(3.6)` meeting `U`; taken as `g` elsewhere (`Φ_D w - w` vanishes off `H(3.50)`).
noncomputable def freeFill (H : Set (Label d)) (x : PDE.Vec d) (s : ℝ) (g : PDE.Vec d → ℝ) :
    PDE.Vec d → ℝ := by
  classical
  exact fun y =>
    if y ∈ ⋃ x' ∈ fillBalls H 3.6 ∩ cube x s, connectedComponentIn (fillBalls H 3.6) x' then
      kit.fillComp {β ∈ H | eBall β.center (3.6 * (cRad d * β.radius)) ⊆
          ⋃ x' ∈ fillBalls H 3.6 ∩ cube x s, connectedComponentIn (fillBalls H 3.6) x'}
        (⋃ x' ∈ fillBalls H 3.6 ∩ cube x s, connectedComponentIn (fillBalls H 3.6) x')
        (fun y' => g (foldCube x s y')) y
    else g y

/-- `V = u_{W,k}`: the solution in `G + H¹₀(2W)` of `-∇·(a_n ∇V) = 0` with `G` the free fill of
`g(x) = x_k` on `U = 2W` (t.constitutive with `𝐜 = a_n`, `F = 0`; Section 11). -/
def IsCellSolution (n : ℕ) (st : State d) (ω : Realization d) (xW : PDE.Vec d) (j : Fin d)
    (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d) : Prop :=
  ∃ DG : PDE.Vec d → PDE.Vec d,
    IsDirichletSolution (cube xW (2 * p.rShifted (n + 1))) (st.coeff ω) (fun _ => 0) (fun _ => 0)
      (freeFill kit st.labels xW (2 * p.rShifted (n + 1)) (fun y => y j)) DG u Du

/-- The cell mass `Y_W ∈ ℝ^d` of the cell `W` (Section 11): `0` unless the cell test `G_W` holds
(`W` clean: `2W ∩ 𝒫_n^- = ∅`, and `s ‖f_ν‖_{L̲^{2d}(B_{3s}(x_W))} ≤ C₀ d_ν`, `C₀ = 7^d`,
the paper says "the number of cubes of side `s` covering a ball of radius `3s`"), and
`(Y_W)_k = ∫ π_W ∇u_{W,k} · f_ν` otherwise. -/
-- NOTE: `C₀(d)` ('the number of cubes of side s covering a ball of radius 3s', Section 11) is not determined; recommendation `7^d`.
def IsCellMass (n ν : ℕ) (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d)
    (f : PDE.Vec d → PDE.Vec d) (xW : PDE.Vec d) (Y : PDE.Vec d) : Prop :=
  let H := p.rShifted (n + 1)
  let cellTest : Prop := Disjoint (cube xW (2 * H)) Pm ∧
    ENNReal.ofReal (substepScale p n ν) *
        vecAvgLpNorm (2 * d : ℕ) (eBall xW (3 * substepScale p n ν)) f ≤
      ENNReal.ofReal (7 ^ d * substepD p n ν)
  (¬ cellTest → Y = 0) ∧
  (cellTest → ∀ j : Fin d, ∃ (u : PDE.Vec d → ℝ) (Du : PDE.Vec d → PDE.Vec d),
    IsCellSolution p kit n st ω xW j u Du ∧
    Y j = ∫ x, kit.partition (H⁻¹ • (x - xW)) * PDE.vecDot (Du x) (f x))

/-- **The substep test `𝒯^sub_{n,ν}(z)`** (Section 11, (e.substep.tests)): for the cell masses `Y_W`,
`|Σ_W a_W · Y_W| ≤ r^{0.99 δ₁} l^{-1/2} d_ν` for every weight family of the two types. `f` is the
residual `f_ν`. -/
def substepTest (n ν : ℕ) (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d)
    (f : PDE.Vec d → PDE.Vec d) (z : Fin d → ℤ) : Prop :=
  ∃ Y : (Fin d → ℤ) → PDE.Vec d,
    (∀ k, IsCellMass p kit n ν Pm st ω f (cellCenter p n z k) (Y k)) ∧
    ∀ a : (Fin d → ℤ) → PDE.Vec d,
      (IsGreenWeight p n ν z a ∨ IsCurrentWeight p kit n ν z a) →
        |∑ᶠ k, PDE.vecDot (a k) (Y k)| ≤
          p.S.r n ^ (0.99 * p.K.delta1 p.α) * substepRatio p n ν ^ (-(1 / 2 : ℝ)) * substepD p n ν


end IsotropicDrift.Construction

end
