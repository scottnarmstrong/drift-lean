/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.UpdatePatch
public import IsotropicDrift.Construction.KitSpec

/-!
# The objects of `d.update` (Section 11)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ} (p : ConstructionParams d) (kit : Kit d)

/-! ### C2. The objects of d.update (Section 11) -/

/-- `Δb_n = b_{m_{n+1}} - b_{m_n}` (Section 11). -/
noncomputable def deltaB (n : ℕ) (ω : Realization d) : PDE.Vec d → PDE.Vec d :=
  fun x => ω.b (p.S.m (n + 1)) x - ω.b (p.S.m n) x

open scoped Classical in
/-- The trial coefficient `a_n^Z`: `σ_n Id` on the mask `𝒫_n^-`, `a_n` elsewhere (Section 11). -/
noncomputable def trialCoeff (σ : ℝ) (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d) :
    PDE.Vec d → PDE.Mat d :=
  fun x => if x ∈ Pm then σ • (1 : PDE.Mat d) else st.coeff ω x

/-- `⋃ 𝒟_n`, the union of the holes of `ℋ_n`. (Section 7) -/
def holeUnion (st : State d) : Set (PDE.Vec d) :=
  ⋃ D ∈ holes p st.labels, D.carrier

/-- The *root balls* of the components of the old obstacle `𝒦_n`: the retained balls `B` with
`B_{2.4 b}(p) ∩ W_{>i} = ∅` (d.attached(i), Section 7); each component contains
exactly one (Section 7). -/
def oldRoots (st : State d) : Set (Label d) :=
  {β ∈ oldBalls p st.labels | ∀ β' ∈ oldBalls p st.labels, β.generation < β'.generation →
    Disjoint (eBall β.center (2.4 * β.radius)) (eBall β'.center β'.radius)}

/-- A hole `D ∈ 𝒟_n` is *selected* (d.update, Section 11): `D ∩ 𝒫_n^- = ∅`, `e_n = 0` a.e. on
`D`, and `r^{-δ₁} ≤ ρ_n ≤ r^{δ₁}` on `D`, `r = r_n`. -/
def IsSelectedHole (n : ℕ) (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d)
    (D : Hole d) : Prop :=
  D ∈ holes p st.labels ∧ Disjoint D.carrier Pm ∧
    (∀ᵐ x ∂volume.restrict D.carrier, st.residual ω (p.S.m n) x = 0) ∧
    ∀ x ∈ D.carrier, p.S.r n ^ (-(p.K.delta1 p.α)) ≤ st.fields.rho x ∧
      st.fields.rho x ≤ p.S.r n ^ (p.K.delta1 p.α)

/-- A selected hole *passes* (d.update, Section 11):
`2 r^{2δ₁} r_D ‖ρ_n Δb_n‖_{L̲^{2d}(D)} ≤ 9·10⁻⁶ r^{-1.9τ} ε_n`. -/
def IsPassingHole (n : ℕ) (Pm : Set (PDE.Vec d)) (st : State d) (ω : Realization d)
    (D : Hole d) : Prop :=
  IsSelectedHole p n Pm st ω D ∧
    ENNReal.ofReal (2 * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius) *
      vecAvgLpNorm (2 * d : ℕ) D.carrier (fun x => st.fields.rho x • deltaB p n ω x) ≤
    ENNReal.ofReal (9 / 10 ^ 6 * p.S.r n ^ (-(1.9 * p.K.tau p.α)) * p.S.eps n)

/-- The Newtonian-kernel `Γ_S = Γ - Γ * Φ_S` (Section 11), with the mollifier of the kit. -/
noncomputable def gammaS (S : ℝ) (x : PDE.Vec d) : ℝ :=
  newtonKernel d x - ∫ y, newtonKernel d (x - y) * mollifierScaled kit.mollifier S y

/-- `∂_j Γ_S`, the classical derivative (a.e.; `Γ_S` is smooth off `0` and `|∇Γ_S| ≤ C|x|^{1-d}`). (Section 11) -/
noncomputable def dGammaS (S : ℝ) (x : PDE.Vec d) : PDE.Vec d :=
  fun j => fderiv ℝ (gammaS kit S) x (PDE.basisVec j)

/-- The annular ramp `φ_i` of d.update(ii) (Section 11) of the root ball `i`: the ramp on
`[1.15, 1.37] b_i` of the quotient distance to `p_i` collapsing the balls `B̄_{1.62 b_{i'}}(p_{i'})`
with `k_{i'} < k_i`. -/
noncomputable def annularRamp (st : State d) (i : Label d) (x : PDE.Vec d) : ℝ :=
  ramp (1.15 * i.radius) (1.37 * i.radius)
    (quotientDistBalls {q | ∃ j ∈ oldRoots p st, j.generation < i.generation ∧
      q = (j.center, 1.62 * j.radius)} x i.center)

/-- `λ_i = φ_i ∏_{k_{i'} > k_i} (1 - φ_{i'})` (Section 11). -/
noncomputable def lamAnn (st : State d) (i : Label d) (x : PDE.Vec d) : ℝ :=
  annularRamp p st i x * ∏ᶠ (j ∈ oldRoots p st) (_ : i.generation < j.generation),
    (1 - annularRamp p st j x)

/-- `Π = ∏_i (1 - φ_i)` (Section 11). -/
noncomputable def piAnn (st : State d) (x : PDE.Vec d) : ℝ :=
  ∏ᶠ i ∈ oldRoots p st, (1 - annularRamp p st i x)

/-- The components `i ∈ I_z`: `B̄_{1.62 b_i}(p_i) ⊆ B_{4S}(z)` (Section 11). -/
def annIndex (st : State d) (S : ℝ) (z : Fin d → ℤ) : Set (Label d) :=
  {i ∈ oldRoots p st | closure (eBall i.center (1.62 * i.radius)) ⊆ eBall (latticePoint z) (4 * S)}

/-- The ramp `ϖ_z` of d.update(iii) (Section 11): the ramp on
`[0.75 √d, √d] 3^{-⌈log₃ √d⌉} S` of the quotient distance to `z` collapsing the balls
`B̄_{4 r̂_β}(x_β)` of `ℋ_n`. -/
noncomputable def varpiRamp (st : State d) (S : ℝ) (z : Fin d → ℤ) (x : PDE.Vec d) : ℝ :=
  ramp (0.75 * Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * S)
    (Real.sqrt d * (3 : ℝ) ^ (-(⌈Real.logb 3 (Real.sqrt d)⌉ : ℤ)) * S)
    (quotientDistBalls {q | ∃ β ∈ st.labels, q = (β.center, 4 * (cRad d * β.radius))} x (latticePoint z))

/-- The partition of unity `η_z = ϖ_z / Σ_{z'} ϖ_{z'}` (Section 11). -/
noncomputable def etaPart (st : State d) (S : ℝ) (z : Fin d → ℤ) (x : PDE.Vec d) : ℝ :=
  varpiRamp st S z x / ∑ᶠ z' : Fin d → ℤ, varpiRamp st S z' x

/-- The threshold of the cap test: `C_cap L^{1/n_sub} ε_n L^{-5/4}` (Section 11). -/
noncomputable def capThreshold (n : ℕ) : ℝ :=
  p.E.cCap * p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ))

/-- The data of one run of d.update: the residuals `f_ν`, the uncapped trials `φ*_z` with their
gradients, the weak gradients of the cutoffs, the weak divergence of `𝐉_ν`, the corrections of
the linear step, the intermediate pairs of the nonlinear step and the corrections there. All
are witnesses of `IsUpdateData`; none is chosen. (Section 11) -/
structure UpdateData (d : ℕ) where
  f : ℕ → PDE.Vec d → PDE.Vec d
  phi : ℕ → (Fin d → ℤ) → PDE.Vec d → ℝ
  dphi : ℕ → (Fin d → ℤ) → PDE.Vec d → PDE.Vec d
  dlam : Label d → PDE.Vec d → PDE.Vec d
  deta : ℕ → (Fin d → ℤ) → PDE.Vec d → PDE.Vec d
  divJ : ℕ → PDE.Vec d → ℝ
  lin : ℕ → Hole d → PatchOut d
  rhoSeq : ℕ → PDE.Vec d → ℝ
  hSeq : ℕ → PDE.Vec d → PDE.Mat d
  nl : ℕ → Hole d → PatchOut d

/-- `ϑ_z`: `1` if `‖φ*_z‖_{L^∞(B_{2S}(z))} + S ‖1_{V_ext} q*_z‖_{L̲^{2d}(B_{4S}(z))} +
S ‖f_ν‖_{L̲^{2d}(B_{6S}(z))} ≤ C_cap L^{1/n_sub} ε_n L^{-5/4}`, `0` otherwise (Section 11);
`q*_z = f_ν + a_n^{Z,t} ∇φ*_z`. -/
noncomputable def capTheta (dat : UpdateData d) (n : ℕ) (σ : ℝ) (Pm : Set (PDE.Vec d))
    (st : State d) (ω : Realization d) (ν : ℕ) (z : Fin d → ℤ) : ℝ := by
  classical
  exact if eLpNorm (dat.phi ν z) ⊤
        (volume.restrict (eBall (latticePoint z) (2 * substepScale p n (ν + 1)))) +
      ENNReal.ofReal (substepScale p n (ν + 1)) *
        vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (4 * substepScale p n (ν + 1)))
          (vecIndicator (Vext p st.labels) (fun x =>
            dat.f ν x + matTVec (trialCoeff σ Pm st ω x) (dat.dphi ν z x))) +
      ENNReal.ofReal (substepScale p n (ν + 1)) *
        vecAvgLpNorm (2 * d : ℕ) (eBall (latticePoint z) (6 * substepScale p n (ν + 1)))
          (dat.f ν) ≤ ENNReal.ofReal (capThreshold p n) then 1 else 0

/-- `M_g = r^{δ₁} L^{1/n_sub} ε_n L^{-5/4}` (Section 4, e.prop.update). -/
noncomputable def Mg (p : ConstructionParams d) (n : ℕ) : ℝ :=
  p.S.r n ^ p.K.delta1 p.α * (p.S.bigL n ^ (1 / ((nSub d) : ℝ)) * p.S.eps n *
    p.S.bigL n ^ (-(5 / 4 : ℝ)))


end IsotropicDrift.Construction

end
