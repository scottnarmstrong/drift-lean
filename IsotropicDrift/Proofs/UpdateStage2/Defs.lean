/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateCompetitor.Defs
public import IsotropicDrift.Proofs.UpdateCompetitor.Strip
public import IsotropicDrift.Construction.KitFill
public import IsotropicDrift.Proofs.UpdateTestPair.Defs

/-!
# Stage 2 of the comparison: the objects of the correction inside the components (Section 11)

For a component `D̂ = comp x` of `H(3.6)` through a root point `x` (the root `x_i` of the print; every
point of the component is allowed, `root` below is any choice), `D = U ∩ D̂`:

* `s2Whole`: `D` misses `Σ_H` (the case of a whole component, Section 11);
* `s2A`, `s2H`, `s2DH`: `a_i = Σ_W π_W(x_i) ⨍_{3W/2} V`, `h_i = Σ_W π_W(x_i) u_{W,p_W}` and its
  gradient;
* `s2Aff a = a · y - B_a` and `s2W0 = h_i - a_i · y + B_{a_i}`, `s2K = Ṽ - ∇(a_i · y - B_{a_i})`
  (the classical gradient, which agrees almost everywhere with the weak one);
* the same objects `s2Ai, s2Hi, s2Wi, s2Ki` with the case split of the print (all zero except
  `k_i = Ṽ` on a component meeting `Σ_H`);
* `s2D = Ψ⁰ - w⁰_i` and its gradient, the fill `d̃_i = Φ_D d_i`, and `Ψ_#`
  (`m_i` enters as a given family, characterized by the Dirichlet problem of the print).
-/

@[expose] public section

open Set MeasureTheory PDE
open IsotropicDrift.Construction IsotropicDrift.UpdateCompetitor

namespace IsotropicDrift.UpdateStage2

variable {d : ℕ}

/-- The component `D̂` of `H(3.6)` through `x`. -/
def comp (st : State d) (x : Vec d) : Set (Vec d) :=
  connectedComponentIn (fillBalls st.labels 3.6) x

/-- The labels of the component of `H(3.6)` through `x`. -/
def compLabels (st : State d) (x : Vec d) : Set (Label d) :=
  labelsInside st.labels 3.6 (comp st x)

/-- `D_i = U ∩ D̂_i` misses `Σ_H` (Section 11). -/
def s2Whole (st : State d) (U Pm : Set (Vec d)) (H : ℝ) (x : Vec d) : Prop :=
  Disjoint (U ∩ comp st x) (cmpSigmaH U Pm H)

section Pieces

variable (p : ConstructionParams d) (st : State d) (π : Vec d → ℝ) (n ν : ℕ)
  (z z0 : Fin d → ℤ) (Pm : Set (Vec d))

/-- `a_i = Σ_W π_W(x) ⨍_{3W/2} V` (Section 11). -/
noncomputable def s2A (V : Vec d → Vec d) (x : Vec d) : Vec d :=
  ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
    cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x •
      cmpSlope (p.rShifted (n + 1)) V (cellCenter p n z k)

/-- `h_i = Σ_W π_W(x) u_{W,p_W}` (Section 11). -/
noncomputable def s2H (u : (Fin d → ℤ) → Vec d → ℝ) (x y : Vec d) : ℝ :=
  ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
    cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x * u k y

/-- `∇h_i = Σ_W π_W(x) ∇u_{W,p_W}`. -/
noncomputable def s2DH (Du : (Fin d → ℤ) → Vec d → Vec d) (x y : Vec d) : Vec d :=
  ∑ᶠ k ∈ cmpCells p n ν z z0 Pm,
    cmpCellWeight π (p.rShifted (n + 1)) (cellCenter p n z k) x • Du k y

/-- `a · y - B_a`. -/
noncomputable def s2Aff (a y : Vec d) : ℝ :=
  vecDot a y - cmpBp p st a y

/-- `w⁰_i = h_i - a_i · y + B_{a_i}` on a whole component (Section 11). -/
noncomputable def s2W0 (V : Vec d → Vec d) (u : (Fin d → ℤ) → Vec d → ℝ) (x y : Vec d) : ℝ :=
  s2H p π n ν z z0 Pm u x y - s2Aff p st (s2A p π n ν z z0 Pm V x) y

/-- `k_i = Ṽ - ∇(a_i · y - B_{a_i})` on a whole component (Section 11). -/
noncomputable def s2K (dlam : Label d → Vec d → Vec d) (S : ℝ) (V : Vec d → Vec d) (x y : Vec d) :
    Vec d :=
  cmpVtilde p st dlam S z0 V y -
    classicalGradient (s2Aff p st (s2A p π n ν z z0 Pm V x)) y

open scoped Classical in
/-- `w⁰_i` with the case split of the print: `0` on a component meeting `Σ_H`. -/
noncomputable def s2Wi (U : Set (Vec d)) (V : Vec d → Vec d) (u : (Fin d → ℤ) → Vec d → ℝ)
    (x y : Vec d) : ℝ :=
  if s2Whole st U Pm (p.rShifted (n + 1)) x then s2W0 p st π n ν z z0 Pm V u x y else 0

open scoped Classical in
/-- `∇ w⁰_i` with the case split of the print. -/
noncomputable def s2DWi (U : Set (Vec d)) (V : Vec d → Vec d)
    (Du : (Fin d → ℤ) → Vec d → Vec d) (x y : Vec d) : Vec d :=
  if s2Whole st U Pm (p.rShifted (n + 1)) x then
    s2DH p π n ν z z0 Pm Du x y -
      classicalGradient (s2Aff p st (s2A p π n ν z z0 Pm V x)) y
  else 0

open scoped Classical in
/-- `k_i` with the case split of the print: `k_i = Ṽ` on a component meeting `Σ_H`. -/
noncomputable def s2Ki (U : Set (Vec d)) (dlam : Label d → Vec d → Vec d) (S : ℝ)
    (V : Vec d → Vec d) (x y : Vec d) : Vec d :=
  if s2Whole st U Pm (p.rShifted (n + 1)) x then s2K p st π n ν z z0 Pm dlam S V x y
  else cmpVtilde p st dlam S z0 V y

/-- `d_i = Ψ⁰ - w⁰_i` (Section 11). -/
noncomputable def s2D (U : Set (Vec d)) (Ψ0 : Vec d → ℝ) (V : Vec d → Vec d)
    (u : (Fin d → ℤ) → Vec d → ℝ) (x y : Vec d) : ℝ :=
  Ψ0 y - s2Wi p st π n ν z z0 Pm U V u x y

/-- `∇ d_i = ∇Ψ⁰ - ∇ w⁰_i`. -/
noncomputable def s2DD (U : Set (Vec d)) (DΨ0 : Vec d → Vec d) (V : Vec d → Vec d)
    (Du : (Fin d → ℤ) → Vec d → Vec d) (x y : Vec d) : Vec d :=
  DΨ0 y - s2DWi p st π n ν z z0 Pm U V Du x y

/-- `d̃_i`, the fill of `d_i` by `Φ_D` on `D_i = U ∩ D̂_i` (Section 11). -/
noncomputable def s2Fill (ΦD : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ)
    (U : Set (Vec d)) (Ψ0 : Vec d → ℝ) (V : Vec d → Vec d) (u : (Fin d → ℤ) → Vec d → ℝ)
    (x : Vec d) : Vec d → ℝ :=
  ΦD (compLabels st x) (U ∩ comp st x) (s2D p st π n ν z z0 Pm U Ψ0 V u x)

open scoped Classical in
/-- **`Ψ_#`** (Section 11): `w⁰_i + d̃_i + m_i` on `D_i`, `Ψ⁰` elsewhere. The component of `y` is
`comp st y`, its root is `root (comp st y)`, and `mf C` is the solution `m_i` for the component
`C`. -/
noncomputable def s2Psi (ΦD : Set (Label d) → Set (Vec d) → (Vec d → ℝ) → Vec d → ℝ)
    (U : Set (Vec d)) (Ψ0 : Vec d → ℝ) (V : Vec d → Vec d) (u : (Fin d → ℤ) → Vec d → ℝ)
    (root : Set (Vec d) → Vec d) (mf : Set (Vec d) → Vec d → ℝ) (y : Vec d) : ℝ :=
  if y ∈ testHoleSet st U then
    s2Wi p st π n ν z z0 Pm U V u (root (comp st y)) y +
      s2Fill p st π n ν z z0 Pm ΦD U Ψ0 V u (root (comp st y)) y + mf (comp st y) y
  else Ψ0 y

end Pieces

end IsotropicDrift.UpdateStage2

end
