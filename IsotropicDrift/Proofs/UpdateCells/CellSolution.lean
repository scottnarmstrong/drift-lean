/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.SubstepTest
public import IsotropicDrift.Construction.ConstitutiveDefs
public import IsotropicDrift.Foundations.RoughDrift.Coefficients
public import IsotropicDrift.Proofs.UpdateCells.FreeFill
import IsotropicDrift.Proofs.UpdateCells.Dirichlet
import IsotropicDrift.Proofs.UpdateCells.Combination
import IsotropicDrift.Foundations.PoincareForms.Domains
import PDEFoundation.Sobolev.H1.Algebra

/-!
# The cell solutions `u_{W,p}`

For the cell `W` of side `H = r_{n-1}` the function `u_{W,p}` is the solution `V` of the
constitutive comparison on `U = 2W` with `c = a_n`, `F = 0` and `g(x) = p · x`
(Section 11).  `IsCellSolution` of the construction is the case `p = e_j`; here it
is extended to all `p`, solved, shown unique almost everywhere and shown linear in `p`.
-/

public section

open MeasureTheory Filter Set PDE
open IsotropicDrift.Construction IsotropicDrift.Foundations.RoughDrift

namespace IsotropicDrift.UpdateCells

variable {d : ℕ}

/-- `u` is the cell solution `u_{W,p}` on `2W`, with `W` the cell of centre `xW` at stage `n`:
the solution in `G + H¹₀(2W)` of `-∇·(a_n ∇u) = 0`, `G` the free fill of `p · x`
(Section 11). -/
@[expose] def IsCellSolutionFor (p : ConstructionParams d) (kit : Kit d) (n : ℕ) (st : State d)
    (ω : Realization d) (xW : Vec d) (pp : Vec d) (u : Vec d → ℝ) (Du : Vec d → Vec d) : Prop :=
  ∃ DG : Vec d → Vec d,
    IsDirichletSolution (cube xW (2 * p.rShifted (n + 1))) (st.coeff ω) (fun _ => 0)
      (fun _ => 0) (freeFill kit st.labels xW (2 * p.rShifted (n + 1)) (vecDot pp)) DG u Du

variable {p : ConstructionParams d} {kit : Kit d} {n : ℕ} {st : State d} {ω : Realization d}
  {xW : Vec d}

/-- The construction's relation `IsCellSolution` is the case `p = e_j`. -/
theorem isCellSolution_iff (j : Fin d) (u : Vec d → ℝ) (Du : Vec d → Vec d) :
    IsCellSolution p kit n st ω xW j u Du ↔
      IsCellSolutionFor p kit n st ω xW (basisVec j) u Du := by
  unfold IsCellSolution IsCellSolutionFor
  rw [vecDot_basisVec_eq]

/-- The side `H` of the cells is positive. -/
theorem cellSide_pos (p : ConstructionParams d) (n : ℕ) : 0 < p.rShifted (n + 1) := by
  unfold ConstructionParams.rShifted
  positivity

/-- `u_*` of a cube is at most any common bound of the expanded radii. -/
theorem uStar_le_of_forall {H : Set (Label d)} {U : Set (Vec d)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ β ∈ H, cRad d * β.radius ≤ B) : uStar H U ≤ B := by
  refine Real.sSup_le ?_ hB
  rintro r ⟨β, hβ, rfl, -⟩
  exact h β hβ

/-- The size condition `8 u_* ≤ 2H` on the cube `2W`. -/
theorem eight_uStar_le {H : Set (Label d)}
    (hrad : ∀ β ∈ H, cRad d * β.radius ≤ p.rShifted (n + 1) / 10 ^ 6) :
    8 * uStar H (cube xW (2 * p.rShifted (n + 1))) ≤ 2 * p.rShifted (n + 1) := by
  have hH := cellSide_pos p n
  have h := uStar_le_of_forall (U := cube xW (2 * p.rShifted (n + 1)))
    (by positivity : (0 : ℝ) ≤ p.rShifted (n + 1) / 10 ^ 6) hrad
  linarith only [h, hH]

variable {κ : KitConstants d}

/-- Existence and almost-everywhere uniqueness of the cell solution, from the standing facts of
the cell estimates. -/
theorem cellSolutionFor_exists_unique_of_standing (hd : 3 ≤ d) (hstand : κ.Standing p)
    (hfill : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S n st.labels) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ β ∈ st.labels, ∀ β' ∈ st.labels, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    (hrad : ∀ β ∈ st.labels, cRad d * β.radius ≤ p.rShifted (n + 1) / 10 ^ 6)
    {μ M : ℝ} (hμ : 0 < μ)
    (hA : IsBoundedCoercive (st.coeff ω) (cube xW (2 * p.rShifted (n + 1))) μ M)
    (hAm : AEStronglyMeasurable (st.coeff ω)
      (volume.restrict (cube xW (2 * p.rShifted (n + 1))))) (pp : Vec d) :
    (∃ u Du, IsCellSolutionFor p kit n st ω xW pp u Du) ∧
      ∀ u Du u' Du', IsCellSolutionFor p kit n st ω xW pp u Du →
        IsCellSolutionFor p kit n st ω xW pp u' Du' →
        u =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] u' ∧
          Du =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] Du' := by
  have hL : 0 < 2 * p.rShifted (n + 1) := mul_pos two_pos (cellSide_pos p n)
  have hU : IsOpen (cube xW (2 * p.rShifted (n + 1))) :=
    Foundations.PoincareForms.isOpen_cube _ _
  have hUb :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
      (2 * p.rShifted (n + 1))).isBoundedDomain.isBounded
  constructor
  · obtain ⟨G, hG⟩ := exists_h1_freeFill hstand hfill hH hγ hγ' hgap hL (eight_uStar_le hrad) pp
    obtain ⟨u, Du, h⟩ := exists_isDirichletSolution_datum hd hU hUb hμ hA G
    rw [hG] at h
    exact ⟨u, Du, G.grad, h⟩
  · rintro u Du u' Du' ⟨DG, h⟩ ⟨DG', h'⟩
    exact isDirichletSolution_datum_unique hd hU hUb hμ hA hAm h h'

/-- The combination `∑ p_j u_j` of the coordinate cell solutions is the cell solution for `p`
("linear in `p`", Section 11). -/
theorem cellSolutionFor_sum_of_standing (hstand : κ.Standing p)
    (hfill : FillIISpec κ p kit.fillComp)
    (hH : IsAdmissibleHierarchy p.S n st.labels) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 100)
    (hgap : ∀ β ∈ st.labels, ∀ β' ∈ st.labels, β.generation < β'.generation →
      cRad d * β.radius ≤ γ * (cRad d * β'.radius))
    (hrad : ∀ β ∈ st.labels, cRad d * β.radius ≤ p.rShifted (n + 1) / 10 ^ 6)
    {u : Fin d → Vec d → ℝ} {Du : Fin d → Vec d → Vec d}
    (hu : ∀ j, IsCellSolution p kit n st ω xW j (u j) (Du j)) (pp : Vec d) :
    IsCellSolutionFor p kit n st ω xW pp (fun x => ∑ j, pp j * u j x)
      (fun x => ∑ j, pp j • Du j x) := by
  have hL : 0 < 2 * p.rShifted (n + 1) := mul_pos two_pos (cellSide_pos p n)
  have hU : IsOpen (cube xW (2 * p.rShifted (n + 1))) :=
    Foundations.PoincareForms.isOpen_cube _ _
  have h (j : Fin d) := (isCellSolution_iff j (u j) (Du j)).mp (hu j)
  choose DG hDG using h
  refine ⟨_, isDirichletSolution_sum hU pp hDG ?_⟩
  exact ae_restrict_of_ae
    (freeFill_ae_eq_sum hstand hfill hH hγ hγ' hgap hL (eight_uStar_le hrad) pp)

end IsotropicDrift.UpdateCells

end
