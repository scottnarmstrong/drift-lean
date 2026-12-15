/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Frozen.Defs.BallUnion
public import IsotropicDrift.Proofs.UpdateCells.CellSolution
import IsotropicDrift.Proofs.UpdateCells.Scales
import IsotropicDrift.Proofs.UpdateCells.Coefficient
import IsotropicDrift.Proofs.UpdateCells.MaxBound
import IsotropicDrift.Proofs.UpdateCells.CellEnergy
import IsotropicDrift.Foundations.ConstitutiveCore.AffineFillGradient
import IsotropicDrift.Foundations.ConstitutiveCore.AffineFillValue
import IsotropicDrift.Foundations.ConstitutiveCore.AffineReflection
import IsotropicDrift.Foundations.ConstitutiveCore.FillPlateau
import IsotropicDrift.Foundations.PoincareForms.Domains

/-!
# `p.update`, Step 3: the cell solutions

The paper, Section 11.  For a cell `W = x_W + H □₀`,
`H = r_{n-1}` (`p.rShifted (n+1)`), the solution `u_{W,p}` of Theorem `t.constitutive`, before
its part (a), on `U = 2W` with `c = a_n`, `F = 0`, `g = p · x`:

* existence and almost-everywhere uniqueness (`cell_solution_exists_unique`);
* the free fill `G` of `p · x` (`cell_free_fill`) and linearity in `p` (`cell_solution_linear`);
* the weak maximum bound `|u_{W,p} - G| ≤ C |p| H` on `2W` (`cell_solution_max`);
* the energy bound `e.upd.energy` (`cell_energy`).

The ramps `ζ_{y,ε}` of Section 11 are `cellRamp` (`CellRamp.lean`).  The energy bound
is proved with the ramp of the same quotient construction collapsing the balls
`B̄_{2.10 r̃_β}(x_β)` (`BallEnergy.lean`).

The centre `x_W` is arbitrary, and no statement uses that the cell is clean.  All statements are
deterministic: they hold on every realization satisfying the displayed regularity of the state.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal
open IsotropicDrift.Construction

namespace IsotropicDrift.UpdateCells

variable {d : ℕ}

/-- **The cell solutions for a general slope**: `u_{W,p}` exists and `u_{W,p}`, `∇u_{W,p}` are
unique almost everywhere on `2W` (Section 11). -/
theorem cell_solution_for_exists_unique (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n : ℕ) (st : State d) (ω : Realization d) (xW : Vec d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      ∀ pp : Vec d,
        (∃ u Du, IsCellSolutionFor p kit n st ω xW pp u Du) ∧
        ∀ u Du u' Du', IsCellSolutionFor p kit n st ω xW pp u Du →
          IsCellSolutionFor p kit n st ω xW pp u' Du' →
          u =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] u' ∧
            Du =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] Du' := by
  refine forParamsK_of_standing hd _ (fun _ => 1) (fun _ => le_rfl) ?_
  intro κ p kit hstand hfill _ hLam _ hadm hg0 hg100 _ _ n st ω xW hH hω hrep hρ hskew pp
  have hU : IsOpen (cube xW (2 * p.rShifted (n + 1))) :=
    Foundations.PoincareForms.isOpen_cube _ _
  have hUb :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
      (2 * p.rShifted (n + 1))).isBoundedDomain.isBounded
  obtain ⟨hAm, μ, M, hμ, hA⟩ := coeff_isBoundedCoercive hω hLam hrep hρ hskew hU hUb
  exact cellSolutionFor_exists_unique_of_standing hd hstand hfill hH hg0 hg100
    (hadm n _ hH).1 (hadm n _ hH).2 hμ hA hAm pp

/-- **Target (1)**: the relation `IsCellSolution` of the construction has a solution, unique
almost everywhere together with its gradient (Section 11). -/
theorem cell_solution_exists_unique (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n : ℕ) (st : State d) (ω : Realization d) (xW : Vec d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      ∀ j : Fin d,
        (∃ u Du, IsCellSolution p kit n st ω xW j u Du) ∧
        ∀ u Du u' Du', IsCellSolution p kit n st ω xW j u Du →
          IsCellSolution p kit n st ω xW j u' Du' →
          u =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] u' ∧
            Du =ᵐ[volume.restrict (cube xW (2 * p.rShifted (n + 1)))] Du' := by
  intro κ
  obtain ⟨C, hC, h⟩ := cell_solution_for_exists_unique hd κ
  refine ⟨C, hC, ?_⟩
  unfold EventuallyDim at h ⊢
  refine h.mono fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ h =>
    h.mono fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ h => ?_
  intro K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  have h' := h K e1 e2 e3 e4 e5 E e6 e7 e8 α hα hαd
  unfold EventuallyScales at h' ⊢
  refine h'.mono fun _ h' => h'.mono fun _ h' => ?_
  intro S hS Lam hL1 hL2 kit hk n st ω xW hH hω hrep hρ hskew j
  have hj := h' S hS Lam hL1 hL2 kit hk n st ω xW hH hω hrep hρ hskew (basisVec j)
  simpa only [isCellSolution_iff] using hj

/-- **Target (2), the free fill**: `G ∈ H¹(2W)`, `∇G = 0` on `H(3.20)`, `|∇G| ≤ C |p|` with the
constant of `p.fill`, and `|G - p · x| ≤ 8 u_* |p|` (Section 11). -/
theorem cell_free_fill (hd : 3 ≤ d) :
    ForParamsK fun κ _ p kit => ∀ (n : ℕ) (st : State d) (xW : Vec d),
      IsAdmissibleHierarchy p.S n st.labels → ∀ pp : Vec d,
      ∃ G : H1Function (cube xW (2 * p.rShifted (n + 1))),
        G.toFun = freeFill kit st.labels xW (2 * p.rShifted (n + 1)) (vecDot pp) ∧
        G.grad =ᵐ[volume.restrict
          (cube xW (2 * p.rShifted (n + 1)) ∩ fillBalls st.labels 3.20)] 0 ∧
        (∀ᵐ x ∂volume.restrict (cube xW (2 * p.rShifted (n + 1))),
          vecEuclideanNorm (G.grad x) ≤ κ.C * vecEuclideanNorm pp) ∧
        ∀ᵐ x ∂volume.restrict (cube xW (2 * p.rShifted (n + 1))),
          |G x - vecDot pp x| ≤
            8 * uStar st.labels (cube xW (2 * p.rShifted (n + 1))) * vecEuclideanNorm pp := by
  refine forParamsK_of_standing hd _ (fun _ => 1) (fun _ => le_rfl) ?_
  intro κ p kit hstand hfill _ _ _ hadm hg0 hg100 _ _ n st xW hH pp
  have hL : 0 < 2 * p.rShifted (n + 1) := mul_pos two_pos (cellSide_pos p n)
  have hsize := eight_uStar_le (p := p) (n := n) (xW := xW) (hadm n _ hH).2
  have hgap := (hadm n _ hH).1
  have hd0 : 0 < d := by omega
  obtain ⟨G, hG⟩ := exists_h1_freeFill hstand hfill hH hg0 hg100 hgap hL hsize pp
  obtain ⟨w, hw, -⟩ : ∃ w : H1Function (cube xW (2 * p.rShifted (n + 1))),
      w.toFun = vecDot pp ∧ w.grad = fun _ => pp :=
    Foundations.ConstitutiveCore.exists_h1_linear_datum
      (Foundations.PoincareForms.isOpen_cube _ _)
      (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
        (2 * p.rShifted (n + 1))).isBoundedDomain.isBounded pp
  refine ⟨G, hG, ?_, ?_, ?_⟩
  · exact Foundations.ConstitutiveCore.freeFill_gradient_zero hd0 hstand hfill hH hg0 hg100
      hgap hL hsize w G (by rw [hG, hw])
  · exact Foundations.ConstitutiveCore.affineFreeFill_gradient_le hd0 hstand hfill hH hg0 hg100
      hgap hL hsize pp G hG
  · rw [hG]
    exact Foundations.ConstitutiveCore.affineFreeFill_value_le hd0 hstand hfill hH hg0 hg100
      hgap hL hsize pp

/-- **Target (2), the linear family** `u_{W,p} = ∑ p_j u_{W,j}` (Section 11). -/
theorem cell_solution_linear (hd : 3 ≤ d) :
    ForParamsK fun _ _ p kit => ∀ (n : ℕ) (st : State d) (ω : Realization d) (xW : Vec d),
      IsAdmissibleHierarchy p.S n st.labels →
      ∀ (u : Fin d → Vec d → ℝ) (Du : Fin d → Vec d → Vec d),
        (∀ j, IsCellSolution p kit n st ω xW j (u j) (Du j)) → ∀ pp : Vec d,
          IsCellSolutionFor p kit n st ω xW pp (fun x => ∑ j, pp j * u j x)
            (fun x => ∑ j, pp j • Du j x) := by
  refine forParamsK_of_standing hd _ (fun _ => 1) (fun _ => le_rfl) ?_
  intro κ p kit hstand hfill _ _ _ hadm hg0 hg100 _ _ n st ω xW hH u Du hu pp
  exact cellSolutionFor_sum_of_standing hstand hfill hH hg0 hg100 (hadm n _ hH).1
    (hadm n _ hH).2 hu pp

/-- **Target (3)**: the weak maximum bound `|u_{W,p} - G| ≤ C |p| H` on `2W`
(Section 11). -/
theorem cell_solution_max (hd : 3 ≤ d) :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (st : State d) (ω : Realization d) (xW : Vec d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      ∀ (pp : Vec d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
        IsCellSolutionFor p kit n st ω xW pp u Du →
        ∀ᵐ x ∂volume.restrict (cube xW (2 * p.rShifted (n + 1))),
          |u x - freeFill kit st.labels xW (2 * p.rShifted (n + 1)) (vecDot pp) x| ≤
            C * vecEuclideanNorm pp * p.rShifted (n + 1) := by
  refine forParamsK_of_standing hd _ (fun _ => 2 * (Real.sqrt d + 8))
    (fun _ => by linarith only [Real.sqrt_nonneg (d : ℝ)]) ?_
  intro κ p kit hstand hfill _ hLam _ hadm hg0 hg100 _ _ n st ω xW hH hω hrep hρ hskew pp u Du
    hu
  have hU : IsOpen (cube xW (2 * p.rShifted (n + 1))) :=
    Foundations.PoincareForms.isOpen_cube _ _
  have hUb :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
      (2 * p.rShifted (n + 1))).isBoundedDomain.isBounded
  obtain ⟨hAm, μ, M, hμ, hA⟩ := coeff_isBoundedCoercive hω hLam hrep hρ hskew hU hUb
  exact cellSolutionFor_max_of_standing hd hstand hfill hH hg0 hg100
    (hadm n _ hH).1 (hadm n _ hH).2 hμ hA hAm hu

/-- **Target (4), `e.upd.energy`**: on every realization,
`‖1_{V_ext} ∇u_{W,p}‖_{L²(3W/2)} ≤ C |p| |W|^{1/2}` with `|W| = H^d` and the unnormalized
`L²` norm (Section 11).  The closeness `|a_n - Id| ≤ 2 c_eff` off
`B_{1.60}[ℋ_n]` is the hypothesis of `t.constitutive` (Section 11). -/
theorem cell_energy (hd : 3 ≤ d) :
    ForParamsK fun _ C p kit => ∀ (n : ℕ) (st : State d) (ω : Realization d) (xW : Vec d),
      IsAdmissibleHierarchy p.S n st.labels → InRealizationSpace p.Lam ω →
      st.fields.IsRepresentative → (∀ x, 0 < st.fields.rho x) →
      (∀ x, (st.fields.h x).transpose = -st.fields.h x) →
      (∀ᵐ x ∂volume.restrict
        (cube xW (2 * p.rShifted (n + 1)) \ ballUnion 1.60 st.labels),
        OpNormLe (st.coeff ω x - 1) (2 * p.K.cEff)) →
      ∀ (pp : Vec d) (u : Vec d → ℝ) (Du : Vec d → Vec d),
        IsCellSolutionFor p kit n st ω xW pp u Du →
        vecLpNorm 2 (cube xW (3 / 2 * p.rShifted (n + 1)))
            (vecIndicator (Vext p st.labels) Du) ≤
          ENNReal.ofReal (C * vecEuclideanNorm pp *
            Real.sqrt (p.rShifted (n + 1) ^ d)) := by
  refine forParamsK_of_standing hd _ (fun κ => cellEnergyConst d κ.C + 1)
    (fun κ => le_add_of_nonneg_left (Real.sqrt_nonneg _)) ?_
  intro κ p kit hstand hfill hcE hLam _ hadm hg0 hg100 hramp hnest n st ω xW hH hω hrep hρ
    hskew hclose pp u Du hu
  have hU : IsOpen (cube xW (2 * p.rShifted (n + 1))) :=
    Foundations.PoincareForms.isOpen_cube _ _
  have hUb :=
    (Foundations.PoincareForms.isOpenBoundedConvexDomain_cube xW
      (2 * p.rShifted (n + 1))).isBoundedDomain.isBounded
  obtain ⟨hAm, μ, M, hμ, hA⟩ := coeff_isBoundedCoercive hω hLam hrep hρ hskew hU hUb
  have h := cellSolutionFor_energy_of_standing hd hstand hfill hH hg0 hg100
    (hadm n _ hH).1 (hadm n _ hH).2 hμ hA hAm hcE hclose (hramp n _ hH) (hnest n _ hH) hu
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    zero_le_one) (vecEuclideanNorm_nonneg _)) (Real.sqrt_nonneg _)

end IsotropicDrift.UpdateCells

end
