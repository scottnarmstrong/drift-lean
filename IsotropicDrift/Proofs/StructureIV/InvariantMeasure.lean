/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Frozen.Defs.DensityMoment
public import IsotropicDrift.Frozen.Defs.IsCovariantField
public import IsotropicDrift.Frozen.Defs.IsJointlyStationary
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import IsotropicDrift.Frozen.Defs.Stationarity
public import IsotropicDrift.Proofs.Density.DensityScales
public import IsotropicDrift.Proofs.MomentsClose.ChiExplicit
public import IsotropicDrift.Proofs.StructureIV.Density
import IsotropicDrift.Proofs.StructureIV.BorelCantelli
import IsotropicDrift.Proofs.StructureIV.Convergence
import IsotropicDrift.Proofs.StructureIV.Equation
import IsotropicDrift.Proofs.StructureIV.Gluing
import IsotropicDrift.Proofs.StructureIV.Stationary
import IsotropicDrift.Proofs.StructureIV.Moments
import IsotropicDrift.Proofs.LocalFactor.Coefficient
import IsotropicDrift.Proofs.Density.CellMoments
import IsotropicDrift.Proofs.Density.Increment
import IsotropicDrift.Proofs.Structure.LocalMeasurable
import IsotropicDrift.Proofs.Structure.StateFacts

/-!
# `t.structure`(iv) for one construction (Section 15)

For one set of parameters, kit and environment: the run of the construction with `𝒮(n)` for all
`n`, the contact bound of `l.contact`, the bound `|log χ_n| ≤ l_n` of `p.update`(a), the limit
`ρ̄` of the means and the residual bounds above an almost surely finite scale give the invariant
density `ρ = lim ρ_n / ρ̄` with all the clauses of `t.structure`(iv).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.StructureIV

variable {d : ℕ}

/-- **`t.structure`(iv)** for one construction, with the stage fields
`ρ_n = ` density of the state of `realize a bs` and `ρ = ivDensity run ρ̄`. The constant `c(d)`
is the smallness of `|a - Id|` needed for the regularity of the limit (`l.rough`(ii)). -/
theorem iv_invariant_measure (d : ℕ) (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {a : Ω → PDE.Vec d → PDE.Mat d} {bs : ℕ → Ω → PDE.Vec d → PDE.Vec d}
      {b : Ω → PDE.Vec d → PDE.Vec d} {p : ConstructionParams d} {kit : Kit d} {run : Run d}
      {CB ρbar : ℝ} {X : Ω → ℝ},
      1 ≤ p.Lam → p.Lam ≤ 1 + c ^ 2 / 16 → DensityScales p →
      IsRandomEnvironment a bs → Stationarity P a bs →
      (∀ᵐ ω ∂P, InRealizationSpace p.Lam (realize a bs ω)) →
      (∀ᵐ ω ∂P, ∀ s : Set (PDE.Vec d), Bornology.IsBounded s →
        ∀ i : Fin d, MemLp (fun x => b ω x i) (2 * d : ℕ) (volume.restrict s)) →
      IsRun p kit P (realize a bs) run →
      (∀ n, InductionHypothesis p kit P (realize a bs) run n) →
      -- `l.contact`
      (∀ j : ℕ, 9 ≤ j → ∀ z : Fin d → ℤ,
        P (realize a bs ⁻¹' contactEvent p kit run j z) ≤
          ENNReal.ofReal (2 * p.S.r (j - 9) ^
            (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2)))) →
      -- `p.update`(a)
      (∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ n x,
        |Real.log ((run.upd n ω).rho x / (run.state n ω).fields.rho x)| ≤ chiLogBound p n) →
      1 / 2 ≤ ρbar → ρbar ≤ 2 →
      Tendsto (meanDensity P (realize a bs) run) atTop (𝓝 ρbar) →
      (∀ n, densityMoment P (fun ω => (run.state n (realize a bs ω)).fields.rho)
        (p.K.upsilon p.α) ≤ ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α)) →
      -- the residual bounds above the minimal scale
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → X ω ≤ (3 : ℝ) ^ m →
        StructureBounds p.S CB (a ω) (b ω) (p.S.stage m) (run.sigma (p.S.stage m))
          (run.state (p.S.stage m) (realize a bs ω)).fields.rho
          (run.state (p.S.stage m) (realize a bs ω)).fields.drho
          (run.state (p.S.stage m) (realize a bs ω)).fields.h
          (run.state (p.S.stage m) (realize a bs ω)).fields.dh
          (run.state (p.S.stage m) (realize a bs ω)).labels m ∅) →
      ∃ (ρinv : Ω → PDE.Vec d → ℝ) (Dρinv : Ω → PDE.Vec d → PDE.Vec d),
        Measurable (Function.uncurry ρinv) ∧ IsCovariantField a bs ρinv ∧
        IsJointlyStationary P a bs
          (Sum.elim (fun (n : ℕ) ω => (run.state n (realize a bs ω)).fields.rho)
            (Sum.elim (fun (q : ℕ × Fin d × Fin d) ω x =>
                (run.state q.1 (realize a bs ω)).fields.h x q.2.1 q.2.2)
              (fun _ : Unit => ρinv))) ∧
        (∀ᵐ ω ∂P,
          TendstoLocallyUniformly (fun n => (run.state n (realize a bs ω)).fields.rho)
            (fun x => ρbar * ρinv ω x) atTop ∧
          Continuous (ρinv ω) ∧ (∀ x, 0 < ρinv ω x) ∧
          IsW1pLocWithGrad (2 * d : ℕ) (ρinv ω) (Dρinv ω) ∧
          ∀ φ : PDE.WeakTestFunction (Set.univ : Set (PDE.Vec d)),
            Integrable (fun x => PDE.vecDot
              (PDE.matVecMul (a ω x).transpose (Dρinv ω x) + ρinv ω x • b ω x)
              (fun i => φ.partialDeriv i x)) ∧
            ∫ x, PDE.vecDot
              (PDE.matVecMul (a ω x).transpose (Dρinv ω x) + ρinv ω x • b ω x)
              (fun i => φ.partialDeriv i x) = 0) ∧
        ∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρinv ω x)) ∂P = 1 ∧
        densityMoment P ρinv (p.K.upsilon p.α) ≤
          ENNReal.ofReal (4 * 4 ^ p.K.upsilon p.α) := by
  obtain ⟨c, hc, hc', hregular⟩ := iv_regularity_of_local d hd
  refine ⟨c, hc, hc', ?_⟩
  intro Ω _ P _ a bs b p kit run CB ρbar X hL1 hL2 hsc henv hst hreal hb hrun hI hcontact hchi
    hρ1 hρ2 hmean h6 hbounds
  have hd0 : 0 < d := by omega
  have hρ0 : 0 < ρbar := lt_of_lt_of_le (by norm_num) hρ1
  let ρinv : Ω → PDE.Vec d → ℝ := fun ω => ivDensity run ρbar (realize a bs ω)
  have hρc (ω : Ω) : Continuous (ρinv ω) := (continuous_ivLim _).div_const ρbar
  have hρp (ω : Ω) (x : PDE.Vec d) : 0 < ρinv ω x := div_pos (ivLim_pos _ x) hρ0
  have hmul (ω : Ω) : (fun x => ρbar * ρinv ω x) =
      ivLim (fun n => (run.state n (realize a bs ω)).fields.rho) := by
    funext x
    exact mul_div_cancel₀ _ hρ0.ne'
  have hcov (n : ℕ) : IsShiftCovariantState (run.state n) := (hI n).h1_state.2.1
  -- convergence
  have hconv : ∀ᵐ ω ∂P, TendstoLocallyUniformly
      (fun n => (run.state n (realize a bs ω)).fields.rho)
      (fun x => ρbar * ρinv ω x) atTop := by
    filter_upwards [iv_ae_eventually_not_contact hd hsc hcontact] with ω hω
    rw [hmul]
    exact tendstoLocallyUniformly_ivLim
      (iv_ivGood_run hrun hI (realize a bs ω) (fun _ => hω) (hchi _))
  -- regularity and equation
  have heq : ∀ᵐ ω ∂P, ∃ Dg : PDE.Vec d → PDE.Vec d,
      IsW1pLocWithGrad (2 * d : ℕ) (ρinv ω) Dg ∧
      ∀ φ : PDE.WeakTestFunction (Set.univ : Set (PDE.Vec d)),
        Integrable (fun x => PDE.vecDot
          (PDE.matVecMul (a ω x).transpose (Dg x) + ρinv ω x • b ω x)
          (fun i => φ.partialDeriv i x)) ∧
        ∫ x, PDE.vecDot
          (PDE.matVecMul (a ω x).transpose (Dg x) + ρinv ω x • b ω x)
          (fun i => φ.partialDeriv i x) = 0 := by
    filter_upwards [hconv, hreal, hb, hbounds] with ω hlim hω hbω hs
    have hnear := LocalFactor.localFactor_near_identity (ω := realize a bs ω) (c := c) hω hL1
      hc.le (hc'.trans (by norm_num)) hL2
    exact hregular (a ω) (b ω) (ρinv ω) hω.1 hnear hbω (hρc ω) fun z =>
      iv_local_solution hd hrun hI hω hc' hnear hbω hs hρ0.ne' (hρc ω) hlim (latticePoint z)
  have hgrad : ∀ ω, ∃ Dg : PDE.Vec d → PDE.Vec d,
      (∃ Dg' : PDE.Vec d → PDE.Vec d,
        IsW1pLocWithGrad (2 * d : ℕ) (ρinv ω) Dg' ∧
        ∀ φ : PDE.WeakTestFunction (Set.univ : Set (PDE.Vec d)),
          Integrable (fun x => PDE.vecDot
            (PDE.matVecMul (a ω x).transpose (Dg' x) + ρinv ω x • b ω x)
            (fun i => φ.partialDeriv i x)) ∧
          ∫ x, PDE.vecDot
            (PDE.matVecMul (a ω x).transpose (Dg' x) + ρinv ω x • b ω x)
            (fun i => φ.partialDeriv i x) = 0) →
      IsW1pLocWithGrad (2 * d : ℕ) (ρinv ω) Dg ∧
        ∀ φ : PDE.WeakTestFunction (Set.univ : Set (PDE.Vec d)),
          Integrable (fun x => PDE.vecDot
            (PDE.matVecMul (a ω x).transpose (Dg x) + ρinv ω x • b ω x)
            (fun i => φ.partialDeriv i x)) ∧
          ∫ x, PDE.vecDot
            (PDE.matVecMul (a ω x).transpose (Dg x) + ρinv ω x • b ω x)
            (fun i => φ.partialDeriv i x) = 0 := by
    intro ω
    by_cases h : ∃ Dg' : PDE.Vec d → PDE.Vec d,
        IsW1pLocWithGrad (2 * d : ℕ) (ρinv ω) Dg' ∧
        ∀ φ : PDE.WeakTestFunction (Set.univ : Set (PDE.Vec d)),
          Integrable (fun x => PDE.vecDot
            (PDE.matVecMul (a ω x).transpose (Dg' x) + ρinv ω x • b ω x)
            (fun i => φ.partialDeriv i x)) ∧
          ∫ x, PDE.vecDot
            (PDE.matVecMul (a ω x).transpose (Dg' x) + ρinv ω x • b ω x)
            (fun i => φ.partialDeriv i x) = 0
    · obtain ⟨Dg, hDg⟩ := h
      exact ⟨Dg, fun _ => hDg⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Dρ hDρ using hgrad
  -- measurability of the cell integrals
  have hcellm (n : ℕ) : AEMeasurable
      (fun ω => ∫ x in triadicCube d 0, (run.state n (realize a bs ω)).fields.rho x) P :=
    aemeasurable_cell_density henv hreal (hI n)
  have hsc' (n : ℕ) (ω : Ω) : Continuous (run.state n (realize a bs ω)).fields.rho :=
    (hrun.representative n _).1.1
  have hsp (n : ℕ) (ω : Ω) (x : PDE.Vec d) :
      0 < (run.state n (realize a bs ω)).fields.rho x :=
    StructureInternal.rho_pos hrun (hI n) _ x
  have hsm (n : ℕ) (x : PDE.Vec d) :
      Measurable fun ω => (run.state n (realize a bs ω)).fields.rho x :=
    (StructureInternal.measurable_uncurry_rho hd0 henv hrun (hI n)).comp
      (measurable_prodMk_right (y := x))
  have hL2cell (n : ℕ) := cell_density_sq_le hrun hI hsc.2.1 hcellm n
  refine ⟨ρinv, Dρ, measurable_uncurry_ivDensity hd0 henv hrun hI ρbar,
    isCovariantField_ivDensity hcov ρbar,
    iv_isJointlyStationary_run henv hst hreal hrun hI ρbar, ?_, ?_, ?_⟩
  · filter_upwards [hconv, heq] with ω hlim hex
    have h := hDρ ω hex
    exact ⟨hlim, hρc ω, hρp ω, h.1, h.2⟩
  · exact iv_lintegral_cell_eq_one
      (ρs := fun n ω => (run.state n (realize a bs ω)).fields.rho) hρ0 hsc'
      (fun n ω x => (hsp n ω x).le) hρc (fun ω x => (hρp ω x).le) hconv
      (fun n => (hL2cell n).1) (fun n => (hL2cell n).2) hmean
  · exact iv_densityMoment_le
      (ρs := fun n ω => (run.state n (realize a bs ω)).fields.rho) hρ1 hρ2 _ hsc' hsp hsm
      hρp hconv h6

end IsotropicDrift.Construction.StructureIV

end
