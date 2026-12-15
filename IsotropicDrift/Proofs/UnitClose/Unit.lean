/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
import IsotropicDrift.Proofs.CloseExtension.Extension
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.RepairConseq.OldRadii
import IsotropicDrift.Proofs.UnitA.Basic
import IsotropicDrift.Proofs.UnitB.Assembly
import IsotropicDrift.Proofs.UnitB.CoeffElliptic
import IsotropicDrift.Proofs.UnitB.GeomFacts
import IsotropicDrift.Proofs.UnitB.Prefix
import IsotropicDrift.Proofs.UnitB.SobolevConst
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.UnitClose.Combine

/-!
# Lemma `l.unit` in the statement's quantifier order, conditional on `p.update`(a)

`cS` and `C` precede the kit constants `κ`: the exterior Sobolev constant `Λ` of Section 13 is
taken from the kit constants `κ₀` of `p_extension` (the inequality does not mention the kit),
so `Λ`, hence `cS` and `C`, depend on `d` only. Existence, uniqueness, `W^{1,2d}_loc` and
positivity come from `unit_solution_basic_of_inputs`; the bounds (i), (ii) from the assembly of
`unit_bounds_of_positive_of_inputs`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Lemma `l.unit`** (Section 13) from Proposition `p.update`(a), in the quantifier order of the
statement `unit_trace_solution`. -/
theorem unit_trace_solution_of_update_a (hd : 3 ≤ d)
    (h_update_a :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
        (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
          (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
          (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
        (∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
            (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
            (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) ∧
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
          let jj' : PDE.Vec d → PDE.Mat d := fun x =>
            (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
          IsW1pLocWithGrad (2 * d : ℕ) (run.upd n ω).rho (run.upd n ω).drho ∧
          (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.upd n ω).h x i j)
            ((run.upd n ω).dh i j)) ∧
          (∀ x, IsSkew ((run.upd n ω).h x)) ∧
          (∀ x, 0 < χ x) ∧
          (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
            (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels → OpNormLe (jj' x) B) ∧
            A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
            OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
              (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
                |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff))) :
    ∃ cS : ℝ, 2 ≤ cS ∧ ∃ C : ℝ,
    ForConstructionsK fun p kit _ _ P X =>
      cS ≤ p.K.cShell → ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ γ ∈ c.admitted n,
          (∃ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
              c.IsUnitSolution n γ u du ∧ ContinuousOn u (repairBall γ) ∧
              IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du) ∧
          (∀ (u u' : PDE.Vec d → ℝ) (du du' : PDE.Vec d → PDE.Vec d),
              c.IsUnitSolution n γ u du → c.IsUnitSolution n γ u' du' →
              (∀ᵐ x ∂(volume.restrict (repairBall γ)), u x = u' x) ∧
                ∀ᵐ x ∂(volume.restrict (repairBall γ)), du x = du' x) ∧
          ∀ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
            c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
            IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du ∧
            (∀ x ∈ repairBall γ, 0 < u x) ∧
            (∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius),
              ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
                u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) ∧
            (∀ x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius),
              |u x - 1| ≤ C * c.profile n γ x ∧
                c.profile n γ x ≤ C * p.S.r n ^ (-(0.19 * p.K.tau p.α))) := by
  obtain ⟨cS₁, hcS₁, -, hUA⟩ := unit_solution_basic_of_inputs hd h_update_a
  obtain ⟨κ₀, ext₀, h₀⟩ := p_extension hd
  obtain ⟨Λ, hΛ, hSob⟩ := unitB_exterior_sobolev hd κ₀
  obtain ⟨Ccount, hCc, hGF⟩ := forParameters_repairGeomFacts (d := d)
  obtain ⟨cS, C₁, hcS, hC₁, hhier⟩ := unitB_hier hd Λ Ccount hΛ hCc
  refine ⟨max cS₁ (max cS C₁), hcS.trans ((le_max_left _ _).trans (le_max_right _ _)),
    max cS C₁, ?_⟩
  refine unitC_forConstructionsK_of_forParameters (h_update_a.and hUA)
    (forParameters_and (forParameters_of_hierarchyScales hSob)
    (forParameters_and forParameters_lam_le_c0 (forParameters_and hGF
    (forParameters_and old_radii (forParameters_of_hierarchyScales hhier))))) ?_
  rintro κ p ⟨hS, ⟨hl1, hl2⟩, hgf, hold, hH⟩ kit hkit Ω _ P X ⟨hua, hUAc⟩ hC run n hn hRun hIH
    hupdstep ω hω c hc γ hγ
  obtain ⟨he, hu, hrest⟩ := hUAc ((le_max_left _ _).trans hC) run n hn hRun hIH hupdstep ω hω c hc γ hγ
  refine ⟨he, hu, fun u du hsol hcont => ?_⟩
  obtain ⟨hW, hpos⟩ := hrest u du hsol hcont
  refine ⟨hW, hpos, ?_⟩
  subst hc
  have hRep := (hupdstep ω hω).1
  have hupdω := ((hua run n hRun hIH hupdstep).2.2.2 ω hω)
  dsimp only at hupdω
  obtain ⟨hρW, hhW, hskew, hchi, -, -, hcoeff⟩ := hupdω
  obtain ⟨hadm, hcount⟩ := (hIH n le_rfl).h2 ω hω
  have hρn := ((hIH n le_rfl).h3 ω hω).2.2.1
  have hC' := (le_max_right _ _).trans hC
  exact hH ((le_max_left _ _).trans hC') (max cS C₁) (le_max_right _ _) p.E p.η p.Lam p
    rfl hl1 hl2 hgf (fun c hc n hn h1 h2 a ha => ((hold c hc n hn h1 h2).2 a ha).2)
    (RepairCtx.ofRun p (good p kit run) run ω) rfl n hn hadm hcount
    (hS p.E p.η p.Lam n _ hadm ext₀ (h₀ _)) hω hRep.1 hRep.2.1
    (fun x => upd_rho_pos (RepairCtx.ofRun p (good p kit run) run ω) n hρn hchi x) hskew hρW hhW
    hcoeff γ hγ u du hsol hcont

end IsotropicDrift.Construction

end
