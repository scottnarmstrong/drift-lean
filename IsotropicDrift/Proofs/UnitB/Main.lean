/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.RepairConseq.OldRadii
import IsotropicDrift.Proofs.UnitB.Assembly
import IsotropicDrift.Proofs.UnitB.CoeffElliptic
import IsotropicDrift.Proofs.UnitB.GeomFacts
import IsotropicDrift.Proofs.UnitB.Prefix
import IsotropicDrift.Proofs.UnitB.SobolevConst

/-!
# Lemma `l.unit`, second half: the annulus bound, (i) and (ii)

For a group `γ` admitted at output `t = n + 1`, every continuous unit-trace solution (Section 13)
satisfies the bounds of Section 13 (the `(2 C_shell)^{±N}` bounds off the closed balls `3.5 r_core`,
and `|u - 1| ≤ C 𝒫_γ ≤ C r^{-.19 τ}` off the balls `1.01 r̃_α`), given the update `p.update(a)`
in its new form (hypothesis), the induction hypothesis at every earlier date, and the
capacitary decay off the balls `1.01 r̃_α`.

**Quantifier order.** The exterior Sobolev constant `Λ` of Section 13 is `A · κ.C` (extension constant
of the kit constants `κ`); the thresholds `C_shell`, `C` of the core theorem depend on `Λ`.
Hence they cannot precede `κ`: the theorem is stated under `ForConstructionsKC` (one constant
`C ≥ 2`, used both as the threshold `C ≤ K.cShell` and as the bound `C`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem unit_bounds_of_positive_of_inputs (hd : 3 ≤ d) :
    ForConstructionsKC fun C p kit _ _ P X =>
      2 ≤ C ∧ (C ≤ p.K.cShell → ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        (∀ ω : Realization d, InRealizationSpace p.Lam ω →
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
          (∀ x, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
            OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
              (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) - |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff))) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ γ ∈ c.admitted n,
          ∀ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
            c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
            IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du →
            (∀ x ∈ repairBall γ, 0 < u x) →
            (∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius),
              ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
                u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) ∧
            (∀ x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius),
              |u x - 1| ≤ C * c.profile n γ x ∧
                c.profile n γ x ≤ C * p.S.r n ^ (-(0.19 * p.K.tau p.α)))) := by
  apply forConstructionsKC_of_forParameters
  intro κ
  obtain ⟨Λ, hΛ, hSob⟩ := unitB_exterior_sobolev hd κ
  obtain ⟨Ccount, hCc, hGF⟩ := forParameters_repairGeomFacts (d := d)
  obtain ⟨cS, C₁, hcS, hC₁, hhier⟩ := unitB_hier hd Λ Ccount hΛ hCc
  refine ⟨max cS C₁, ?_⟩
  refine forParameters_mono (forParameters_and (forParameters_of_hierarchyScales hSob)
    (forParameters_and (forParameters_of_hierarchyScales (harnack_kit_standing hd κ))
    (forParameters_and forParameters_lam_le_c0 (forParameters_and hGF
    (forParameters_and old_radii (forParameters_of_hierarchyScales hhier)))))) ?_
  rintro p ⟨hS, -, ⟨hl1, hl2⟩, hgf, hold, hH⟩ kit hkit Ω _ P X
  refine ⟨(hcS.trans (le_max_left _ _)), fun hC run n hn hRun hIH hupdstep hupd ω hω c hc γ hγ u du
    hsol hcont _ _ => ?_⟩
  subst hc
  have hRep := (hupdstep ω hω).1
  have hupdω := hupd ω hω
  dsimp only at hupdω
  obtain ⟨hρW, hhW, hskew, hchi, -, -, hcoeff⟩ := hupdω
  obtain ⟨hadm, hcount⟩ := (hIH n le_rfl).h2 ω hω
  have hρn := ((hIH n le_rfl).h3 ω hω).2.2.1
  exact hH ((le_max_left _ _).trans hC) (max cS C₁) (le_max_right _ _) p.E p.η p.Lam p
    rfl hl1 hl2 hgf (fun c hc n hn h1 h2 a ha => ((hold c hc n hn h1 h2).2 a ha).2)
    (RepairCtx.ofRun p (good p kit run) run ω) rfl n hn hadm hcount
    (hS p.E p.η p.Lam n _ hadm kit.ext hkit.2.1) hω hRep.1 hRep.2.1
    (fun x => upd_rho_pos (RepairCtx.ofRun p (good p kit run) run ω) n hρn hchi x) hskew hρW hhW
    hcoeff γ hγ u du hsol hcont

end IsotropicDrift.Construction

end
