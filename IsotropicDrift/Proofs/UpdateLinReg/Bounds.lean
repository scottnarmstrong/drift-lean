/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateLinReg.LinBd
public import IsotropicDrift.Proofs.UpdateLinReg.Main
public import IsotropicDrift.Proofs.UpdateNonlinear.Main
import IsotropicDrift.Proofs.UpdateBoundsA.Setup
import IsotropicDrift.Proofs.UpdateBoundsA.Geometry
import IsotropicDrift.Proofs.UpdateBoundsA.Inclusions
import IsotropicDrift.Foundations.PatchCore.ScalarValues
import IsotropicDrift.Proofs.PatchAFinal.Main
import IsotropicDrift.Proofs.PatchBForall.Main
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateSteps.Sobolev

/-!
# `update_a`, the bound clauses (Section 4) for the runs of the construction

`linreg_update_core` is the proof of the library (private) `update_a_core` of `UpdateNonlinear.Main`, with
the one further output that the last pair `h_{n-8}` of the generation loop is skew almost everywhere
(`NlLoopInv`). `update_a_bounds` states the last conjunct of the statement `update_a`: `W^{1,2d}_loc`, skewness,
`χ > 0`, the bound `A + B ≤ Λ_n M_g` and the two almost-everywhere clauses off `𝒲_4`, with
`e.upd.linbd` (`linbd_of_run`) and the regularity of the linear pair (`linreg_of_run`) discharged.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The proof of `update_a_core` of `UpdateNonlinear.Main`, with the a.e. skewness of `h_{n-8}` as a
further output. -/
theorem linreg_update_core (hd : 3 ≤ d)
    (h_linbd : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ dat : UpdateData d,
        IsUpdateData p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
        (∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          |chiLin p dat n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
            (run.state n ω) ω x - 1| ≤ 1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)) ∧
        ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
          x ∉ holeUnion p (run.state n ω) ∩ dilatedSet p n (run.state n ω).labels 2 →
            OpNormLe (hLin p kit dat n (run.sigma n)
                ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω x -
              chiLin p dat n (run.sigma n) ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
                (run.state n ω) ω x • (run.state n ω).fields.h x)
              (1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)))
    (h_linreg : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ dat : UpdateData d,
        IsUpdateData p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
        (∃ Dρ : PDE.Vec d → PDE.Vec d, NlW1 (rhoLin p dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω) Dρ) ∧
        ∀ i j : Fin d, ∃ Dh : PDE.Vec d → PDE.Vec d, NlW1 (fun x => hLin p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω x i j) Dh) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
        let jj' : PDE.Vec d → PDE.Mat d := fun x =>
          (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
        (∀ x, 0 < χ x) ∧
        (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
          (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ Vext p (run.state n ω).labels →
            OpNormLe (jj' x) B) ∧
          A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
        (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ dilatedSet p n (run.state n ω).labels 4 →
          |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤
              p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
            OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
              (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
                |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
        (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ dilatedSet p n (run.state n ω).labels 4 →
          OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)) ∧
        ∃ dat : UpdateData d,
          IsUpdateData p kit dat n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω ∧
          (run.upd n ω).rho =ᵐ[volume] dat.rhoSeq (n - 8) ∧
          (run.upd n ω).h =ᵐ[volume] dat.hSeq (n - 8) ∧
          LinPatchClauses p kit dat n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω ∧
          UpdResLinReg p kit dat n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω ∧
          (∀ g < n - 8, ∀ D ∈ nlPG p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
            (run.state n ω) ω g, NlPatchClauses p kit dat n (run.state n ω) ω g D) ∧
          ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), IsSkew (dat.hSeq (n - 8) x) := by
  intro κ
  obtain ⟨Ca, hCa, hpa⟩ := BAt.patchA_used hd κ
  obtain ⟨Cb, hCb, hpb⟩ := BAt.patchB_used hd κ
  have hlin : BAt d _ := h_linbd κ
  have hreg : BAt d _ := h_linreg κ
  have hgeo := BAt.of_hierarchy (updateBoundsA_holes_countable hd)
  have hdisj := BAt.of_hierarchy (holes_same_gen_balls_disjoint hd)
  have hearl := BAt.of_hierarchy (hole_earlier_misses_ball hd)
  have hinc := BAt.of_hierarchy (dilated_inclusions hd)
  have hscal := BAt.of_hierarchy (Foundations.PatchCore.patch_out_scalar_geometry hd)
  have hG := BAt.of_hierarchy (updRes_geometry hd)
  have hnum := BAt.numeric hd
  have hpn := BAt.pass_numeric hd Cb
  have heta := (BAt.eta (d := d)).and BAt.alpha
  refine BAt.mono ((((((((((hlin.and hreg).and hgeo).and hdisj).and hearl).and hinc).and
    hscal).and hpa).and hpb).and hG).and (hpn.and (hnum.and heta))) ?_
  intro K E α S η ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlin, hreg⟩, hgeo⟩, hdisj⟩, hearl⟩, hinc⟩, hscal⟩, hpa⟩, hpb⟩, hG⟩,
    hpn, hnum, ⟨heta, hα1, hαd⟩⟩ Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit run n
    hrun hIH hupd ω hω
  have hlin := hlin Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hIH ω hω
  have hreg := hreg Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hIH ω hω
  have hpa := hpa Lam hLam hLamη kit hkit
  have hpb := hpb Lam hLam hLamη kit hkit
  obtain ⟨hrep, dat, hdat, -, hrho, hh, hcont⟩ := hupd ω hω
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hΛ : Lam ≤ 1 + K.c0 := hLamη.trans (by linarith only [heta.2])
  have hH := (hIH.h2 ω hω).1
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hIH.h3 ω hω
  have hstate := hrun.state_representative n le_rfl ω
  have hinc' := hinc n _ hH E η Lam
  have hGe := hG E η Lam n (run.state n ω) hH
  have hS := nlSetup_of_context hd (p := p) (kit := kit) (dat := dat) (n := n)
    (σ := run.sigma n) (Pm := (RepairCtx.ofRun p (good p kit run) run ω).mask n)
    (st := run.state n ω) (ω := ω) (hnum n) hω hLam hΛ hρ hH3 hdat (hlin dat hdat)
    (hgeo n _ hH) (hdisj n _ hH) (hearl n _ hH) hinc'.1 hinc'.2.1 hinc'.2.2.1
    (fun tr D hD c F v Dv ξ out hout =>
      ((hscal E η Lam n _ hH D hD kit tr c F v Dv ξ out hout).choose_spec.choose_spec.2.2.2))
  -- the linear corrections: clauses of `l.patch`(a) and the skewness of `h_lin`
  have hPHlin : ∀ D ∈ selectedHoles p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
      (run.state n ω) ω, ∃ (Dρ : PDE.Vec d → PDE.Vec d) (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
      PatchHyp p Ca n (run.state n ω).labels 0 D ω.a (run.state n ω).fields.rho Dρ
        (run.state n ω).fields.h Dh := by
    intro D hD
    obtain ⟨hDo, -, hR, -⟩ := hGe.hole D hD.1
    exact ⟨_, _, patchHyp_of_state hd hCa hω hLam hΛ hstate hρ hskew hH3 hDo hR
      (fun x hx => (hD.2.2.2 x hx).1)⟩
  obtain ⟨hlinCl, hlinSkew⟩ := linClauses_of_used hpa hH hdat hPHlin
  have hLinSkew := hLin_skew_ae (kit := kit) (σ := run.sigma n) (hgeo n _ hH) hskew hlinSkew
  -- the base of the loop
  obtain ⟨⟨Dρ0, hρ0⟩, hh0'⟩ := hreg dat hdat
  choose Dh0 hDh0 using hh0'
  have hρ0' : NlW1 (dat.rhoSeq 0) Dρ0 := hρ0.congr_ae (EventuallyEq.symm hdat.2.2.2.2.2.1)
  have hhh : ∀ i j, NlW1 (fun x => dat.hSeq 0 x i j) (Dh0 i j) := fun i j =>
    (hDh0 i j).congr_ae (by
      filter_upwards [hdat.2.2.2.2.2.2.1] with x hx
      rw [hx])
  have hsk0 : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), IsSkew (dat.hSeq 0 x) := by
    filter_upwards [hdat.2.2.2.2.2.2.1, hLinSkew] with x hx hs
    rw [hx]; exact hs
  have h0 : NlLoopInv p kit dat n ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω
      (S.r n ^ (-K.tau α) * Mraw S n) 0 :=
    ⟨⟨Dρ0, Dh0, hρ0', hhh⟩, hsk0, fun g' hg' => absurd hg' (Nat.not_lt_zero _),
      fun g' hg' => absurd hg' (Nat.not_lt_zero _)⟩
  have hloop := nl_loop hd hS hGe hH hω hLam hΛ hdat hstate hcont hpa hCa hpb hCb E.one_le_cDepth
    (hpn n).1 (hpn n).2 h0
  have hstepL : ∀ g < n - 8, ∀ D ∈ passSet p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
      (run.state n ω) ω g, Q1 dat (run.state n ω) g D → Q2 p dat n (run.state n ω) ω g D →
      HoleFacts p dat n (run.state n ω) (S.r n ^ (-K.tau α) * Mraw S n) g D :=
    fun g hg D hD _ _ => (hloop (g + 1) (by omega)).2.2.1 g (Nat.lt_succ_self g) D hD
  obtain ⟨hB1, hB2, hB3⟩ := hS.bounds_det hstepL hrho hh hrep.1 hstate.1
  obtain ⟨he, hne, hBc, -⟩ := numeric_B_e (p := p) (hnum n) hd
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB0 : 0 ≤ E.cDepth ^ (n + 1) * Mraw S n := by
    have := mul_nonneg hn0 he
    linarith only [hne, this]
  have hcE := K.cEff_le
  have hcpos := K.cEff_pos
  have hr1 : 1 ≤ S.r n := by unfold ScaleParameters.r; exact one_le_pow₀ (by norm_num)
  have hM0 : 0 ≤ Mraw S n := (ScaleParameters.Mraw_bounds K hd S n (hnum n).1).1.le
  have hrδ : 1 ≤ S.r n ^ K.delta1 α :=
    Real.one_le_rpow hr1 (ScaleParameters.delta1_pos K hd hα1).le
  intro χ jj'
  refine ⟨?_, ⟨E.cDepth ^ (n + 1) * Mraw S n / 2, E.cDepth ^ (n + 1) * Mraw S n / 2, hB1,
    ?_, ?_⟩, ?_, ?_, dat, hdat, hrho, hh, hlinCl, ⟨⟨Dρ0, hρ0.1⟩, fun i j => ⟨Dh0 i j, (hDh0 i j).1⟩⟩,
    fun g hg D hD => (hloop (n - 8) le_rfl).2.2.2 g hg D hD, (hloop (n - 8) le_rfl).2.1⟩
  · intro x
    have := (abs_le.mp (hB1 x)).1
    show 0 < (run.upd n ω).rho x / (run.state n ω).fields.rho x
    linarith only [this, hBc, hcE, hcpos]
  · filter_upwards [hB2] with x hx hxV
    refine hx fun hx4 => hxV ?_
    exact subset_closure (hinc'.2.2.2 hx4)
  · rw [Mg_eq]
    calc E.cDepth ^ (n + 1) * Mraw S n / 2 + E.cDepth ^ (n + 1) * Mraw S n / 2
        = E.cDepth ^ (n + 1) * (1 * Mraw S n) := by ring
      _ ≤ E.cDepth ^ (n + 1) * (S.r n ^ K.delta1 α * Mraw S n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrδ hM0)
          (pow_nonneg (zero_le_one.trans E.one_le_cDepth) _)
  · filter_upwards [hB3] with x hx hx4 using (hx hx4).1
  · filter_upwards [hB3] with x hx hx4 using (hx hx4).2

/-- **`update_a`, the bound clauses** (Section 4, Section 11): the last conjunct of the statement `update_a`
(`W^{1,2d}_loc`, skewness, `χ > 0`, `‖χ - 1‖_∞ + ‖1_{V_ext} 𝕛'‖_∞ ≤ Λ_n M_g`, and the two almost-everywhere
clauses off `𝒲_4`), for every run; `e.upd.linbd` and the regularity of the linear pair are proved. -/
theorem update_a_bounds (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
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
          OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)) := by
  intro κ
  refine BAt.mono (linreg_update_core hd (linbd_of_run hd) (linreg_of_run hd) κ) ?_
  intro K E α S η h Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit run n hrun hIH
    hupd ω hω χ jj'
  have h6 := h Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun (hIH n le_rfl)
    hupd ω hω
  obtain ⟨hχ, hAB, h4, h5, dat, hdat, hrho, hh, -, -, -, hsk⟩ := h6
  have hrel := hupd ω hω
  obtain ⟨hw1, hw2⟩ := UpdateRel.isW1pLocWithGrad hrel
  have hcont : Continuous (run.upd n ω).h := hrel.1.2.1
  refine ⟨hw1, hw2, ?_, hχ, hAB, h4, h5⟩
  have hae : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ {x | IsSkew ((run.upd n ω).h x)} := by
    filter_upwards [hh, hsk] with x hx hs
    show IsSkew ((run.upd n ω).h x)
    rw [hx]
    exact hs
  have hcl : IsClosed {x : PDE.Vec d | IsSkew ((run.upd n ω).h x)} := by
    unfold IsSkew
    exact isClosed_eq hcont.matrix_transpose hcont.neg
  exact nl_forall_of_ae_closed hcl hae

end IsotropicDrift.Construction

end
