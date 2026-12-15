/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateBoundsA.Main
public import IsotropicDrift.Proofs.UpdateNonlinear.Loop
public import IsotropicDrift.Proofs.UpdateNonlinear.LinSkew
public import IsotropicDrift.Proofs.UpdateNonlinear.PrefixNl
import IsotropicDrift.Proofs.UpdateBoundsA.Setup
import IsotropicDrift.Proofs.UpdateBoundsA.Geometry
import IsotropicDrift.Proofs.UpdateBoundsA.Inclusions
import IsotropicDrift.Foundations.PatchCore.ScalarValues
import IsotropicDrift.Proofs.PatchAFinal.Main
import IsotropicDrift.Proofs.PatchBForall.Main
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis

/-!
# `update_a`: the four bound clauses of Step 2 from `e.upd.linbd` (Section 11)

`update_a_bounds_of_linbd`: the four bound clauses of the statement `update_a` (positivity of `χ`, `‖χ - 1‖_∞ +
‖1_{V_ext} 𝕛'‖_∞ ≤ Λ_n M_g`, the two clauses off `𝒲₄`, the last two almost everywhere) from the bounds of
the linear pair `e.upd.linbd` (as in `update_a_bounds_of_hole_facts`) and from the `W^{1,2d}_loc`
regularity of the linear pair (Section 11, CZ), which is a hypothesis here
(`h_linreg`). The generation loop is closed by `Loop.nl_loop`: `l.patch`(a) and `l.patch`(b)
(`patch_a_strong`, `patch_b_forall`) are applied at every passing hole.
`update_clauses_of_linbd` records the by-products for `update_b_of_data` (`UpdateGauge`):
`LinPatchClauses`, `UpdResLinReg` and `NlPatchClauses` at every generation.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem BAt.patchA_used (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 1 ≤ C ∧ BAt d fun K E α S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
        PatchAUsed (⟨K, E, α, S, η, Lam⟩ : ConstructionParams d) kit C := by
  obtain ⟨C₁, hC₁, hA₀⟩ := patch_a_strong hd κ
  refine ⟨C₁, hC₁, BAt.mono (hA₀ C₁ le_rfl) ?_⟩
  intro K E α S η h Lam h1 h2 kit hk
  have hA := h Lam h1 h2 kit hk
  dsimp only at hA
  intro n H hH D tr hD htr a ρ Dρ h' Dh hPH F v Dv ξ hPD out hpo
  obtain ⟨-, hmain⟩ := hA n H hH D tr hD htr a ρ Dρ h' Dh hPH
  obtain ⟨-, hout⟩ := hmain _ _ _ _ hPD
  obtain ⟨-, dF, DdF, Dw, P₀, DP, hdF, -, hw3, -, h5, -, -, h8, h9, h10, h11, h12, h13, h14, -, -⟩ :=
    hout out hpo
  exact ⟨dF, DdF, Dw, DP, hdF, hw3, h5, h8, h9, h10, h11, h12, h13, h14⟩

theorem BAt.patchB_used (hd : 3 ≤ d) (κ : KitConstants d) :
    ∃ C : ℝ, 1 ≤ C ∧ BAt d fun K E α S η => ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
      ∀ kit : Kit d, KitSpec κ ⟨K, E, α, S, η, Lam⟩ kit →
        PatchBUsed (⟨K, E, α, S, η, Lam⟩ : ConstructionParams d) kit C := by
  obtain ⟨C, hC, hB₀⟩ := patch_b_forall hd κ
  refine ⟨C, hC, BAt.mono hB₀ ?_⟩
  intro K E α S η h Lam h1 h2 kit hk
  have hB := h Lam h1 h2 kit hk
  dsimp only at hB
  intro n H hH D tr hD htr a ρ Dρ h' Dh hPH vv hvv hκ u Du hdir
  obtain ⟨-, -, hmain⟩ := hB n H hH D tr hD htr a ρ Dρ h' Dh hPH vv hvv hκ
  obtain ⟨-, -, hnorm, hout⟩ := hmain u Du hdir
  refine ⟨hnorm, fun out hpo => ?_⟩
  obtain ⟨-, hw, -, hP⟩ := hout out hpo
  exact ⟨hw, hP⟩

/-- **`update_a`, the bound clauses of Step 2** (Section 11) from `e.upd.linbd` (Section 11) and the
`W^{1,2d}_loc` regularity of the linear pair (Section 11), with the generation loop closed
(`Loop.nl_loop`): the four bound clauses of `p.update`(a), the last two almost everywhere. -/
private theorem update_a_core (hd : 3 ≤ d)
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
          ∀ g < n - 8, ∀ D ∈ nlPG p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
            (run.state n ω) ω g, NlPatchClauses p kit dat n (run.state n ω) ω g D := by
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
    fun g hg D hD => (hloop (n - 8) le_rfl).2.2.2 g hg D hD⟩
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

/-- **`update_a`, the bound clauses of Step 2** (Section 11) from `e.upd.linbd` (Section 11) and the
`W^{1,2d}_loc` regularity of the linear pair (Section 11), with the generation loop closed: the four
bound clauses of `p.update`(a), the last two almost everywhere. -/
theorem update_a_bounds_of_linbd (hd : 3 ≤ d)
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
          OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)) := by
  intro κ
  refine BAt.mono (update_a_core hd h_linbd h_linreg κ) ?_
  intro K E α S η h Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit run n hrun hIH
    hupd ω hω χ jj'
  have h6 := h Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hIH hupd ω hω
  exact ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1⟩

/-- **The clauses of `l.patch` at every generation** (Section 11), for `update_b_of_data`
(`UpdateGauge`): for every run and realization the update data of `UpdateRel` is such that `l.patch`(a)
holds in the form `LinPatchClauses` at the selected holes and `NlPatchClauses` at the passing holes of
every generation, and the linear pair is `H¹_loc` (`UpdResLinReg`). -/
theorem update_clauses_of_linbd (hd : 3 ≤ d)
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
        ∃ dat : UpdateData d,
          IsUpdateData p kit dat n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω ∧
          (run.upd n ω).rho =ᵐ[volume] dat.rhoSeq (n - 8) ∧
          (run.upd n ω).h =ᵐ[volume] dat.hSeq (n - 8) ∧
          LinPatchClauses p kit dat n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω ∧
          UpdResLinReg p kit dat n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω ∧
          ∀ g < n - 8, ∀ D ∈ nlPG p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
            (run.state n ω) ω g, NlPatchClauses p kit dat n (run.state n ω) ω g D := by
  intro κ
  refine BAt.mono (update_a_core hd h_linbd h_linreg κ) ?_
  intro K E α S η h Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit run n hrun hIH
    hupd ω hω
  exact (h Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hIH hupd ω hω).2.2.2.2

end IsotropicDrift.Construction

end
