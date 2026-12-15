/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.Main
import IsotropicDrift.Proofs.UpdateBoundsA.Setup
import IsotropicDrift.Proofs.UpdateBoundsA.Geometry
import IsotropicDrift.Proofs.UpdateBoundsA.Inclusions
import IsotropicDrift.Foundations.PatchCore.ScalarValues
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis

/-!
# `PatchHyp` at the passing holes of an arbitrary solution of `IsUpdateData` (Section 11)

`update_passing_patch_of_linbd`: for every run, realization and *every* solution `dat` of
`IsUpdateData` whose intermediate pairs `(ρ_k, h_k)`, `k ≤ n - 8`, are continuous, the hypotheses of
`l.patch` hold at every passing hole of generation `n - k`, `k < n - 8`, for the pair `(ρ_k, h_k)`.
It is the generation loop `Loop.nl_loop` run for the given `dat` (not for the datum of `updateStepRel`),
from `e.upd.linbd` and the `W^{1,2d}_loc` regularity of the linear pair `h_linreg` (both as in
`update_a_bounds_of_linbd`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **`PatchHyp` at the passing holes** of every solution of `IsUpdateData` (Section 11). -/
theorem update_passing_patch_of_linbd (hd : 3 ≤ d)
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
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ dat : UpdateData d,
        IsUpdateData p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
        (∀ k ≤ n - 8, Continuous (dat.rhoSeq k) ∧ Continuous (dat.hSeq k)) →
        ∀ k < n - 8, ∀ D : Hole d,
          IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
            (run.state n ω) ω D →
          holeGen p (run.state n ω).labels D = n - k →
          ∃ C : ℝ, 1 ≤ C ∧ ∃ (Dρ : PDE.Vec d → PDE.Vec d)
            (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
            PatchHyp p C n (run.state n ω).labels 2 D ω.a (dat.rhoSeq k) Dρ (dat.hSeq k) Dh := by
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
    hrun hIH' hupd ω hω dat hdat hcont k hk D hDpass hDgen
  have hIH : InductionHypothesis _ kit P _ run n := hIH' n le_rfl
  have hlin := hlin Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hIH ω hω
  have hreg := hreg Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hIH ω hω
  have hpa := hpa Lam hLam hLamη kit hkit
  have hpb := hpb Lam hLam hLamη kit hkit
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
  -- the invariant at `k`
  obtain ⟨⟨Dρ, Dh, hρw, hhw⟩, hsk, hF, -⟩ := hloop k hk.le
  obtain ⟨hcρ, hch⟩ := hcont k hk.le
  have hQ1 := hS.q1_raw hk hF
  have hrep := hstate.1
  have hge : ∀ x, 1 / 2 * (run.state n ω).fields.rho x ≤ dat.rhoSeq k x := by
    have hcl : IsClosed {x : PDE.Vec d | 1 / 2 * (run.state n ω).fields.rho x ≤ dat.rhoSeq k x} :=
      isClosed_le (continuous_const.mul hrep) hcρ
    exact nl_forall_of_ae_closed hcl (hQ1.mono fun x hx => hx.1)
  have hskewk : ∀ x, IsSkew (dat.hSeq k x) := by
    have hcl : IsClosed {x : PDE.Vec d | IsSkew (dat.hSeq k x)} := by
      unfold IsSkew
      exact isClosed_eq hch.matrix_transpose hch.neg
    exact nl_forall_of_ae_closed hcl hsk
  have hD : D ∈ passSet p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
      (run.state n ω) ω k := ⟨hDpass, hDgen⟩
  have hQ2 := hS.q2_raw hk hF hD
  exact ⟨Cb, hCb, Dρ, Dh, patchHyp_at_pass hS hGe hω hLam hΛ hD hCb hcρ hch hge hskewk hρw hhw hQ2⟩

end IsotropicDrift.Construction

end
