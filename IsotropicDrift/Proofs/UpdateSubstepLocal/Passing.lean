/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateNonlinear.Main
public import IsotropicDrift.Proofs.UpdateSubstepLocal.Scales
import IsotropicDrift.Proofs.UpdateNonlinear.PassNumeric
import IsotropicDrift.Proofs.UpdateNonlinear.PassConv
import IsotropicDrift.Proofs.UpdateNonlinear.PassFacts
import IsotropicDrift.Proofs.UpdateNonlinear.Loop
import IsotropicDrift.Proofs.UpdateNonlinear.LinSkew
import IsotropicDrift.Proofs.UpdateBoundsA.Main
import IsotropicDrift.Proofs.UpdateBoundsA.Setup
import IsotropicDrift.Proofs.UpdateBoundsA.Pointwise
import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
import IsotropicDrift.Proofs.UpdateBoundsA.Geometry
import IsotropicDrift.Proofs.UpdateBoundsA.Inclusions
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Foundations.PatchCore.ScalarValues

/-!
# "Passing holes" (Section 11): the premises of `l.patch`(b) read by the locality

`subLoc_passing_premises`: at every passing hole of every generation of the nonlinear step the
hypotheses of `l.patch` and the smallness `κ_D < 1/2` hold. This is the generation loop of
`UpdateNonlinear` (`nl_loop`), from the same two inputs as `update_clauses_of_linbd`:
`e.upd.linbd` (`h_linbd`) and the `W^{1,2d}_loc` regularity of the linear pair (`h_linreg`),
both written out.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **The premises of `l.patch`(b) at the passing holes** (Section 11). -/
theorem subLoc_passing_premises (hd : 3 ≤ d)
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
      ∀ ω₀ : Realization d, InRealizationSpace p.Lam ω₀ → ∀ dat : UpdateData d,
        IsUpdateData p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω₀).mask n) (run.state n ω₀) ω₀ →
        (∀ k ≤ n - 8, Continuous (dat.rhoSeq k) ∧ Continuous (dat.hSeq k)) →
        ∀ g < n - 8, ∀ D : Hole d,
          IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω₀).mask n)
            (run.state n ω₀) ω₀ D →
          holeGen p (run.state n ω₀).labels D = n - g →
          (∀ C : ℝ, 1 ≤ C → ∃ (Dρ : PDE.Vec d → PDE.Vec d)
              (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
            PatchHyp p C n (run.state n ω₀).labels 2 D ω₀.a (dat.rhoSeq g) Dρ
              (dat.hSeq g) Dh) ∧
          p.E.cDepth * p.S.r n ^ (2 * p.K.delta1 p.α) * D.rootRadius ^ (1 / 2 : ℝ) *
            (vecLpNorm (2 * d : ℕ) D.carrier
              (fun x => dat.rhoSeq g x • deltaB p n ω₀ x)).toReal < 1 / 2 := by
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
    hpn, hnum, ⟨heta, hα1, hαd⟩⟩ Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit
    run n hrun hIH ω hω dat hdat hcont g hg D hD hgen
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
      (run.state n ω) ω, ∃ (Dρ : PDE.Vec d → PDE.Vec d)
      (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
      PatchHyp p Ca n (run.state n ω).labels 0 D ω.a (run.state n ω).fields.rho Dρ
        (run.state n ω).fields.h Dh := by
    intro D hD
    obtain ⟨hDo, -, hR, -⟩ := hGe.hole D hD.1
    exact ⟨_, _, patchHyp_of_state hd hCa hω hLam hΛ hstate hρ hskew hH3 hDo hR
      (fun x hx => (hD.2.2.2 x hx).1)⟩
  obtain ⟨-, hlinSkew⟩ := linClauses_of_used hpa hH hdat hPHlin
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
  have h0 : NlLoopInv p kit dat n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
      (run.state n ω) ω (S.r n ^ (-K.tau α) * Mraw S n) 0 :=
    ⟨⟨Dρ0, Dh0, hρ0', hhh⟩, hsk0, fun g' hg' => absurd hg' (Nat.not_lt_zero _),
      fun g' hg' => absurd hg' (Nat.not_lt_zero _)⟩
  have hloop := nl_loop hd hS hGe hH hω hLam hΛ hdat hstate hcont hpa hCa hpb hCb E.one_le_cDepth
    (hpn n).1 (hpn n).2 h0
  obtain ⟨⟨Dρ, Dh, hρw, hhw⟩, hsk, hF, -⟩ := hloop g (by omega)
  obtain ⟨hcρ, hch⟩ := hcont g (by omega)
  have hQ1 := hS.q1_raw hg hF
  have hge : ∀ x, 1 / 2 * (run.state n ω).fields.rho x ≤ dat.rhoSeq g x := by
    have hcl : IsClosed {x : PDE.Vec d |
        1 / 2 * (run.state n ω).fields.rho x ≤ dat.rhoSeq g x} :=
      isClosed_le (continuous_const.mul hstate.1) hcρ
    exact nl_forall_of_ae_closed hcl (hQ1.mono fun x hx => hx.1)
  have hskewg : ∀ x, IsSkew (dat.hSeq g x) := by
    have hcl : IsClosed {x : PDE.Vec d | IsSkew (dat.hSeq g x)} := by
      unfold IsSkew
      exact isClosed_eq hch.matrix_transpose hch.neg
    exact nl_forall_of_ae_closed hcl hsk
  have hDp : D ∈ passSet p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
      (run.state n ω) ω g := ⟨hD, hgen⟩
  have hQ2 := hS.q2_raw hg hF hDp
  refine ⟨fun C hC => ⟨_, _, patchHyp_at_pass hS hGe hω hLam hΛ hDp hC hcρ hch hge hskewg hρw
    hhw hQ2⟩, ?_⟩
  -- the smallness `κ_D < 1/2` from the pass test
  have hd0 : 0 < d := by omega
  obtain ⟨hDo, -, hR, -, hDB1, -⟩ := hGe.hole D (passSet_subset_holes g hDp)
  have hDB : D.carrier ⊆ eBall D.rootCenter (1.8 * D.rootRadius) :=
    hDB1.trans (eBall_mul_mono (by norm_num) (by norm_num))
  have hvm := datum_memLp (p := p) (n := n) hω hR hDo.measurableSet hDB hcρ
  have hvv : ∀ᵐ x ∂(volume.restrict D.carrier : Measure (PDE.Vec d)),
      PDE.vecEuclideanNorm (dat.rhoSeq g x • deltaB p n ω x) ≤
        2 * PDE.vecEuclideanNorm ((run.state n ω).fields.rho x • deltaB p n ω x) := by
    filter_upwards [ae_restrict_of_ae hQ1] with x ⟨h1, h2⟩
    have hρ0 := hρ x
    rw [PDE.vecEuclideanNorm_smul, PDE.vecEuclideanNorm_smul, abs_of_pos hρ0,
      abs_of_nonneg (by linarith only [h1, hρ0]), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (PDE.vecEuclideanNorm_nonneg _)
  obtain ⟨-, hT⟩ := pass_size hd0 hR hDB hD.2 hvm hvv
  have hr : 0 < S.r n := by
    unfold ScaleParameters.r
    positivity
  have hrr : 0 ≤ S.r n ^ (-(1.9 * K.tau α)) := Real.rpow_nonneg hr.le _
  have hε : 0 ≤ S.eps n := by
    unfold ScaleParameters.eps
    positivity
  have hKd : 0 ≤ ((volume (eBall (0 : PDE.Vec d) 1)).toReal) ^ (1 / (2 * (d : ℝ))) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hE : 0 ≤ (2 : ℝ) ^ (Cb * ((n : ℝ) + 10) ^ 2) := by positivity
  obtain ⟨hκ, -, -⟩ := pass_real E.one_le_cDepth hKd hrr hε hT hE (hpn n).1 (hpn n).2
  refine lt_of_eq_of_lt ?_ hκ
  ring

end IsotropicDrift.Construction

end
