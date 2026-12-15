/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Proofs.UpdateBoundsA.Det
public import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
import IsotropicDrift.Proofs.UpdateBoundsA.Setup
import IsotropicDrift.Proofs.UpdateBoundsA.Geometry
import IsotropicDrift.Proofs.UpdateBoundsA.Inclusions
import IsotropicDrift.Foundations.PatchCore.ScalarValues

/-!
# `update_a`: the bounds of Step 2 (Section 11), from the facts of Lemma `l.patch`(b)

See `update_a_bounds_of_hole_facts`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

theorem BAt.eta : BAt d fun K _ _ _ η => 0 < η ∧ η < K.c0 := by
  unfold BAt EventuallyDim EventuallyScales
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  intro K _ _ _ _ _ E _ _ _ α _ _
  refine Eventually.of_forall fun m => ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds K.c0_pos)] with η h1 h2
  intro S _
  exact ⟨h1, h2⟩

theorem BAt.alpha : BAt d fun _ _ α _ _ => 1 < α ∧ α ≤ d / 2 := by
  unfold BAt EventuallyDim EventuallyScales
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  refine Eventually.of_forall fun _ => ?_
  intro K _ _ _ _ _ E _ _ _ α hα hαd
  exact Eventually.of_forall fun m => Eventually.of_forall fun η S _ => ⟨hα, hαd⟩

/-- **`update_a`, the bound clauses of Step 2** (Section 11), from the facts of Lemma `l.patch`(b)
at the passing holes (`h_step`: the content of `l.patch`(b) once its premises `Q1`, `Q2` of "Passing
holes" are checked), the closeness of the linear pair (`h_linbd`: `e.upd.linbd`, Section 11), and
the regularity of `ℝ^d ∖ 𝒲₄` (`h_W4`, needed only for the pointwise form `∀ x ∉ 𝒲₄`). -/
theorem update_a_bounds_of_hole_facts (hd : 3 ≤ d)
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
    (h_step : ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
      IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ dat : UpdateData d,
        IsUpdateData p kit dat n (run.sigma n)
          ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
        ∀ g < n - 8, ∀ D ∈ passSet p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
          (run.state n ω) ω g,
          Q1 dat (run.state n ω) g D → Q2 p dat n (run.state n ω) ω g D →
          HoleFacts p dat n (run.state n ω) (p.S.r n ^ (-p.K.tau p.α) * Mraw p.S n) g D)
    (h_W4 : ForHierarchyScales d fun K α S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ (E : ExtraConstants d) (η Lam : ℝ),
        let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
        ∀ x, x ∉ dilatedSet p n H 4 → ∀ ε : ℝ, 0 < ε →
          0 < volume (eBall x ε ∩ (dilatedSet p n H 4)ᶜ)) :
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
        (∀ x, x ∉ dilatedSet p n (run.state n ω).labels 4 →
          |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤
              p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
            OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
              (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
                |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
        (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ dilatedSet p n (run.state n ω).labels 4 →
          OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)) := by
  intro κ
  have hlin : BAt d _ := h_linbd κ
  have hstep : BAt d _ := h_step κ
  have hgeo := BAt.of_hierarchy (updateBoundsA_holes_countable hd)
  have hdisj := BAt.of_hierarchy (holes_same_gen_balls_disjoint hd)
  have hearl := BAt.of_hierarchy (hole_earlier_misses_ball hd)
  have hinc := BAt.of_hierarchy (dilated_inclusions hd)
  have hscal := BAt.of_hierarchy (Foundations.PatchCore.patch_out_scalar_geometry hd)
  have hW4 := BAt.of_hierarchy h_W4
  have hnum := BAt.numeric hd
  have heta := (BAt.eta (d := d)).and BAt.alpha
  refine BAt.mono ((((((((hlin.and hstep).and hgeo).and hdisj).and hearl).and hinc).and
    hscal).and hW4).and (hnum.and heta)) ?_
  intro K E α S η ⟨⟨⟨⟨⟨⟨⟨⟨hlin, hstep⟩, hgeo⟩, hdisj⟩, hearl⟩, hinc⟩, hscal⟩, hW4⟩, hnum, ⟨heta, hα1, hαd⟩⟩
    Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit run n hrun hIH hupd ω hω
  have hlin := hlin Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hIH ω hω
  have hstep := hstep Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hIH ω hω
  obtain ⟨hrep, dat, hdat, -, hrho, hh, -⟩ := hupd ω hω
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hΛ : Lam ≤ 1 + K.c0 := hLamη.trans (by linarith only [heta.2])
  have hH := (hIH.h2 ω hω).1
  obtain ⟨-, -, hρ, -, hH3⟩ := hIH.h3 ω hω
  have hstate := hrun.state_representative n le_rfl ω
  have hinc' := hinc n _ hH E η Lam
  have hS := nlSetup_of_context hd (p := p) (kit := kit) (dat := dat) (n := n)
    (σ := run.sigma n) (Pm := (RepairCtx.ofRun p (good p kit run) run ω).mask n)
    (st := run.state n ω) (ω := ω) (hnum n) hω hLam hΛ hρ hH3 hdat (hlin dat hdat)
    (hgeo n _ hH) (hdisj n _ hH) (hearl n _ hH) hinc'.1 hinc'.2.1 hinc'.2.2.1
    (fun tr D hD c F v Dv ξ out hout =>
      ((hscal E η Lam n _ hH D hD kit tr c F v Dv ξ out hout).choose_spec.choose_spec.2.2.2))
  obtain ⟨hB1, hB2, hB3⟩ := hS.bounds_det (hstep dat hdat) hrho hh hrep.1 hstate.1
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
    ?_, ?_⟩, ?_, ?_⟩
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
  · have hcl : IsClosed {x : PDE.Vec d |
        |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
        OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
          (K.cEff * 2 ^ (-((n : ℝ) + 4)) - |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)} := by
      refine IsClosed.inter (isClosed_le (hrep.1.sub hstate.1).abs continuous_const) ?_
      exact isClosed_opNormLe (hrep.2.1.sub hstate.2.1)
        (continuous_const.sub (hrep.1.sub hstate.1).abs)
    have := forall_on_of_ae_closed (S := (dilatedSet p n (run.state n ω).labels 4)ᶜ) hcl
      (by filter_upwards [hB3] with x hx hx4 using (hx hx4).1)
      (fun x hx ε hε => hW4 n _ hH E η Lam x hx ε hε)
    exact fun x hx => this x hx
  · filter_upwards [hB3] with x hx hx4 using (hx hx4).2

end IsotropicDrift.Construction

end
