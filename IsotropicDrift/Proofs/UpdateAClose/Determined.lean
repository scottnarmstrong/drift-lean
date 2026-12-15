/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Realization
import IsotropicDrift.Proofs.UpdateAClose.OutputLocal
import IsotropicDrift.Proofs.UpdateAClose.AgreeBelow
import IsotropicDrift.Proofs.UpdateSubstepLocal.Enlargement
import IsotropicDrift.Foundations.Blackwell.Consequences
import IsotropicDrift.Foundations.Blackwell.Coordinates
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# Determinacy of the update output and (Loc) on a run up to stage `n` (Section 11)

`update_output_determined` and `update_isLocalFieldPair_of_measurable` for
`IsRunUpTo p kit P X run n` and `updateStepRel` of step `n` on the realization space, in place of
`IsRunUpTo p kit P X run (n + 1)`. They duplicate those two theorems.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem aclose_scale_mono (p : ConstructionParams d) :
    (∀ n, ∀ k ≤ n, p.S.m k ≤ p.S.m n) ∧ (∀ n, ∀ k ≤ n, p.S.r k ≤ p.S.r n) ∧
      ∀ k, 0 < p.S.r k := by
  have hr (n k : ℕ) (hk : k ≤ n) : p.S.r k ≤ p.S.r n := hierarchy_radius_mono p.S hk
  refine ⟨fun n k hk => ?_, hr, fun k => hierarchy_radius_pos p.S k⟩
  have h := hr n k hk
  unfold ScaleParameters.r at h
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp h

/-- **The output of the update is determined by `ω_{m_{n+1}}` within `9 r_{n+1}`**
(Section 11): realizations which agree a.e. through level `m_{n+1}` on the
`9 r_{n+1}`-neighbourhood of the open bounded set `U` have the same updated pair on `U`. -/
theorem aclose_output_determined (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      (∀ ω₀ : Realization d, InRealizationSpace p.Lam ω₀ → ∀ dat : UpdateData d,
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
              (fun x => dat.rhoSeq g x • deltaB p n ω₀ x)).toReal < 1 / 2) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      ∀ ω ω' : RealSpace d p.Lam,
        ω.1.a =ᵐ[volume.restrict (thicken (9 * p.S.r (n + 1)) U)] ω'.1.a →
        (∀ k ≤ p.S.m (n + 1),
          ω.1.b k =ᵐ[volume.restrict (thicken (9 * p.S.r (n + 1)) U)] ω'.1.b k) →
        EqOn (run.upd n ω.1).rho (run.upd n ω'.1).rho U ∧
          EqOn (run.upd n ω.1).h (run.upd n ω'.1).h U ∧
          localIntegrals U (run.upd n ω.1).values =
            localIntegrals U (run.upd n ω'.1).values := by
  refine ((forConstructionsK_subLocScales hd).and (aclose_output_local_margin hd)).mono ?_
  rintro p kit Ω _ P X ⟨⟨-, -, κ, F⟩, h⟩ run n hRun hInd hupd h_pass U hU hUb ω ω' ha hb
  obtain ⟨hm, hr, hr0⟩ := aclose_scale_mono p
  have hH := ((hInd n le_rfl).h2 ω.1 ω.2).1
  have htot := F.total_reach_le hH
  have h30 : 0 ≤ 30 * p.S.r n := mul_nonneg (by norm_num) (hr0 n).le
  have hR0 : 0 ≤ 9 * p.S.r (n + 1) - 30 * p.S.r n := by
    have h1 := subLocReach_nonneg p n (nSub d)
    have h2 := subLocMaskReach_nonneg p n
    unfold subLocMaskReach at h2
    linarith only [htot, h1, h2, hr0 n]
  set V := thicken (9 * p.S.r (n + 1) - 30 * p.S.r n) U with hVdef
  have hV : IsOpen V := subLoc_isOpen_thicken _ hU
  have hsub : thicken (30 * p.S.r n) V ⊆ thicken (9 * p.S.r (n + 1)) U :=
    (subLoc_thicken_thicken h30 hR0 U).trans
      (subLoc_thicken_mono (by linarith only []) Subset.rfl)
  have hagree : SubLocRealAgree (p.S.m (n + 1)) (thicken (9 * p.S.r (n + 1)) U) ω.1 ω'.1 :=
    ⟨ha, hb⟩
  have hAB := aclose_agreeBelow_of_realAgree hRun hInd (ω := ω) (ω' := ω') hV
    (subLoc_isBounded_thicken _ hUb) (hm n) (hr n) hr0
    (hagree.mono hsub (hm (n + 1) n (Nat.le_succ n)))
  have hbV : ∀ᵐ x ∂(volume.restrict V),
      ω.1.b (p.S.m (n + 1)) x = ω'.1.b (p.S.m (n + 1)) x :=
    ae_restrict_of_ae_restrict_of_subset ((subLoc_subset_thicken _ _).trans hsub)
      (hb _ le_rfl)
  obtain ⟨-, -, hρ, hhh⟩ := h run n hRun hInd hupd h_pass ω.1 ω'.1 ω.2 ω'.2 U hU hAB hbV
  refine ⟨hρ, hhh, localIntegrals_congr_of_ae
    ((ae_restrict_iff' hU.measurableSet).mpr (Eventually.of_forall fun x hx => ?_))⟩
  funext o
  unfold FieldPair.values
  cases o with
  | none => exact hρ hx
  | some ij => exact congrFun (congrFun (hhh hx) ij.1) ij.2

/-- **(Loc) for the update with reach `9 r_{n+1}`** (Section 11, first clause of
`p.update`(a)), from the global measurability of the local integrals of the output. -/
theorem aclose_isLocalFieldPair_of_measurable (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      (∀ ω₀ : Realization d, InRealizationSpace p.Lam ω₀ → ∀ dat : UpdateData d,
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
              (fun x => dat.rhoSeq g x • deltaB p n ω₀ x)).toReal < 1 / 2) →
      (∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          (fun ω : RealSpace d p.Lam => localIntegrals U (run.upd n ω.1).values)) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) := by
  refine (aclose_output_determined hd).mono ?_
  intro p kit Ω _ P X h run n hRun hInd hupd h_pass hmeas
  exact isLocalFieldPair_of_determined hmeas fun U hU hUb ω ω' ha hb =>
    (h run n hRun hInd hupd h_pass U hU hUb ω ω' ha hb).2.2

end IsotropicDrift.Construction

end
