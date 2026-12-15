/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Proofs.UpdateCovariance.Mask
public import IsotropicDrift.Proofs.UpdateCovariance.Data
import IsotropicDrift.Proofs.UpdateBoundsA.Main
import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
import IsotropicDrift.Proofs.Harnack.Standing
import IsotropicDrift.Proofs.UpdateBounds.PatchHypothesis
import IsotropicDrift.Proofs.UpdateLifts.TrialLiftDomain
import IsotropicDrift.Foundations.UpdatePartition.OldRoots
import IsotropicDrift.Foundations.PatchA.Context
import IsotropicDrift.Proofs.UpdateCovariance.State

/-!
# The output of step `n` moves with the realization (Section 11)

The core of the covariance of the update. The relation `UpdateRel` is covariant, so the moved
output of step `n` at `ω` solves step `n` at the moved realization, and the uniqueness of the
update identifies it with `run.upd n` there.

The premises on the moved realization `ω'` are that the realization, the stage-`n` state and the
good events of date `n` move with the motion. The premise on `ω` is that the hypotheses of
`l.patch` hold at the passing holes of every generation of the nonlinear step; it is vacuous for
`n ≤ 8`. At the selected holes of the linear step these hypotheses follow from `𝒮(n)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open IsotropicDrift.UpdateCovariance IsotropicDrift.Foundations.PatchA PDE

variable {d : ℕ}

/-- **The output of step `n` moves with the realization** (Section 11), from the uniqueness of the
update (the statement `update_exists_unique`) and the premises of `l.patch` at the passing holes of
the realization `ω`. -/
theorem update_motion_of_update_unique (hd : 3 ≤ d)
    (h_update_exists_unique :
      ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∃ (upd : FieldPair d) (f : ℕ → PDE.Vec d → PDE.Vec d),
            UpdateRel p kit n (run.sigma n)
              ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd f ∧
            ∀ (upd' : FieldPair d) (f' : ℕ → PDE.Vec d → PDE.Vec d),
              UpdateRel p kit n (run.sigma n)
                ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω upd' f' →
              upd'.rho = upd.rho ∧ upd'.h = upd.h ∧
              upd'.drho =ᵐ[volume] upd.drho ∧
              (∀ i j, upd'.dh i j =ᵐ[volume] upd.dh i j) ∧
              ∀ ν ≤ nSub d, f' ν =ᵐ[volume] f ν) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
      ∀ (g : UpdCovMotion d) (ω ω' : Realization d),
        InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
        (∀ y, ω'.a (g.T y) = g.O * ω.a y * g.O.transpose) →
        (∀ m y, ω'.b m (g.T y) = matVecMul g.O (ω.b m y)) →
        (run.state n ω').labels = g.lab '' (run.state n ω).labels →
        (∀ y, (run.state n ω').fields.rho (g.T y) = (run.state n ω).fields.rho y) →
        (∀ y, (run.state n ω').fields.h (g.T y) =
          g.O * (run.state n ω).fields.h y * g.O.transpose) →
        (run.state n ω').pending = g.pentry '' (run.state n ω).pending →
        (∀ w, good p kit run n (g.lat w) ω' ↔ good p kit run n w ω) →
        (∀ dat : UpdateData d,
          IsUpdateData p kit dat n (run.sigma n)
            ((RepairCtx.ofRun p (good p kit run) run ω).mask n) (run.state n ω) ω →
          (∀ k ≤ n - 8, Continuous (dat.rhoSeq k) ∧ Continuous (dat.hSeq k)) →
          ∀ k < n - 8, ∀ D : Hole d,
            IsPassingHole p n ((RepairCtx.ofRun p (good p kit run) run ω).mask n)
              (run.state n ω) ω D →
            holeGen p (run.state n ω).labels D = n - k →
            ∃ C : ℝ, 1 ≤ C ∧ ∃ (Dρ : PDE.Vec d → PDE.Vec d)
              (Dh : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
              PatchHyp p C n (run.state n ω).labels 2 D ω.a (dat.rhoSeq k) Dρ (dat.hSeq k) Dh) →
        (run.upd n ω').rho = actScalar g.O g.z (run.upd n ω).rho ∧
          (run.upd n ω').h = actMat g.O g.z (run.upd n ω).h := by
  intro κ
  have h1 : BAt d _ := h_update_exists_unique κ
  have h3 := BAt.of_hierarchy (harnack_kit_standing hd κ)
  have h4 := BAt.of_hierarchy (trial_lift_domain hd)
  have h5 := BAt.of_hierarchy (patch_ctx hd κ)
  have h6 := BAt.of_hierarchy (patch_geom hd κ)
  have h7 := BAt.of_hierarchy (annIndex_finite hd)
  have heta := (BAt.eta (d := d)).and BAt.alpha
  refine BAt.mono ((((((h1.and h3).and h4).and h5).and h6).and h7).and heta) ?_
  intro K E α S η ⟨⟨⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, ⟨hη, _⟩⟩ Lam hLam hLamη Ω _ P _ a bs
    henv hstat hell hscale hsym kit hkit run n hrun hIH hupd g ω ω' hω hω' ha hb hlabels hrho
    hh hpend hgood hpass
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hΛ : Lam ≤ 1 + K.c0 := hLamη.trans (by linarith only [hη.2])
  have hI := hIH n le_rfl
  have hH := (hI.h2 ω hω).1
  have hH' := (hI.h2 ω' hω').1
  have hn : ∀ β ∈ (run.state n ω).labels, β.generation ≤ n := fun β hβ =>
    (hH.1.1 β hβ).2.2
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hI.h3 ω hω
  have hF := hrun.state_representative n le_rfl ω
  have hF' := hrun.state_representative n le_rfl ω'
  have hM : g.Moved (run.state n ω) (run.state n ω') ω ω' := ⟨ha, hb, hlabels, hrho, hh⟩
  have hres := g.residual_move (by omega : 1 ≤ d) hM hF hF' (p.S.m n)
  set c := RepairCtx.ofRun p (good p kit run) run ω with hc
  set c' := RepairCtx.ofRun p (good p kit run) run ω' with hc'
  have hbRad : ∀ k, 0 < c.bRad k := fun k => by
    change 0 < 66 * Real.sqrt d * S.r k
    have h0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hr : 0 < S.r k := by
      unfold ScaleParameters.r
      positivity
    exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr h0)) hr
  have hchar (ω₀ : Realization d) (hω₀ : InRealizationSpace p.Lam ω₀) :
      (n = 0 ∧ (run.state n ω₀).pending = ∅) ∨
        ∃ m, n = m + 1 ∧ (run.state n ω₀).pending =
          (RepairCtx.ofRun p (good p kit run) run ω₀).pendingNext m := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · refine Or.inl ⟨h0, ?_⟩
      rw [h0, hrun.state_zero]
      rfl
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      refine Or.inr ⟨m, hm, ?_⟩
      have h := (hrun.step m (by omega) ω₀ hω₀).2.2.1
      rwa [← Nat.succ_eq_add_one, ← hm] at h
  have hMD : g.MovedDate n c c' := ⟨rfl, hgood, hlabels, hpend, hrho, hn⟩
  have hmask : c'.mask n = g.T '' c.mask n :=
    g.mask_move hMD (hchar ω hω) (hchar ω' hω') hbRad
  have hopen : IsOpen (c.mask n) := updCov_isOpen_mask c n fun D hD =>
    (h6 E η Lam n _ hH D hD 0 (Or.inl rfl)).isOpen_hole D hD
  have hG : ∀ D ∈ holes p (run.state n ω).labels, ∀ tr : ℕ, (tr = 0 ∨ tr = 2) →
      PatchGeom κ p n (g.lab '' (run.state n ω).labels) tr (g.hole D) := fun D hD tr htr =>
    h6 E η Lam n _ (hlabels ▸ hH') (g.hole D) ((g.hole_mem_holes hn).mpr hD) tr htr
  have hfix := oldBalls_isFixedObstacleBalls p n (run.state n ω) hH
  have hcount : ∀ (s : ℝ) (z : Fin d → ℤ), (annIndex p (run.state n ω) s z).Countable :=
    fun s z => (h7 n _ hH p s z).countable
  have hΦ : ∀ x y : Vec d, vecEuclideanNorm x = vecEuclideanNorm y →
      kit.mollifier x = kit.mollifier y := by
    rw [hkit.2.2.2.2.2.2.2.1]
    exact κ.mollifier_spec.2.1
  have hmoved := g.updateRel_move hM hn (c.mask n) hres (run.sigma n) (kit := kit) (κ := κ)
    hkit.1 (h3 E η Lam) hfix hcount hΦ hG (fun dat hdat hcont => by
      refine ⟨?_, ?_, ?_⟩
      · intro ν hν z i hi
        obtain ⟨-, hfLp, hdlam, -, hsub, -⟩ := hdat
        have h := h4 E η Lam dat n (run.sigma n) (c.mask n) (run.state n ω) ω ν z hH hω hLam
          hI.h3_sigma hopen.measurableSet hF hρ hskew hdlam (hfLp ν hν.le)
          ((hsub ν hν).1 z).1 ((hsub ν hν).1 z).2 i hi
        exact ⟨h.1, h.2.1⟩
      · intro D hD
        have hDH : D ∈ holes p (run.state n ω).labels := hD.1
        have G := h6 E η Lam n _ hH D hDH 0 (Or.inl rfl)
        have hp := patchHyp_of_state hd (p := p) (C := 1) le_rfl hω hLam hΛ hF hρ hskew hH3
          (G.isOpen_hole D hDH) (G.radius_pos D hDH) (fun x hx => (hD.2.2.2 x hx).1)
        exact h5 E η Lam 1 le_rfl n _ hH D hDH 0 (Or.inl rfl) kit hkit _ _ _ _ _ hp
      · intro k hk D hD hgen
        obtain ⟨C, hC, Dρ, Dh, hp⟩ := hpass dat hdat hcont k hk D hD hgen
        exact h5 E η Lam C hC n _ hH D hD.1.1 2 (Or.inr rfl) kit hkit _ _ Dρ _ Dh hp)
    (hupd ω hω)
  rw [← hmask] at hmoved
  obtain ⟨u, f, -, huniq⟩ :=
    h1 Lam hLam hLamη Ω P a bs henv hstat hell hscale hsym kit hkit run n hrun hI ω' hω'
  have e1 := huniq _ _ (hupd ω' hω')
  have e2 := huniq _ _ hmoved
  exact ⟨e1.1.trans e2.1.symm, e1.2.1.trans e2.2.1.symm⟩

end IsotropicDrift.Construction

end
