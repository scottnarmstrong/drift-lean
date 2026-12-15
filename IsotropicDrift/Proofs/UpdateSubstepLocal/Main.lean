/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.RunInputs
public import IsotropicDrift.Proofs.UpdateSubstepLocal.Output
import IsotropicDrift.Proofs.UpdateMaskLocal.Main
import IsotropicDrift.Proofs.Holes.ComponentTopology
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# Locality of the output of the update on a run (Section 11)

For two realizations of a run with the induction prefix:

* `update_subResid_local`: `f_ν` is determined by the stage data below the update within
  `8.1 Σ_{μ<ν} s_{μ+1} + 1300 √d N_{n+8} r_n`;
* `update_output_local`: the output pair `(ρ'_{n+1}, h'_{n+1})`, and with it the inputs of the
  stage tests (`mask`, `f_ν`, the pair), are determined within `9 r_{n+1}` by the stage data
  below the update and `b_{m_{n+1}}`.

The premises of `l.patch`(b) at the passing holes ("Passing holes", Section 11) are the explicit
hypothesis `h_pass`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

/-- **`f_ν` is local** (Section 11): the residual `f_ν` of substep `ν` on the open set `U` is
determined by the stage data below the update on the
`(8.1 Σ_{μ<ν} s_{μ+1} + 1300 √d N_{n+8} r_n)`-neighbourhood of `U`, without `Δb_n` or the
enlargements. -/
theorem update_subResid_local (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω ω' : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
      ∀ U : Set (PDE.Vec d), IsOpen U → ∀ ν ≤ nSub d,
        (RepairCtx.ofRun p (good p kit run) run ω).AgreeBelow
          (RepairCtx.ofRun p (good p kit run) run ω')
          (thicken (subLocReach p n ν +
            1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n) U) n →
        ∀ᵐ x ∂(volume.restrict U), run.subResid n ω ν x = run.subResid n ω' ν x := by
  refine (forConstructionsK_subLocScales hd).mono ?_
  rintro p kit Ω _ P X ⟨hΛ1, hΛ, κ, F⟩ run n hRun hInd ω ω' hω hω' U hU ν hν hag
  obtain ⟨-, dat, hdat, hf, -⟩ := (hRun.step n (Nat.lt_succ_self n) ω hω).1
  obtain ⟨-, dat', hdat', hf', -⟩ := (hRun.step n (Nat.lt_succ_self n) ω' hω').1
  set W := thicken (subLocReach p n ν) U with hW
  have hWo : IsOpen W := subLoc_isOpen_thicken _ hU
  have hagW : (RepairCtx.ofRun p (good p kit run) run ω).AgreeBelow
      (RepairCtx.ofRun p (good p kit run) run ω') (thicken (subLocMaskReach p n) W) n := by
    refine hag.mono ((subLoc_thicken_thicken (subLocMaskReach_nonneg p n)
      (subLocReach_nonneg p n ν) U).trans (subLoc_thicken_mono ?_ Subset.rfl))
    rw [add_comm]
    exact le_rfl
  have hdata := (F.data_of_agreeBelow hRun hInd hω hω' hWo hagW).1
  have h := F.fNu_local (F.side_of_run hΛ1 hΛ hRun hInd hω hdat)
    (F.side_of_run hΛ1 hΛ hRun hInd hω' hdat') ν hν U hdata
  refine (ae_restrict_iff' hU.measurableSet).mpr ?_
  filter_upwards [h, hf ν hν, hf' ν hν] with x h1 h2 h3 hx
  rw [h2, h3]
  exact h1 hx

/-- **The output of the update is local with reach `≤ 9 r_{n+1}`** (Section 11). Two
realizations whose stage data below the update, and `b_{m_{n+1}}`, agree on the
`(9 r_{n+1} - 30 r_n)`-neighbourhood of the open set `U` have on `U` the same mask, the same
residuals `f_ν`, and the same updated pair `(ρ'_{n+1}, h'_{n+1})` (everywhere on `U`). -/
theorem update_output_local_margin (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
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
      ∀ ω ω' : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
      ∀ U : Set (PDE.Vec d), IsOpen U →
        (RepairCtx.ofRun p (good p kit run) run ω).AgreeBelow
          (RepairCtx.ofRun p (good p kit run) run ω')
          (thicken (9 * p.S.r (n + 1) - 30 * p.S.r n) U) n →
        (∀ᵐ x ∂(volume.restrict (thicken (9 * p.S.r (n + 1) - 30 * p.S.r n) U)),
          ω.b (p.S.m (n + 1)) x = ω'.b (p.S.m (n + 1)) x) →
        (RepairCtx.ofRun p (good p kit run) run ω).mask n ∩ U =
            (RepairCtx.ofRun p (good p kit run) run ω').mask n ∩ U ∧
          (∀ ν ≤ nSub d, ∀ᵐ x ∂(volume.restrict U),
            run.subResid n ω ν x = run.subResid n ω' ν x) ∧
          EqOn (run.upd n ω).rho (run.upd n ω').rho U ∧
          EqOn (run.upd n ω).h (run.upd n ω').h U := by
  refine ((forConstructionsK_subLocScales hd).and
    ((update_subResid_local hd).and (update_inputs_local hd))).mono ?_
  rintro p kit Ω _ P X ⟨⟨hΛ1, hΛ, κ, F⟩, hsubR, hinp⟩ run n hRun hInd h_pass ω ω' hω hω' U hU
    hag hb
  have hH := ((hInd n le_rfl).h2 ω hω).1
  have hr := F.r_pos n
  have htot := F.total_reach_le hH
  set R := subLocReach p n (nSub d) + 170 * p.S.r n with hRdef
  have hR0 : 0 ≤ R := add_nonneg (subLocReach_nonneg p n _) (mul_nonneg (by norm_num) hr.le)
  have hmr := subLocMaskReach_nonneg p n
  have hsum : R + subLocMaskReach p n ≤ 9 * p.S.r (n + 1) - 30 * p.S.r n := by
    unfold subLocMaskReach
    linarith only [htot, hRdef]
  set W := thicken R U with hW
  have hWo : IsOpen W := subLoc_isOpen_thicken _ hU
  have hsubW : thicken (subLocMaskReach p n) W ⊆
      thicken (9 * p.S.r (n + 1) - 30 * p.S.r n) U :=
    (subLoc_thicken_thicken hmr hR0 U).trans (subLoc_thicken_mono (by
      linarith only [hsum]) Subset.rfl)
  obtain ⟨hrep, dat, hdat, -, hrho, hh, hcont⟩ := (hRun.step n (Nat.lt_succ_self n) ω hω).1
  obtain ⟨hrep', dat', hdat', -, hrho', hh', hcont'⟩ :=
    (hRun.step n (Nat.lt_succ_self n) ω' hω').1
  obtain ⟨hdata, hhn, ha, hbm⟩ :=
    F.data_of_agreeBelow hRun hInd hω hω' hWo (hag.mono hsubW)
  have hbW : ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∈ W →
      deltaB p n ω x = deltaB p n ω' x := by
    have hVo : IsOpen (thicken (9 * p.S.r (n + 1) - 30 * p.S.r n) U) :=
      subLoc_isOpen_thicken _ hU
    filter_upwards [(ae_restrict_iff' hVo.measurableSet).mp hb, hbm] with x h1 h2 hx
    unfold deltaB
    rw [h1 (hsubW (subLoc_subset_thicken _ _ hx)), h2 hx]
  have hout := F.output_local (F.side_of_run hΛ1 hΛ hRun hInd hω hdat)
    (F.side_of_run hΛ1 hΛ hRun hInd hω' hdat') hdata hhn ha hbW
    (h_pass ω hω dat hdat hcont) (h_pass ω' hω' dat' hdat' hcont')
  -- the mask and the residuals
  have hmaskU : (RepairCtx.ofRun p (good p kit run) run ω).mask n ∩ U =
      (RepairCtx.ofRun p (good p kit run) run ω').mask n ∩ U := by
    refine (hinp run n hRun hInd ω ω' hω hω' U hU (hag.mono ?_)).2.1
    refine subLoc_thicken_mono ?_ Subset.rfl
    unfold subLocMaskReach at hsum
    linarith only [hsum, hR0]
  have hres (ν : ℕ) (hν : ν ≤ nSub d) : ∀ᵐ x ∂(volume.restrict U),
      run.subResid n ω ν x = run.subResid n ω' ν x := by
    refine hsubR run n hRun hInd ω ω' hω hω' U hU ν hν (hag.mono ?_)
    refine subLoc_thicken_mono ?_ Subset.rfl
    have h1 := subLocReach_mono p n hν
    have h2 : subLocReach p n (nSub d) ≤ R := by
      rw [hRdef]
      linarith only [hr]
    unfold subLocMaskReach at hsum
    linarith only [hsum, h1, h2]
  refine ⟨hmaskU, hres, ?_, ?_⟩
  · refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (PDE.Vec d))) ?_ hU
      hrep.1.continuousOn hrep'.1.continuousOn
    refine (ae_restrict_iff' hU.measurableSet).mpr ?_
    filter_upwards [hout, hrho, hrho'] with x h1 h2 h3 hx
    rw [h2, h3]
    exact (h1 hx).1
  · refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (PDE.Vec d))) ?_ hU
      hrep.2.1.continuousOn hrep'.2.1.continuousOn
    refine (ae_restrict_iff' hU.measurableSet).mpr ?_
    filter_upwards [hout, hh, hh'] with x h1 h2 h3 hx
    rw [h2, h3]
    exact (h1 hx).2

/-- **Locality of the output with reach `9 T`** (Section 11): `AgreeBelow` on the
`9 r_{n+1}`-neighbourhood of the open set `U` and a.e. agreement of `b_{m_{n+1}}` there give the
same output pair, mask and residuals on `U`. -/
theorem update_output_local (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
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
      ∀ ω ω' : Realization d, InRealizationSpace p.Lam ω → InRealizationSpace p.Lam ω' →
      ∀ U : Set (PDE.Vec d), IsOpen U →
        (RepairCtx.ofRun p (good p kit run) run ω).AgreeBelow
          (RepairCtx.ofRun p (good p kit run) run ω') (thicken (9 * p.S.r (n + 1)) U) n →
        (∀ᵐ x ∂(volume.restrict (thicken (9 * p.S.r (n + 1)) U)),
          ω.b (p.S.m (n + 1)) x = ω'.b (p.S.m (n + 1)) x) →
        (RepairCtx.ofRun p (good p kit run) run ω).mask n ∩ U =
            (RepairCtx.ofRun p (good p kit run) run ω').mask n ∩ U ∧
          (∀ ν ≤ nSub d, ∀ᵐ x ∂(volume.restrict U),
            run.subResid n ω ν x = run.subResid n ω' ν x) ∧
          EqOn (run.upd n ω).rho (run.upd n ω').rho U ∧
          EqOn (run.upd n ω).h (run.upd n ω').h U := by
  refine (update_output_local_margin hd).mono ?_
  intro p kit Ω _ P X h run n hRun hInd h_pass ω ω' hω hω' U hU hag hb
  have hr : 0 ≤ p.S.r n := (hierarchy_radius_pos p.S n).le
  have hsub : thicken (9 * p.S.r (n + 1) - 30 * p.S.r n) U ⊆
      thicken (9 * p.S.r (n + 1)) U :=
    subLoc_thicken_mono (by linarith only [hr]) Subset.rfl
  exact h run n hRun hInd h_pass ω ω' hω hω' U hU (hag.mono hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub hb)

end IsotropicDrift.Construction

end
