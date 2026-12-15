/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateSubstepLocal.Atoms
public import IsotropicDrift.Proofs.UpdateSubstepLocal.Main
public import IsotropicDrift.Construction.LocalRules
import IsotropicDrift.Proofs.UpdateSubstepLocal.Enlargement
import IsotropicDrift.Foundations.Blackwell.Consequences
import IsotropicDrift.Foundations.Blackwell.Coordinates
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# Determinacy of the update from the realization (Section 11)

With (H1), the outputs of `p.update` Step 3 are functions of the realization restricted to a
neighbourhood: `f_ν` of `ω_{m_n}` within
`8.1 Σ_{μ<ν} s_{μ+1} + 1300 √d N_{n+8} r_n + 30 r_n`, the enlargements `𝒲_i` of `ω_{m_n}` within
`r_{n+1} + 12 r_n`, and the output pair of `ω_{m_{n+1}}` within `9 r_{n+1}`. The last statement is
the determinacy hypothesis of `isLocalFieldPair_of_determined`; with the global measurability of
the local integrals it gives (Loc) for the update with reach `9 r_{n+1}`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

open PDE

variable {d : ℕ}

private theorem subLoc_scale_mono (p : ConstructionParams d) :
    (∀ n, ∀ k ≤ n, p.S.m k ≤ p.S.m n) ∧ (∀ n, ∀ k ≤ n, p.S.r k ≤ p.S.r n) ∧
      ∀ k, 0 < p.S.r k := by
  have hr (n k : ℕ) (hk : k ≤ n) : p.S.r k ≤ p.S.r n := hierarchy_radius_mono p.S hk
  refine ⟨fun n k hk => ?_, hr, fun k => hierarchy_radius_pos p.S k⟩
  have h := hr n k hk
  unfold ScaleParameters.r at h
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).mp h

/-- **`f_ν` is determined by `ω_{m_n}`** (Section 11): realizations which agree a.e. through
level `m_n` on the
`(8.1 Σ_{μ<ν} s_{μ+1} + 1300 √d N_{n+8} r_n + 30 r_n)`-neighbourhood of the open bounded set `U`
have the same residual `f_ν` on `U`. -/
theorem update_subResid_determined (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U → ∀ ν ≤ nSub d,
      ∀ ω ω' : RealSpace d p.Lam,
        SubLocRealAgree (p.S.m n) (thicken (subLocReach p n ν +
          1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n + 30 * p.S.r n) U)
          ω.1 ω'.1 →
        ∀ᵐ x ∂(volume.restrict U), run.subResid n ω.1 ν x = run.subResid n ω'.1 ν x := by
  refine (update_subResid_local hd).mono ?_
  intro p kit Ω _ P X h run n hRun hInd U hU hUb ν hν ω ω' hag
  obtain ⟨hm, hr, hr0⟩ := subLoc_scale_mono p
  set R := subLocReach p n ν +
    1300 * Real.sqrt d * (p.S.capN (n + 8) : ℝ) * p.S.r n with hR
  have hR0 : 0 ≤ R := by
    have h1 := subLocReach_nonneg p n ν
    have h2 := subLocMaskReach_nonneg p n
    unfold subLocMaskReach at h2
    linarith only [hR, h1, h2]
  have h30 : 0 ≤ 30 * p.S.r n := mul_nonneg (by norm_num) (hr0 n).le
  have hV := subLoc_isOpen_thicken R hU
  have hAB := subLoc_agreeBelow_of_realAgree hRun hInd (ω := ω) (ω' := ω') hV
    (subLoc_isBounded_thicken R hUb) (hm n) (hr n) hr0
    (hag.mono ((subLoc_thicken_thicken h30 hR0 U).trans
      (subLoc_thicken_mono (add_comm _ _).le Subset.rfl)) le_rfl)
  exact h run n hRun hInd ω.1 ω'.1 ω.2 ω'.2 U hU ν hν hAB

/-- **The enlargements `𝒲_i` are determined by `ω_{m_n}` within `r_{n+1} + 12 r_n`**
(Section 11). -/
theorem update_enlargements_determined (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run n → InductionHypothesis p kit P X run n →
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      ∀ ω ω' : RealSpace d p.Lam,
        SubLocRealAgree (p.S.m n) (thicken (p.S.r (n + 1) + 12 * p.S.r n) U) ω.1 ω'.1 →
        ∀ i : Fin 8,
          labelsMeeting U (dilatedBalls p n (run.state n ω.1).labels i) =
              labelsMeeting U (dilatedBalls p n (run.state n ω'.1).labels i) ∧
            dilatedSet p n (run.state n ω.1).labels i ∩ U =
              dilatedSet p n (run.state n ω'.1).labels i ∩ U := by
  refine (forConstructionsK_subLocScales hd).mono ?_
  rintro p kit Ω _ P X ⟨-, -, κ, F⟩ run n hRun hI U hU hUb ω ω' hag i
  have hT := F.r_pos (n + 1)
  have hr := F.r_pos n
  have h12 : 0 ≤ 12 * p.S.r n := mul_nonneg (by norm_num) hr.le
  set V := thicken (p.S.r (n + 1)) U with hVdef
  have hV : IsOpen V := subLoc_isOpen_thicken _ hU
  have hVb : Bornology.IsBounded V := subLoc_isBounded_thicken _ hUb
  have hH := (hI.h2 ω.1 ω.2).1
  have hH' := (hI.h2 ω'.1 ω'.2).1
  obtain ⟨-, hlab, -⟩ := subLoc_state_agree hI.h1_state.1 hV hVb (ω := ω) (ω' := ω')
    (hag.mono ((subLoc_thicken_thicken h12 hT.le U).trans
      (subLoc_thicken_mono (add_comm _ _).le Subset.rfl)) le_rfl)
    (hRun.state_representative n le_rfl ω.1) (hRun.state_representative n le_rfl ω'.1)
  refine F.enlargements_local_thicken hH hH' U (fun β hβ => ?_) i
  have hmem (s : Set (Label d)) (hs : IsAdmissibleHierarchy p.S n s) (h : β ∈ s) :
      β ∈ labelsMeeting V s :=
    ⟨h, β.center, subLoc_mem_eBall_self _ (F.label_radius_pos hs h), hβ⟩
  constructor
  · intro h
    have hm := hmem _ hH h
    rw [hlab] at hm
    exact hm.1
  · intro h
    have hm := hmem _ hH' h
    rw [← hlab] at hm
    exact hm.1

/-- **The output of the update is determined by `ω_{m_{n+1}}` within `9 r_{n+1}`**
(Section 11): realizations which agree a.e. through level `m_{n+1}` on the
`9 r_{n+1}`-neighbourhood of the open bounded set `U` have the same updated pair on `U`. -/
theorem update_output_determined (hd : 3 ≤ d) :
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
      ∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
      ∀ ω ω' : RealSpace d p.Lam,
        ω.1.a =ᵐ[volume.restrict (thicken (9 * p.S.r (n + 1)) U)] ω'.1.a →
        (∀ k ≤ p.S.m (n + 1),
          ω.1.b k =ᵐ[volume.restrict (thicken (9 * p.S.r (n + 1)) U)] ω'.1.b k) →
        EqOn (run.upd n ω.1).rho (run.upd n ω'.1).rho U ∧
          EqOn (run.upd n ω.1).h (run.upd n ω'.1).h U ∧
          localIntegrals U (run.upd n ω.1).values =
            localIntegrals U (run.upd n ω'.1).values := by
  refine ((forConstructionsK_subLocScales hd).and (update_output_local_margin hd)).mono ?_
  rintro p kit Ω _ P X ⟨⟨-, -, κ, F⟩, h⟩ run n hRun hInd h_pass U hU hUb ω ω' ha hb
  obtain ⟨hm, hr, hr0⟩ := subLoc_scale_mono p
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
  have hAB := subLoc_agreeBelow_of_realAgree hRun hInd (ω := ω) (ω' := ω') hV
    (subLoc_isBounded_thicken _ hUb) (hm n) (hr n) hr0
    (hagree.mono hsub (hm (n + 1) n (Nat.le_succ n)))
  have hbV : ∀ᵐ x ∂(volume.restrict V),
      ω.1.b (p.S.m (n + 1)) x = ω'.1.b (p.S.m (n + 1)) x :=
    ae_restrict_of_ae_restrict_of_subset ((subLoc_subset_thicken _ _).trans hsub)
      (hb _ le_rfl)
  obtain ⟨-, -, hρ, hhh⟩ := h run n hRun hInd h_pass ω.1 ω'.1 ω.2 ω'.2 U hU hAB hbV
  refine ⟨hρ, hhh, localIntegrals_congr_of_ae
    ((ae_restrict_iff' hU.measurableSet).mpr (Eventually.of_forall fun x hx => ?_))⟩
  funext o
  unfold FieldPair.values
  cases o with
  | none => exact hρ hx
  | some ij => exact congrFun (congrFun (hhh hx) ij.1) ij.2

/-- **(Loc) for the update with reach `9 r_{n+1}`** (Section 11, first clause of
`p.update`(a)), from the global measurability of the local integrals of the output. -/
theorem update_isLocalFieldPair_of_measurable (hd : 3 ≤ d) :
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
      (∀ U : Set (PDE.Vec d), IsOpen U → Bornology.IsBounded U →
        Measurable[realSigmaOn p.Lam (p.S.m (n + 1)) univ]
          (fun ω : RealSpace d p.Lam => localIntegrals U (run.upd n ω.1).values)) →
      IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) := by
  refine (update_output_determined hd).mono ?_
  intro p kit Ω _ P X h run n hRun hInd h_pass hmeas
  exact isLocalFieldPair_of_determined hmeas fun U hU hUb ω ω' ha hb =>
    (h run n hRun hInd h_pass U hU hUb ω ω' ha hb).2.2

end IsotropicDrift.Construction

end
