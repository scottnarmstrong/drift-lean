/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Foundations.SweepCore.SweepTheorem
import IsotropicDrift.Proofs.Sweep.PairAttached
import IsotropicDrift.Proofs.Sweep.PairContainment
import IsotropicDrift.Proofs.Sweep.PairHierarchy

/-!
# `p.sweep`: skew potentials with estimates off the holes

The proposition (Section 8) for every kit whose constant `C` and whose standing thresholds
(`R_⋆`, and the lower bound `mThr` on `m_{-2}`) are large enough. The five geometric inputs of
`sweep_core` come from `p.enlargement` and `l.hierarchy`(a).
-/

public section

open Set

namespace IsotropicDrift.Proofs.Sweep

open IsotropicDrift IsotropicDrift.Construction IsotropicDrift.Foundations.SweepCore

variable {d : ℕ}

/-- The least threshold on `m_{-2}` after which the geometry of `p.enlargement` holds, for
parameters `K`, `α` with `R_sep` large (`0` where the geometry is not available). -/
noncomputable def sweepMThr (d : ℕ) (K : DimensionalConstants d) (α : ℝ) : ℕ := by
  classical
  exact if h : 3 ≤ d ∧ 100000002 * (2 * cRad d * cAttach d) ≤ K.rSep ∧ 1 < α then
    (sweepPairFacts_threshold h.1 h.2.1 h.2.2).choose else 0

private theorem sweepPairFacts_of_standing (hd : 3 ≤ d) {κ : KitConstants d} {p : ConstructionParams d}
    (hR : 100000001 ≤ κ.RStar) (hM : ∀ K α, sweepMThr d K α ≤ κ.mThr K α)
    (hSt : κ.Standing p) {n : ℕ} {H : Set (Label d)} (hH : IsAdmissibleHierarchy p.S (n + 1) H) :
    SweepPairFacts p.S n H := by
  obtain ⟨-, -, hRs, -, -, -, hm⟩ := hSt
  have hD : 0 < 2 * cRad d * cAttach d := by unfold cRad cAttach mAttach; positivity
  have hSep : 100000002 * (2 * cRad d * cAttach d) ≤ p.K.rSep := by
    have h1 : 100000002 ≤ p.K.rSep / (2 * cRad d * cAttach d) := by linarith only [hR, hRs]
    rwa [le_div_iff₀ hD] at h1
  have hcond : 3 ≤ d ∧ 100000002 * (2 * cRad d * cAttach d) ≤ p.K.rSep ∧ 1 < p.α :=
    ⟨hd, hSep, p.S.one_lt_alpha⟩
  have hspec := (sweepPairFacts_threshold hcond.1 hcond.2.1 hcond.2.2).choose_spec
  have hle : (sweepPairFacts_threshold hcond.1 hcond.2.1 hcond.2.2).choose ≤ p.S.mBase := by
    have := (hM p.K p.α).trans hm
    unfold sweepMThr at this
    simp only [hcond] at this
    exact this
  exact hspec p.S hle n H hH

/-- **Proposition `p.sweep`** (Section 8): for every kit with `C` at least a constant `C(d)`,
`R_⋆` at least `10^8 + 1` and `m_{-2}` threshold at least `sweepMThr`, every construction in
the standing regime has potentials satisfying `SweepSpec`. -/
theorem p_sweep_spec (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ : KitConstants d, C ≤ κ.C → 100000001 ≤ κ.RStar →
      (∀ K α, sweepMThr d K α ≤ κ.mThr K α) → ∀ p : ConstructionParams d,
        SweepSpec κ p sweepSkewQ sweepSkewTheta := by
  obtain ⟨C, hC, hcore⟩ := sweep_core hd
  refine ⟨C, hC, fun κ hκ hR hM p => hcore κ hκ p ?_ ?_ ?_ ?_ ?_⟩
  · intro hSt n Us Vs hpair
    obtain ⟨H, hH, j, rfl, rfl⟩ := hpair.exists_index
    exact sweepPair_isHierarchy hH (sweepPairFacts_of_standing hd hR hM hSt hH) _
  · intro hSt n Us Vs hpair
    obtain ⟨H, hH, j, rfl, rfl⟩ := hpair.exists_index
    exact sweepPair_ballsSet_subset (sweepPairFacts_of_standing hd hR hM hSt hH) j
  · intro hSt n Us Vs hpair
    obtain ⟨H, hH, j, rfl, rfl⟩ := hpair.exists_index
    exact attachedClauseI_nominalList ((sweepPairFacts_of_standing hd hR hM hSt hH).attached _).2.1
  · intro hSt n Us Vs hpair β hβ
    obtain ⟨H, hH, j, rfl, rfl⟩ := hpair.exists_index
    exact sweepPair_sweepBall_subset hH (sweepPairFacts_of_standing hd hR hM hSt hH) j hβ
  · intro hSt n Us Vs hpair β hβ γ hγ hne hgen
    obtain ⟨H, hH, j, rfl, rfl⟩ := hpair.exists_index
    exact sweepPair_disjoint (sweepPairFacts_of_standing hd hR hM hSt hH) _ hβ hγ hne hgen

end IsotropicDrift.Proofs.Sweep

end
