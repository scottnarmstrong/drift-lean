/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.UpdateLinReg.PBoundNoCont
public import IsotropicDrift.Proofs.UpdateLinReg.Mask
public import IsotropicDrift.Proofs.UpdateBoundsA.Prefix
public import IsotropicDrift.Proofs.UpdateBoundsA.Arith
public import IsotropicDrift.Proofs.UpdateTrialClose.Premises
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.StepRel
import IsotropicDrift.Proofs.UpdateTrialClose.Linear
import IsotropicDrift.Proofs.Excess.OpNormFacts

/-!
# `h_linbd` for the runs of the construction: `e.upd.linbd` (Section 11)

`‖χ_lin - 1‖_{L^∞} ≤ ¼ Λ_n M` and `|𝕛_lin| ≤ ¼ Λ_n M` off `𝒲_2 ∩ ⋃𝒟_n` for every update datum of a run,
in the form of the hypothesis `h_linbd` of `update_a_bounds_of_linbd`. The bounds come from
`trialClose_linear_chi_bound` and `linreg_P_jj_bounds` (the continuity-free `linear_pair_bounds`); the
mask `𝒫_n^-` is measurable (`measurableSet_mask`).
-/

public section

open MeasureTheory Set Filter

namespace IsotropicDrift.Construction

open PDE Foundations

variable {d : ℕ}

/-- A bound for the operator norm gives `OpNormLe`. -/
private theorem linbd_opNormLe_of_le {M : Mat d} {c : ℝ} (h : matOpNorm M ≤ c) : OpNormLe M c :=
  fun ξ => (opNormLe_matOpNorm M ξ).trans
    (mul_le_mul_of_nonneg_right h (vecEuclideanNorm_nonneg ξ))

/-- **`h_linbd`** (`e.upd.linbd`, Section 11): for every update datum of a run. -/
theorem linbd_of_run (hd : 3 ≤ d) :
    ForConstructionsK (d := d) fun p kit _ _ P X => ∀ run : Run d, ∀ n : ℕ,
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
              (1 / 4 * (p.E.cDepth ^ (n + 1) * Mraw p.S n)) := by
  intro κ
  obtain ⟨C₁, -, hprem⟩ := trialClose_update_premises hd κ
  obtain ⟨C₂, -, hjj⟩ := linreg_P_jj_bounds hd κ
  obtain ⟨C₃, -, hchi⟩ := trialClose_linear_chi_bound hd κ
  have h1 : BAt d _ := hprem
  have h2 : BAt d _ := hjj
  have h3 : BAt d _ := hchi
  refine BAt.mono ((h1.and h2).and h3) ?_
  intro K E α S η ⟨⟨h1, h2⟩, h3⟩ Lam hLam hLamη Ω _ P _ a bs henv hstat hell hscale hsym kit hkit run n
    hrun hIH ω hω dat hdat
  let p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩
  have hH := (hIH.h2 ω hω).1
  have hrep := hrun.state_representative n le_rfl ω
  obtain ⟨-, -, hρ, hskew, hH3⟩ := hIH.h3 ω hω
  have hm := measurableSet_mask (RepairCtx.ofRun p (good p kit run) run ω) n
  set Pm := (RepairCtx.ofRun p (good p kit run) run ω).mask n with hPmdef
  have hp := h1 Lam hLam hLamη kit hkit dat n (run.sigma n) _ (run.state n ω) ω hH hω
    hIH.h3_sigma hm hrep hρ hskew hH3 hdat
  have hc := h3 Lam hLam hLamη kit hkit dat n (run.sigma n) _ (run.state n ω) ω hH hω
    hIH.h3_sigma hm hrep hρ hskew hH3 hdat
  obtain ⟨-, hjj'⟩ := h2 Lam hLam hLamη kit hkit dat n (run.sigma n) _ (run.state n ω) ω hp.2.1 hH
    hω hIH.h3_sigma hm hrep hρ hskew hH3 hp.2.2.2.1 hdat
  refine ⟨hc, ?_⟩
  filter_upwards [hjj'] with x hx hxn
  have hsub : hLin p kit dat n (run.sigma n) Pm (run.state n ω) ω x -
      chiLin p dat n (run.sigma n) Pm (run.state n ω) ω x • (run.state n ω).fields.h x =
      ∑ ν ∈ Finset.range (nSub d), (jjNu p kit dat n (run.sigma n) Pm (run.state n ω) ω ν x +
        ∑ᶠ D ∈ selectedHoles p n Pm (run.state n ω) ω, (dat.lin ν D).P x) := by
    unfold hLin
    rw [add_sub_cancel_left]
  rw [hsub]
  refine linbd_opNormLe_of_le (hx ?_)
  simp only [mem_iUnion, not_exists]
  intro D hD hmem
  exact hxn ⟨mem_iUnion₂.mpr ⟨D, hD.1, hmem.1⟩, hmem.2⟩

end IsotropicDrift.Construction

end
