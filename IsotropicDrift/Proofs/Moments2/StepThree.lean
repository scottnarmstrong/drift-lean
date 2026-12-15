/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments2.Omega
public import IsotropicDrift.Proofs.Moments2.Marks
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.Moments2.Obstacle
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# Step 3 of the proof of `p.moments`: meshes and unmarked cells (Section 14)

Under the run through `t = n+1` and `𝒮(i)`, `i ≤ n`:

* `mom_step_three_meshes`: for every level `k ≤ n` the labels of `ℋ_k` are those of `ℋ_n` of
  generation at most `k`; `𝒰_k ⊆ ⋃𝒟_k ⊆ Ĥ_k`; `|ρ_k - 1| ≤ c_eff/2` on the open set `Ω_k`; and
  the volume bound `|B ∖ Ω_k| ≤ 10⁻³|B|`. No statement input.
* `mom_step_three_unmarked`: the consequences for an unmarked cell. Conditional on the second
  clause of the statement `p.records`(i), written out as a hypothesis.

The mark bound and the measurability of `J_q` are `mom_mark_bound`. The levels used in the paper
are `k < I = b - 4`, which satisfy `k ≤ n`.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Step 3, meshes and the volume bound** (Section 14). -/
theorem mom_step_three_meshes (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ k ≤ n,
        let H := (run.state n ω).labels
        (run.state k ω).labels = upTo H k ∧
        removedSet p k (run.state k ω).labels ⊆
          (⋃ D ∈ holes p (run.state k ω).labels, D.carrier) ∧
        (⋃ D ∈ holes p (run.state k ω).labels, D.carrier) ⊆ momHhat (upTo H k) ∧
        IsOpen (momOmega H k) ∧
        (∀ x ∈ momOmega H k, |(run.state k ω).fields.rho x - 1| ≤ p.K.cEff / 2) ∧
        ∀ (y : Vec d) (s : ℝ), p.S.r k / 4 ≤ s → s ≤ p.S.r k →
          volume (eBall y s \ momOmega H k) ≤
            ENNReal.ofReal (1 / 10 ^ 3) * volume (eBall y s) := by
  intro κ
  have h3 := mom_obstacle_inclusions hd
  unfold ForHierarchyScales at h3
  refine eventuallyDim_mono (fun K E h3 α hα hαd => ?_) h3
  obtain ⟨M, hM⟩ := mom_volume_bound_threshold (K := K) hd hα
  have e3 := h3 α hα hαd
  unfold EventuallyScales at e3 ⊢
  filter_upwards [e3, eventually_ge_atTop M] with mb a3 hmb
  filter_upwards [a3] with η b3
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH ω hω k hk H
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  have hd0 : 0 < d := by omega
  have hlab : (run.state k ω).labels = upTo H k :=
    mom_labels_upTo hrun hω (n := n) (by omega) hk
  have hH : IsAdmissibleHierarchy S n H := ((hIH n le_rfl).h2 ω hω).1
  have hHk : IsAdmissibleHierarchy S k (run.state k ω).labels := ((hIH k hk).h2 ω hω).1
  obtain ⟨_, _, _, hUD, hDH⟩ := b3 S hS k (run.state k ω).labels hHk
  have hDH' : (⋃ D ∈ holes p (run.state k ω).labels, D.carrier) ⊆ momHhat (upTo H k) := by
    rw [← hlab]
    exact hDH
  refine ⟨hlab, hUD, hDH', momOmega_isOpen S.one_lt_alpha hH k, ?_, fun y s hs1 hs2 =>
    hM S (hS ▸ hmb) n H hH k y s hs1 hs2⟩
  exact mom_density_on_omega hd0 (p := p) (k := k) (run.state k ω) hH (hUD.trans hDH')
    ((hrun.state_representative k (by omega) ω).1) ((hIH k hk).h3 ω hω).2.2.2.2

/-- **Step 3, unmarked cells** (Section 14). For an unmarked cell `q` of a level
`h ≤ n`: `𝒢_h(x_q)`; `T₀⁻¹ ≤ ρ_h ≤ T₀` on `q`, `T₀ = r_h^{δ₁}`; `q` misses `⋃𝒫_h`; and
`‖e_h‖_{L̲^{2d}(q)} ≤ ε_h L_h^{-5/4}/r_h ≤ ε_h/r_h`. -/
theorem mom_step_three_unmarked (hd : 3 ≤ d)
    (h_records : ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∀ e ∈ (run.state (n + 1) ω).pending,
            ∀ x ∈ region (c.holes (n + 1)) (eBall e.baseCenter e.baseRadius),
              ∀ ε : ℝ, 0 < ε → ∃ y ∈ c.cluster e.owner,
                vecEuclideanNorm (x - y) < p.S.r (n + 1) + ε) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω : Realization d, InRealizationSpace p.Lam ω → ∀ h ≤ n, ∀ j : Fin d → ℤ,
        ¬ momMarked p kit run h j ω →
        good p kit run h (momCellSite p h j) ω ∧
        (∀ x ∈ momCell (p.S.r h) j,
          (p.S.r h ^ p.K.delta1 p.α)⁻¹ ≤ (run.state h ω).fields.rho x ∧
            (run.state h ω).fields.rho x ≤ p.S.r h ^ p.K.delta1 p.α) ∧
        Disjoint (momCell (p.S.r h) j)
          (pendingMaterial (holes p (run.state h ω).labels) (run.state h ω).pending) ∧
        avgLpNorm (2 * d : ℕ) (cube (p.S.r h • latticePoint j) (p.S.r h))
            (fun y => vecEuclideanNorm ((run.state h ω).residual ω (p.S.m h) y)) ≤
          ENNReal.ofReal (p.S.eps h * p.S.bigL h ^ (-(5 / 4 : ℝ)) / p.S.r h) ∧
        avgLpNorm (2 * d : ℕ) (cube (p.S.r h • latticePoint j) (p.S.r h))
            (fun y => vecEuclideanNorm ((run.state h ω).residual ω (p.S.m h) y)) ≤
          ENNReal.ofReal (p.S.eps h / p.S.r h) := by
  intro κ
  have h1 := h_records κ
  have h3 := mom_hole_roots_small hd
  unfold ForHierarchyScales at h3
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_) (eventuallyDim_and h1 h3)
  obtain ⟨h1, h3⟩ := h
  obtain ⟨M, hM⟩ := mom_scale_thresholds K hd hα
  have e1 := h1 α hα hαd
  have e3 := h3 α hα hαd
  unfold EventuallyScales at e1 e3 ⊢
  filter_upwards [e1, e3, eventually_ge_atTop M] with mb a1 a3 hmb
  filter_upwards [a1, a3] with η b1 b3
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH ω hω h hh
    j hq
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  have hd0 : 0 < d := by omega
  obtain ⟨_, _, _, _, hL, hr⟩ := hM S (hS ▸ hmb)
  have hdisj := mom_unmarked_pending (p := p) (kit := kit) (run := run) (h := h) hd0
    (hrun.restrict (show h ≤ n + 1 by omega)) hω hr hL
    (fun k hk => b3 S hS k _ (((hIH k (by omega)).h2 ω hω).1))
    (fun m hm => by
      subst hm
      exact b1 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run m
        (hrun.restrict (show m + 1 ≤ n + 1 by omega)) (fun i hi => hIH i (by omega)) ω hω _ rfl)
    hq
  have hres := mom_unmarked_residual hq (D := holes p (run.state h ω).labels)
    (fun z => (hIH h hh).h4 ω hω z) hdisj
  have hg := mom_unmarked_good hq
  have hden := mom_unmarked_density hq ((hIH h hh).h3 ω hω).2.2.1
  have hrh : 0 < S.r h := hierarchy_radius_pos S h
  have hL1 : 1 ≤ S.bigL h := by
    refine le_trans ?_ (hL h)
    have : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
    linarith only [this]
  have heps : 0 ≤ S.eps h :=
    div_nonneg (Real.rpow_nonneg hrh.le _) (by norm_num)
  have hmono : ENNReal.ofReal (S.eps h * S.bigL h ^ (-(5 / 4 : ℝ)) / S.r h) ≤
      ENNReal.ofReal (S.eps h / S.r h) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_of_le_one_right heps
      (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))) hrh.le)
  exact ⟨hg, hden, hdisj, hres, le_trans hres hmono⟩

end IsotropicDrift.Construction

end
