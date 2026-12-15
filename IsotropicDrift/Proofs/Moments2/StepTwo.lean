/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Moments2.Root
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.Moments2.Scales
import IsotropicDrift.Proofs.Moments2.Physical
import IsotropicDrift.Proofs.Moments2.Anchor
import IsotropicDrift.Proofs.Moments2.AnchorBound
import IsotropicDrift.Proofs.Moments2.Obstacle
import IsotropicDrift.Proofs.Probability.ContactGeometry
import IsotropicDrift.Proofs.Probability.GoodEvent
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# Step 2 of the proof of `p.moments`: the root and the anchor (Section 14)

Under the hypotheses of `p.moments` (the run through `t = n+1`, `𝒮(i)` for `i ≤ n`, (H2) and
(H3) at `t`), at every date `b = m+1 ≤ t`, `b ≥ 9`, and for every hit core:

* `mom_step_two_root`: the root cube `Q_top`, its inclusions, `e_b = 0` on `5Q_top`, the physical
  equation for `ρ_b` there, `□̄_z ⊆ B_{3.7 r_core}(y)` and `N^core_b(z) = N^core`.
  Conditional on the clause `e_b = 0` a.e. on `𝒩_b` of the statement `p.install`(i).
* `mom_step_two_anchor`: the anchor `x_A`, `|f(x_A)| ≤ log(2H₀^{N^core})` and the point
  `p_obs`. Conditional on the closeness clause of the statement `p.update`(a) and on clause (i) of the
  statement `l.unit`.

The statement clauses are written out as hypotheses.
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (H2) at every date `b ≤ t = n + 1`. -/
private theorem mom_h2_upTo {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hIH : ∀ i ≤ n, InductionHypothesis p kit P X run i)
    (h2 : ∀ ω, InRealizationSpace p.Lam ω →
      IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
        LabelCountFive p.S (run.state (n + 1) ω).labels)
    {b : ℕ} (hb : b ≤ n + 1) {ω : Realization d} (hω : InRealizationSpace p.Lam ω) :
    IsAdmissibleHierarchy p.S b (run.state b ω).labels := by
  rcases Nat.lt_or_ge b (n + 1) with h | h
  · exact ((hIH b (by omega)).h2 ω hω).1
  · obtain rfl : b = n + 1 := by omega
    exact (h2 ω hω).1

/-- **Step 2, the root** (Section 14). -/
theorem mom_step_two_root (hd : 3 ≤ d)
    (h_install : ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          ∀ᵐ x ∂(volume.restrict (c.newRegion n)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      -- (H2) at `t = n + 1`
      (∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels) →
      -- (H3) at `t = n + 1`, the regularity clauses used here
      (∀ ω, InRealizationSpace p.Lam ω →
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
          (fun x => (run.state (n + 1) ω).fields.h x i j)
          ((run.state (n + 1) ω).fields.dh i j)) ∧
        ∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) →
      ∀ m : ℕ, 8 ≤ m → m ≤ n → ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
      ∀ γ ∈ c.admitted m, ∀ ξ ∈ γ.ancestry, ∀ co ∈ ξ.ancestry, ∀ z : Fin d → ℤ,
        (closure (cube (latticePoint z) 1) ∩ eBall co.center (3.65 * co.radius)).Nonempty →
        let h := p.S.r (m - 4)
        let u := momU p m co.radius
        let R := momTopSide h u
        let xQ := momTopCenter h co.center
        (10 ^ 6 * Real.sqrt d * h ≤ u ∧ (0.2 * u ≤ R ∧ R ≤ 0.21 * u) ∧
          (∃ k : ℕ, R = (2 * (k : ℝ) + 1) * h) ∧
          (10 ^ 4 * Real.sqrt d ≤ R / h ∧ R / h ≤ p.S.bigL (m - 4))) ∧
        (eBall co.center (4 * co.radius) ⊆ cube xQ (0.1 * R) ∧
          cube xQ (5 * R) ⊆ eBall ξ.center ((1 + 0.6 * Real.sqrt d) * ξ.radius) ∧
          eBall ξ.center ((1 + 0.6 * Real.sqrt d) * ξ.radius) ⊆
            eBall ξ.center (3.5 * (cRad d * ξ.radius)) ∧
          eBall ξ.center (3.5 * (cRad d * ξ.radius)) ⊆ c.newRegion m) ∧
        (20 * Real.sqrt d ≤ co.radius ∧
          closure (cube (latticePoint z) 1) ⊆ eBall co.center (3.7 * co.radius) ∧
          closedEBall co.center (3.7 * co.radius) ⊆ eBall ξ.center ξ.radius ∧
          eBall ξ.center ξ.radius ⊆ repairBall γ ∧
          contactCores p kit run (m + 1) z ω = (groupCores γ).ncard) ∧
        (∀ᵐ x ∂(volume.restrict (cube xQ (5 * R))),
          (run.state (m + 1) ω).residual ω (p.S.m (m + 1)) x = 0) ∧
        ∀ φ : WeakTestFunction (cube xQ (5 * R)),
          IntegrableOn (fun x => vecDot
              (matVecMul (ω.a x).transpose ((run.state (m + 1) ω).fields.drho x) +
                (run.state (m + 1) ω).fields.rho x • ω.b (p.S.m (m + 1)) x)
              (fun i => φ.partialDeriv i x)) (cube xQ (5 * R)) ∧
            ∫ x in cube xQ (5 * R), vecDot
              (matVecMul (ω.a x).transpose ((run.state (m + 1) ω).fields.drho x) +
                (run.state (m + 1) ω).fields.rho x • ω.b (p.S.m (m + 1)) x)
              (fun i => φ.partialDeriv i x) = 0 := by
  intro κ
  have h1 := h_install κ
  unfold ForConstructionsK at *
  refine eventuallyDim_mono (fun K E h1 α hα hαd => ?_) h1
  obtain ⟨M, hM⟩ := mom_scale_thresholds K hd hα
  have e1 := h1 α hα hαd
  unfold EventuallyScales at e1 ⊢
  filter_upwards [e1, eventually_ge_atTop M] with mb a1 hmb
  filter_upwards [a1] with η b1
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2 e3 e4 e5 kit hkit run n hrun hIH h2 h3
    m hm8 hmn ω hω c hc γ hγ ξ hξ co hco z hit h u R xQ
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  subst hc
  set c := RepairCtx.ofRun p (good p kit run) run ω with hc
  have hd0 : 0 < d := by omega
  obtain ⟨hA, hB, hC, hD, _, hr⟩ := hM S (hS ▸ hmb)
  have hstep := hrun.step m (by omega) ω hω
  have hH := mom_h2_upTo hIH h2 (b := m + 1) (by omega) hω
  have hnew : (⟨ξ.center, ξ.radius, m + 1⟩ : Label d) ∈ (run.state (m + 1) ω).labels := by
    rw [hstep.2.1]
    exact Or.inr ⟨γ, hγ, ξ, hξ, rfl⟩
  have hlab : cRad d * ξ.radius ≤ S.r m ^ (-(2.25 * K.tau α)) * S.r (m + 1) :=
    (hH.2.2.1 _ hnew).2
  have hroot := mom_root hd c (n := m) hm8 hγ hξ hco (hA m hm8) (hB m hm8) (hC m) (hD m) hlab
  obtain ⟨hu, hR, hRh, h4, h5, h6, h7⟩ := hroot
  have hball := mom_core_ball hd0 c hγ hξ hco (hC m) (hD m) hlab
  obtain ⟨_, hgc, hcore⟩ := mom_hit_data c hγ hξ hco
  have hu0 : 0 ≤ u := le_trans (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (hierarchy_radius_pos S _).le) hu
  have hodd := (momTopSide_spec (h := h) (u := u) (hierarchy_radius_pos S _) hu0).1
  have hcov := mom_unit_cube_subset_core hd0 c hcore hit
  have hrep : eBall ξ.center ξ.radius ⊆ repairBall γ := hball.2.2.1.trans hball.2.2.2
  have hcc : contactCores p kit run (m + 1) z ω = (groupCores γ).ncard := by
    have hmeet : (closure (cube (latticePoint z) 1) ∩ repairBall γ).Nonempty := by
      obtain ⟨x, hx, _⟩ := hit
      have h37 : x ∈ closedEBall co.center (3.7 * co.radius) :=
        le_of_lt (show vecEuclideanNorm (x - co.center) < 3.7 * co.radius from hcov hx)
      exact ⟨x, hx, hrep (hball.2.1 h37)⟩
    have hmem : γ ∈ contactGroups p kit run (m + 1) z ω := ⟨hγ, hmeet⟩
    have hsize : Real.sqrt d ≤ S.r m := by
      refine le_trans ?_ (hr m)
      linarith only [Real.sqrt_nonneg (d : ℝ)]
    obtain ⟨g, _, huniq⟩ := contactGroup_unique (p := p) (kit := kit) (run := run)
      (j := m + 1) hd0 hsize z (ω := ω) ⟨γ, hmem⟩
    have hs : contactGroups p kit run (m + 1) z ω = {γ} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun g' hg' => ?_⟩
      rw [huniq g' hg', huniq γ hmem]
    unfold contactCores
    rw [hs, finsum_mem_singleton]
  have hopen : IsOpen (cube xQ (5 * R)) :=
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  obtain ⟨_, w, hw, _⟩ := hstep.2.2.2
  have hres0 := b1 S hS Lam hLam1 hLam2 Ω P a bs e1' e2 e3 e4 e5 kit hkit run m hm8
    (hrun.restrict (by omega)) (fun i hi => hIH i (by omega)) ω hω c hc w hw
  have hres : ∀ᵐ x ∂(volume.restrict (cube xQ (5 * R))),
      (run.state (m + 1) ω).residual ω (S.m (m + 1)) x = 0 :=
    ae_restrict_of_ae_restrict_of_subset (h5.trans (h6.trans h7)) hres0
  have hreg : (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
        (fun x => (run.state (m + 1) ω).fields.h x i j) ((run.state (m + 1) ω).fields.dh i j)) ∧
      ∀ x, ((run.state (m + 1) ω).fields.h x).transpose = -(run.state (m + 1) ω).fields.h x := by
    rcases Nat.lt_or_ge m n with hlt | hge
    · have h := (hIH (m + 1) (by omega)).h3 ω hω
      exact ⟨h.2.1, h.2.2.2.1⟩
    · obtain rfl : m = n := by omega
      exact h3 ω hω
  refine ⟨⟨hu, hR, hodd, hRh⟩, ⟨h4, h5, h6, h7⟩,
    ⟨mom_core_radius_large hd0 c hcore, hcov, hball.2.1, hrep, hcc⟩, hres, fun φ => ?_⟩
  exact mom_physical_equation hd0 hopen (run.state (m + 1) ω).fields ω (S.m (m + 1))
    hreg.1 hreg.2 hres φ

end IsotropicDrift.Construction

end
