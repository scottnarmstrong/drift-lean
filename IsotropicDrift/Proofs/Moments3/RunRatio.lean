/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Proofs.Moments2.Cells
public import IsotropicDrift.Proofs.Moments2.Marks
public import IsotropicDrift.Proofs.Moments2.Root
import IsotropicDrift.Proofs.Moments2.StepTwo
import IsotropicDrift.Proofs.Moments2.StepThree
import IsotropicDrift.Proofs.Moments2.Obstacle
import IsotropicDrift.Proofs.Moments3.Leaf
import IsotropicDrift.Proofs.Moments3.RatioOscillation
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Hierarchy.Coverage
import PDEFoundation.Ambient.CoefficientField

/-!
# The ratio and leaf estimates for the construction (Section 14)

The hypotheses of `ratio_oscillation` and `leaf_oscillation` for the states of a run, under the
assumptions of `p.moments` (the run through `t = n+1`, `𝒮(i)` for `i ≤ n`, (H2) and the
regularity clauses of (H3) at `t`), at a date `b = m+1 ≤ t`, `b ≥ 9`, and a hit core with root
cube `Q_top`:

* `mom_ratio_estimate`: (e.mom.ratio) at every level `h < I = b-4` for `U' = B_{2s}(x₀) ⊆ 4Q_top`
  whose cells are unmarked. Conditional on the clause `e_b = 0` a.e. on `𝒩_b` of the statement
  `p.install`(i) and on the second clause of the statement `p.records`(i), written out as hypotheses.
* `mom_leaf_estimate`: (e.mom.leaf) for a cell of level `0` with `4u ⊆ 5Q_top`. Conditional on
  the clause of `p.install`(i).
-/

public section

open MeasureTheory Filter Set PDE
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- (A2) for a realization with contrast at most `3/2`: `|ξ|² ≤ ξ·aξ` and `|aξ| ≤ (3/2)|ξ|`. -/
private theorem momRatio_ellipticity {ω : Realization d} {Lam : ℝ}
    (hω : InRealizationSpace Lam ω) (h1 : 1 ≤ Lam) (h2 : Lam ≤ 3 / 2) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ ξ : Vec d,
      vecNormSq ξ ≤ vecDot ξ (matVecMul (ω.a x) ξ) ∧
        vecEuclideanNorm (matVecMul (ω.a x) ξ) ≤ 3 / 2 * vecEuclideanNorm ξ := by
  filter_upwards [hω.2.1] with x hx ξ
  have hA : IsEllipticMatrix 1 Lam (ω.a x) :=
    ⟨one_pos, h1, fun ξ => by simpa only [one_mul] using (hx ξ).1, fun ξ => (hx ξ).2⟩
  refine ⟨(hx ξ).1, ?_⟩
  have henergy := vecNormSq_matVecMul_le_mul_vecDot_of_isEllipticMatrix hA ξ
  set η := matVecMul (ω.a x) ξ with hη
  have hcs : vecDot ξ η ≤ vecEuclideanNorm ξ * vecEuclideanNorm η :=
    (le_abs_self _).trans (abs_vecDot_le_vecEuclideanNorm_mul _ _)
  have h3 : vecEuclideanNorm η * vecEuclideanNorm η ≤
      Lam * vecEuclideanNorm ξ * vecEuclideanNorm η := by
    rw [← pow_two, vecEuclideanNorm_sq, mul_assoc]
    exact henergy.trans (mul_le_mul_of_nonneg_left hcs (zero_le_one.trans h1))
  have h4 : vecEuclideanNorm η ≤ Lam * vecEuclideanNorm ξ := by
    rcases (vecEuclideanNorm_nonneg η).eq_or_lt with h | h
    · rw [← h]
      exact mul_nonneg (zero_le_one.trans h1) (vecEuclideanNorm_nonneg ξ)
    · exact le_of_mul_le_mul_right h3 h
  exact h4.trans (mul_le_mul_of_nonneg_right h2 (vecEuclideanNorm_nonneg ξ))

/-- The drifts of a realization lie in `L^{2d}` on subsets of compact sets. -/
private theorem momRatio_drift_realization {ω : Realization d} {Lam : ℝ}
    (hω : InRealizationSpace Lam ω) {U T : Set (Vec d)} (hT : IsCompact T) (hU : U ⊆ T)
    (m : ℕ) : ∀ i, MemLp (fun x => ω.b m x i) (2 * d : ℕ) (volume.restrict U) := fun i =>
  (hω.2.2 m T hT i).mono_measure (Measure.restrict_mono_set volume hU)

/-- **(e.mom.ratio) for the construction** (Section 14). -/
theorem mom_ratio_estimate (hd : 3 ≤ d)
    (h_install : ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          ∀ᵐ x ∂(volume.restrict (c.newRegion n)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0)
    (h_records : ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∀ e ∈ (run.state (n + 1) ω).pending,
            ∀ x ∈ region (c.holes (n + 1)) (eBall e.baseCenter e.baseRadius),
              ∀ ε : ℝ, 0 < ε → ∃ y ∈ c.cluster e.owner,
                vecEuclideanNorm (x - y) < p.S.r (n + 1) + ε) :
    ∃ C : ℝ, ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      -- (H2) at `t = n + 1`
      (∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels) →
      -- (H3) at `t = n + 1`, the regularity clauses
      (∀ ω, InRealizationSpace p.Lam ω →
        IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
          (run.state (n + 1) ω).fields.drho ∧
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
          (fun x => (run.state (n + 1) ω).fields.h x i j)
          ((run.state (n + 1) ω).fields.dh i j)) ∧
        (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
        ∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) →
      ∀ m : ℕ, 8 ≤ m → m ≤ n → ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
      ∀ γ ∈ c.admitted m, ∀ ξ ∈ γ.ancestry, ∀ co ∈ ξ.ancestry, ∀ z : Fin d → ℤ,
        (closure (cube (latticePoint z) 1) ∩ eBall co.center (3.65 * co.radius)).Nonempty →
        let R := momTopSide (p.S.r (m - 4)) (momU p m co.radius)
        let xQ := momTopCenter (p.S.r (m - 4)) co.center
        ∀ h : ℕ, h + 4 ≤ m → ∀ (x₀ : Vec d) (s : ℝ), p.S.r h / 100 ≤ s → s ≤ p.S.r (h + 1) →
          eBall x₀ (2 * s) ⊆ cube xQ (4 * R) →
          (∀ j : Fin d → ℤ, (momCell (p.S.r h) j ∩ eBall x₀ (2 * s)).Nonempty →
            ¬ momMarked p kit run h j ω) →
          ∀ x ∈ eBall x₀ (s / 2), ∀ y ∈ eBall x₀ (s / 2),
            |Real.log ((run.state (m + 1) ω).fields.rho x /
                  (run.state h ω).fields.rho x) -
                Real.log ((run.state (m + 1) ω).fields.rho y /
                  (run.state h ω).fields.rho y)| ≤
              C * (1 + (p.S.r h ^ p.K.delta1 p.α) ^ 3 * s *
                (avgLpNorm (2 * d : ℕ) (eBall x₀ (2 * s)) (fun w => vecEuclideanNorm
                  (ω.b (p.S.m (m + 1)) w - ω.b (p.S.m h) w))).toReal) := by
  obtain ⟨C, hC⟩ := ratio_oscillation hd
  refine ⟨C, fun κ => ?_⟩
  have h2 := mom_step_two_root hd h_install κ
  have h3 := mom_step_three_unmarked hd h_records κ
  have h5 := mom_obstacle_inclusions hd
  unfold ForHierarchyScales at hC h5
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_)
    (eventuallyDim_and (eventuallyDim_and h2 h3) (eventuallyDim_and hC h5))
  obtain ⟨⟨h2, h3⟩, hC, h5⟩ := h
  have e2 := h2 α hα hαd
  have e3 := h3 α hα hαd
  have eC := hC α hα hαd
  have e5 := h5 α hα hαd
  unfold EventuallyScales at e2 e3 eC e5 ⊢
  filter_upwards [e2, e3, eC, e5] with mb a2 a3 aC a5
  have hη : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η ≤ 1 / 2 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [a2, a3, aC, a5, hη] with η b2 b3 bC b5 hη
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2 hH3
    m hm8 hmn ω hω c hc γ hγ ξ hξ co hco z hit R xQ h hh x₀ s hs1 hs2 hsub hunm x hx y hy
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  have hroot := b2 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2
    (fun ω hω => ⟨(hH3 ω hω).2.1, (hH3 ω hω).2.2.2⟩) m hm8 hmn ω hω c hc γ hγ ξ hξ co hco z hit
  have hR0 : 0 ≤ R := by
    have h1 := hroot.1.1
    have h2 := hroot.1.2.1.1
    have h3 : 0 ≤ momU p m co.radius :=
      le_trans (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (hierarchy_radius_pos S _).le) h1
    exact le_trans (mul_nonneg (by norm_num) h3) h2
  have hres := hroot.2.2.2.1
  have hsub5 : eBall x₀ (2 * s) ⊆ cube xQ (5 * R) := by
    refine hsub.trans (Set.pi_mono fun i _ => Ioo_subset_Ioo ?_ ?_)
    · linarith only [hR0]
    · linarith only [hR0]
  have hhn : h ≤ n := by omega
  have hH := ((hIH h hhn).h2 ω hω).1
  have h3h := (hIH h hhn).h3 ω hω
  have hreph := hrun.state_representative h (by omega) ω
  have hrepb := hrun.state_representative (m + 1) (by omega) ω
  have h3b : IsW1pLocWithGrad (2 * d : ℕ) (run.state (m + 1) ω).fields.rho
        (run.state (m + 1) ω).fields.drho ∧
      (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
        (fun x => (run.state (m + 1) ω).fields.h x i j)
        ((run.state (m + 1) ω).fields.dh i j)) ∧
      (∀ x, 0 < (run.state (m + 1) ω).fields.rho x) ∧
      ∀ x, ((run.state (m + 1) ω).fields.h x).transpose =
        -(run.state (m + 1) ω).fields.h x := by
    rcases Nat.lt_or_ge m n with hlt | hge
    · have h := (hIH (m + 1) (by omega)).h3 ω hω
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · obtain rfl : m = n := by omega
      exact hH3 ω hω
  have hs : 0 < s := lt_of_lt_of_le (div_pos (hierarchy_radius_pos S h) (by norm_num)) hs1
  have h2s : (0 : ℝ) < 2 * s := by positivity
  have hsubK : eBall x₀ (2 * s) ⊆ euclideanClosedBall x₀ (2 * s) := fun w hw =>
    (mem_euclideanClosedBall_iff_vecEuclideanNorm_le h2s.le).mpr (le_of_lt hw)
  have hKc := isCompact_euclideanClosedBall x₀ h2s.le
  -- the contrast of (H3) off `closure(B_{1.60}[ℋ_h])`
  have hremoved : removedSet p h (run.state h ω).labels ⊆
      closure (ballUnion 1.60 (run.state h ω).labels) := by
    refine ((b5 S hS h _ hH).2.1).trans (Set.Subset.trans ?_ subset_closure)
    refine iUnion₂_mono fun β hβ w hw => ?_
    have hrad := (hH.1.1 β hβ).1
    exact lt_of_lt_of_le hw (mul_le_mul_of_nonneg_right (by norm_num) hrad.le)
  have hcon : ∀ᵐ w ∂volume.restrict (eBall x₀ (2 * s)),
      w ∉ closure (ballUnion 1.60 (run.state h ω).labels) → ∀ ζ : Vec d,
        vecEuclideanNorm (matVecMul ((run.state h ω).fields.h w) ζ) ≤
          (K.cEff / 2 - |(run.state h ω).fields.rho w - 1|) * vecEuclideanNorm ζ := by
    refine ae_restrict_of_ae (h3h.2.2.2.2.mono fun w hw hmem ζ => ?_)
    refine (hw (fun hc => hmem (hremoved hc)) ζ).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _) (vecEuclideanNorm_nonneg _))
    have h1 : (0 : ℝ) ≤ 2 ^ (-((h : ℝ) + 1)) := Real.rpow_nonneg zero_le_two _
    have h2 : 0 ≤ K.cEff / 2 * 2 ^ (-((h : ℝ) + 1)) :=
      mul_nonneg (half_pos K.cEff_pos).le h1
    change K.cEff / 2 * (1 - 2 ^ (-((h : ℝ) + 1))) ≤ K.cEff / 2
    linarith only [h2]
  -- the unmarked cells
  have hcells : ∀ j : Fin d → ℤ, (momCell (p.S.r h) j ∩ eBall x₀ (2 * s)).Nonempty →
      (∀ w ∈ momCell (p.S.r h) j,
        (p.S.r h ^ p.K.delta1 p.α)⁻¹ ≤ (run.state h ω).fields.rho w ∧
          (run.state h ω).fields.rho w ≤ p.S.r h ^ p.K.delta1 p.α) ∧
      avgLpNorm (2 * d : ℕ) (cube (p.S.r h • latticePoint j) (p.S.r h))
          (fun w => vecEuclideanNorm ((run.state h ω).residual ω (p.S.m h) w)) ≤
        ENNReal.ofReal (p.S.eps h / p.S.r h) := by
    intro j hj
    have h := b3 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH ω hω
      h hhn j (hunm j hj)
    exact ⟨h.2.1, h.2.2.2.2⟩
  have hLam : Lam ≤ 3 / 2 := by linarith only [hLam2, hη]
  exact bC S hS h _ hH x₀ s hs1 hs2 ω.a (ω.b (p.S.m (m + 1))) (ω.b (p.S.m h))
    (run.state (m + 1) ω).fields (run.state h ω).fields hω.1.restrict
    (ae_restrict_of_ae (momRatio_ellipticity hω hLam1 hLam))
    (momRatio_drift_realization hω hKc hsubK _) (momRatio_drift_realization hω hKc hsubK _)
    h3b.1 h3b.2.1 h3b.2.2.2 hrepb.1 h3b.2.2.1 h3h.1 h3h.2.1 h3h.2.2.2.1 hreph.1 h3h.2.2.1
    hreph.2.1 hcon (ae_restrict_of_ae_restrict_of_subset hsub5 hres) hcells x hx y hy

/-- **(e.mom.leaf) for the construction** (Section 14). -/
theorem mom_leaf_estimate (hd : 3 ≤ d)
    (h_install : ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          ∀ᵐ x ∂(volume.restrict (c.newRegion n)),
            (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0) :
    ∃ C : ℝ, ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      (∀ ω, InRealizationSpace p.Lam ω →
        IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
          LabelCountFive p.S (run.state (n + 1) ω).labels) →
      (∀ ω, InRealizationSpace p.Lam ω →
        IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
          (run.state (n + 1) ω).fields.drho ∧
        (∀ i j, IsW1pLocWithGrad (2 * d : ℕ)
          (fun x => (run.state (n + 1) ω).fields.h x i j)
          ((run.state (n + 1) ω).fields.dh i j)) ∧
        (∀ x, 0 < (run.state (n + 1) ω).fields.rho x) ∧
        ∀ x, ((run.state (n + 1) ω).fields.h x).transpose =
          -(run.state (n + 1) ω).fields.h x) →
      ∀ m : ℕ, 8 ≤ m → m ≤ n → ∀ ω : Realization d, InRealizationSpace p.Lam ω →
      ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
      ∀ γ ∈ c.admitted m, ∀ ξ ∈ γ.ancestry, ∀ co ∈ ξ.ancestry, ∀ z : Fin d → ℤ,
        (closure (cube (latticePoint z) 1) ∩ eBall co.center (3.65 * co.radius)).Nonempty →
        let R := momTopSide (p.S.r (m - 4)) (momU p m co.radius)
        let xQ := momTopCenter (p.S.r (m - 4)) co.center
        ∀ j : Fin d → ℤ, cube (p.S.r 0 • latticePoint j) (4 * p.S.r 0) ⊆ cube xQ (5 * R) →
          let Q := cube (p.S.r 0 • latticePoint j) (4 * p.S.r 0)
          ∀ x ∈ cube (p.S.r 0 • latticePoint j) (2.6 * p.S.r 0),
          ∀ y ∈ cube (p.S.r 0 • latticePoint j) (2.6 * p.S.r 0),
            |Real.log ((run.state (m + 1) ω).fields.rho x) -
                Real.log ((run.state (m + 1) ω).fields.rho y)| ≤
              C * (1 +
                p.S.r 0 * (avgLpNorm (2 * d : ℕ) Q
                  (fun w => vecEuclideanNorm (ω.b (p.S.m 0) w))).toReal +
                ∑ k ∈ Finset.range (m + 1), p.S.r 0 * (avgLpNorm (2 * d : ℕ) Q
                  (fun w => vecEuclideanNorm
                    (ω.b (p.S.m (k + 1)) w - ω.b (p.S.m k) w))).toReal) := by
  obtain ⟨C, hC⟩ := leaf_oscillation hd
  refine ⟨C, fun κ => ?_⟩
  have h2 := mom_step_two_root hd h_install κ
  unfold ForHierarchyScales at hC
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_) (eventuallyDim_and h2 hC)
  obtain ⟨h2, hC⟩ := h
  have e2 := h2 α hα hαd
  have eC := hC α hα hαd
  unfold EventuallyScales at e2 eC ⊢
  filter_upwards [e2, eC] with mb a2 aC
  have hη : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η ≤ 1 / 2 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [a2, aC, hη] with η b2 bC hη
  intro S hS Lam hLam1 hLam2 Ω _ P _ a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2 hH3
    m hm8 hmn ω hω c hc γ hγ ξ hξ co hco z hit R xQ j hsub Q x hx y hy
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  have hroot := b2 S hS Lam hLam1 hLam2 Ω P a bs e1' e2' e3' e4' e5' kit hkit run n hrun hIH hH2
    (fun ω hω => ⟨(hH3 ω hω).2.1, (hH3 ω hω).2.2.2⟩) m hm8 hmn ω hω c hc γ hγ ξ hξ co hco z hit
  have heq := hroot.2.2.2.2
  have hrepb := hrun.state_representative (m + 1) (by omega) ω
  have h3b : IsW1pLocWithGrad (2 * d : ℕ) (run.state (m + 1) ω).fields.rho
        (run.state (m + 1) ω).fields.drho ∧
      ∀ x, 0 < (run.state (m + 1) ω).fields.rho x := by
    rcases Nat.lt_or_ge m n with hlt | hge
    · have h := (hIH (m + 1) (by omega)).h3 ω hω
      exact ⟨h.1, h.2.2.1⟩
    · obtain rfl : m = n := by omega
      exact ⟨(hH3 ω hω).1, (hH3 ω hω).2.2.1⟩
  have hr : 0 < S.r 0 := hierarchy_radius_pos S 0
  set y₀ : Vec d := S.r 0 • latticePoint j with hy₀
  have hKc : IsCompact (Set.pi univ fun i => Icc (y₀ i - 4 * S.r 0 / 2)
      (y₀ i + 4 * S.r 0 / 2)) := isCompact_univ_pi fun _ => isCompact_Icc
  have hQK : Q ⊆ Set.pi univ fun i => Icc (y₀ i - 4 * S.r 0 / 2) (y₀ i + 4 * S.r 0 / 2) :=
    Set.pi_mono fun _ _ => Ioo_subset_Icc_self
  have hLam : Lam ≤ 3 / 2 := by linarith only [hLam2, hη]
  have hQm : MeasurableSet (cube xQ (5 * R)) :=
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).measurableSet
  refine bC S hS (m + 1) j ω.a ω.b (run.state (m + 1) ω).fields hω.1.restrict
    (ae_restrict_of_ae ((momRatio_ellipticity hω hLam1 hLam).mono fun w hw ξ =>
      ⟨(hw ξ).1, (hw ξ).2.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (vecEuclideanNorm_nonneg ξ))⟩))
    (fun k _ => momRatio_drift_realization hω hKc hQK _) h3b.1 hrepb.1 h3b.2
    (fun φ => ?_) x hx y hy
  let ψ : WeakTestFunction (cube xQ (5 * R)) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hsub⟩
  have h := (heq ψ).2
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQm hsub] at h
  · exact h
  intro w hw
  have h0 : ∀ i, ψ.partialDeriv i w = 0 := fun i =>
    image_eq_zero_of_notMem_tsupport (fun hw' =>
      hw.2 (φ.tsupport_subset (tsupport_fderiv_apply_subset ℝ (basisVec i) hw')))
  simp only [vecDot, h0, mul_zero, Finset.sum_const_zero]

end IsotropicDrift.Construction

end
