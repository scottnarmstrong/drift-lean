/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.StructureBounds
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Frozen.Defs.ShiftField
public import IsotropicDrift.Construction.OpNorm
import IsotropicDrift.Proofs.Cover.Instance
import IsotropicDrift.Proofs.Cover.Increment
import IsotropicDrift.Proofs.Cover.Concentrate
import IsotropicDrift.Proofs.Cover.Coefficient
import IsotropicDrift.Proofs.Cover.ResidualBound
import IsotropicDrift.Foundations.CoverProb.CoverTails
import IsotropicDrift.Foundations.Params.Exponents
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Minimal scales (Proposition `p.cover`)

Proposition `p.cover` (Section 15, proof Section 15), under explicit hypotheses which
are the statements of Theorem `t.induction`, Lemma `l.contact`, Proposition `p.density`,
Proposition `p.update`(a), Proposition `p.records` and Proposition `p.probability`.
The estimate `e.end.increment` of the proof of `p.density` (Section 15) is proved in
`IsotropicDrift.Proofs.Cover.Increment` from `l.contact` and `p.update`(a). The statement of
`p.density` itself is not needed.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Proposition `p.cover` (Section 15). The constant `C_B` of the bounds of (ii) is
chosen first; then, for every threshold `R_D` (that of `t.dirichlet`, which depends on `C_B`),
there are constants `(R₀, c, C) = k R_D` of the scales and tails with `R₀ ≥ R_D`. All depend only
on `d`, `α` and the scales. The random scales take values in `[R₀, ∞]`. "Bounds on measurable
fields hold a.e." (Section 15), and the realizations are quantified almost surely, as in
Theorem B. -/
theorem minimal_scales_of_inputs (hd : 3 ≤ d)
    -- `t.induction` (Section 3)
    (h_induction :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        IsRun p kit P X run →
        ∀ n, InductionHypothesis p kit P X run n)
    -- `l.contact` (Section 14)
    (h_contact :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ j : ℕ, 9 ≤ j → IsRunUpTo p kit P X run j →
        (∀ i ≤ j - 1, InductionHypothesis p kit P X run i) →
        ∀ z : Fin d → ℤ,
          (∀ ω : RealSpace d p.Lam, ω.1 ∈ contactEvent p kit run j z →
            ∃! γ, γ ∈ contactGroups p kit run j z ω.1) ∧
          AEMeasurable (fun ω => contactCores p kit run j z (X ω)) P ∧
          NullMeasurableSet (X ⁻¹' contactEvent p kit run j z) P ∧
          NullMeasurableSet (X ⁻¹' coreHitEvent p kit run j z) P ∧
          ∀ q : ℝ, (p.K.upsilon p.α : ℝ) ≤ q → q ≤ 100 * (j + 1 : ℝ) ^ 2 * p.K.upsilon p.α →
            ∫⁻ ω, (X ⁻¹' contactEvent p kit run j z).indicator
              (fun ω => ENNReal.ofReal ((2 * p.K.cShell) ^
                (q * (contactCores p kit run j z (X ω) : ℝ)))) ω ∂P ≤
              ENNReal.ofReal (2 * p.S.r (j - 9) ^
                (-((p.K.upsilon p.α : ℝ) * p.K.delta1 p.α / 2))))
    -- `p.update`(a) (Section 4)
    (h_update_a :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n → (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        IsLocalFieldPair p.Lam (p.S.m (n + 1)) (9 * p.S.r (n + 1)) (run.upd n) ∧
        (∀ (z : Fin d → ℤ) (ω : Realization d), InRealizationSpace p.Lam ω →
          (run.upd n (ω.shift z)).rho = shiftField z (run.upd n ω).rho ∧
          (run.upd n (ω.shift z)).h = shiftField z (run.upd n ω).h) ∧
        (∀ R : PDE.Mat d, Homogenization.IsSignedPermutationMatrix R →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
            (run.upd n (ω.perm R)).rho = actScalar R.transpose 0 (run.upd n ω).rho ∧
            (run.upd n (ω.perm R)).h = actMat R.transpose 0 (run.upd n ω).h) ∧
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          let χ : PDE.Vec d → ℝ := fun x => (run.upd n ω).rho x / (run.state n ω).fields.rho x
          let jj' : PDE.Vec d → PDE.Mat d := fun x =>
            (run.upd n ω).h x - χ x • (run.state n ω).fields.h x
          IsW1pLocWithGrad (2 * d : ℕ) (run.upd n ω).rho (run.upd n ω).drho ∧
          (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.upd n ω).h x i j)
            ((run.upd n ω).dh i j)) ∧
          (∀ x, IsSkew ((run.upd n ω).h x)) ∧
          (∀ x, 0 < χ x) ∧
          (∃ A B : ℝ, (∀ x, |χ x - 1| ≤ A) ∧
            (∀ᵐ x ∂volume, x ∈ Vext p (run.state n ω).labels → OpNormLe (jj' x) B) ∧
            A + B ≤ p.E.cDepth ^ (n + 1) * Mg p n) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            |(run.upd n ω).rho x - (run.state n ω).fields.rho x| ≤ p.K.cEff * 2 ^ (-((n : ℝ) + 4)) ∧
            OpNormLe ((run.upd n ω).h x - (run.state n ω).fields.h x)
              (p.K.cEff * 2 ^ (-((n : ℝ) + 4)) -
                |(run.upd n ω).rho x - (run.state n ω).fields.rho x|)) ∧
          (∀ᵐ x ∂volume, x ∉ dilatedSet p n (run.state n ω).labels 4 →
            OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff)))
    -- `p.records` (Section 4)
    (h_records_and_sealing :
      ForConstructionsK fun p kit _ _ P X =>
        ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
          (∀ i ≤ n, InductionHypothesis  p kit P X run i) →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
            -- (i)
            (pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ⊆ c.mask (n + 1) ∧
              ∀ e ∈ (run.state (n + 1) ω).pending,
                ∀ x ∈ region (c.holes (n + 1)) (eBall e.baseCenter e.baseRadius),
                  ∀ ε : ℝ, 0 < ε → ∃ y ∈ c.cluster e.owner,
                    PDE.vecEuclideanNorm (x - y) < p.S.r (n + 1) + ε) ∧
            -- (ii)
            (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω → ∀ h : ℕ, h ≤ n → n + 1 ≤ h + 9 →
              ∀ S : Set (PDE.Vec d), c.IsRawSites h S →
                (c.clusterSet h S ∩ cube (latticePoint z) (58 * p.S.r (n + 1))).Nonempty →
                ∀ y ∈ c.clusterSet h S, ∀ y' ∈ c.clusterSet h S,
                  PDE.vecEuclideanNorm (y - y') ≤ c.aRad h) ∧
            -- (iii)
            (∀ z : Fin d → ℤ, good p kit run (n + 1) z ω →
              SealAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
              ResidualBoundAt p (c.holes (n + 1)) (n + 1) (run.state (n + 1) ω) ω z ∧
              c.mask n ∩ cube (latticePoint z) (32 * p.S.r (n + 1)) ⊆
                pendingMaterial (c.holes (n + 1)) (run.state (n + 1) ω).pending ∪ c.newRegion n) ∧
            -- (iv)
            (IsAdmissibleHierarchy p.S (n + 1) (run.state (n + 1) ω).labels ∧
              LabelCountFive p.S (run.state (n + 1) ω).labels ∧
              ∀ γ ∈ c.admitted n, γ.radius ≤ p.S.r (n + 1) ∧
                ∀ q ∈ groupRecords γ, c.cluster q ⊆ closedEBall γ.center γ.radius))
    -- `p.probability` (Section 4)
    (h_probability_good_event :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ z, P {ω | ¬ good p kit run (n + 1) z (X ω)} ≤
          ENNReal.ofReal (Real.exp (-((p.S.m (n + 1) : ℝ) ^ 2)))) :
    ForConstructionsScaleConstK (ℝ × (ℝ → ℝ × ℝ × ℝ))
      fun cst p kit _ _ P X =>
      ∀ b, IsDriftLimit P (fun m ω => (X ω).b m) b →
      ∀ run : Run d, IsRun p kit P X run →
      ∀ RD R₀ c C : ℝ, cst.2 RD = (R₀, c, C) →
      RD ≤ R₀ ∧ 1 ≤ R₀ ∧ 0 < c ∧
      ∃ Xbd Xs : _ → ℝ≥0∞, Measurable Xbd ∧ Measurable Xs ∧
        (∀ ω, ENNReal.ofReal R₀ ≤ Xbd ω ∧ Xbd ω ≤ Xs ω) ∧
        -- (i)
        (∀ R : ℝ, 1 ≤ R →
          P {ω | ENNReal.ofReal R < Xbd ω} ≤
              ENNReal.ofReal (C * Real.exp (-c * Real.log R ^ 2)) ∧
            P {ω | ENNReal.ofReal R < Xs ω} ≤
              ENNReal.ofReal (C * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
        -- (ii)
        ∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m →
          let st := run.state (p.S.stage m) (X ω)
          (Xbd ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) →
            StructureBoundsAt p.S cst.1 (X ω).a (b ω) (run.sigma (p.S.stage m)) st.fields.rho
              st.fields.drho st.fields.h st.fields.dh st.labels m) ∧
          (Xs ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) →
            StructureBounds p.S cst.1 (X ω).a (b ω) (p.S.stage m) (run.sigma (p.S.stage m))
              st.fields.rho st.fields.drho st.fields.h st.fields.dh st.labels m ∅ ∧
            ∃ l : ℕ, (3 : ℝ) ^ l ≤ 2 * (3 : ℝ) ^ (p.K.tau p.α * m / 2) ∧ l ≤ m ∧
              ∀ z : Fin d → ℤ,
                let Q := cube ((3 : ℝ) ^ l • latticePoint z) ((3 : ℝ) ^ l)
                Q ⊆ triadicCube d m →
                |(⨍ x in Q, st.fields.rho x) - meanDensity P X run (p.S.stage m)| ≤
                    (3 : ℝ) ^ (-(p.K.tau p.α ^ 2 * m / 4)) ∧
                  (⨍ x in Q, st.fields.rho x ^ 2) ≤ 9) := by
  intro κ
  have hall := Cover.eventuallyDim_and (Cover.eventuallyDim_and (Cover.eventuallyDim_and
    (Cover.eventuallyDim_and (Cover.eventuallyDim_and (h_induction κ) (h_contact κ))
      (h_update_a κ)) (h_records_and_sealing κ)) (h_probability_good_event κ))
    (Cover.hierarchyFacts hd)
  refine Cover.eventuallyDim_mono hall fun K E h α hα hαd => ?_
  obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩ := h
  have e1 := e1 α hα hαd
  have e2 := e2 α hα hαd
  have e3 := e3 α hα hαd
  have e4 := e4 α hα hαd
  have e5 := e5 α hα hαd
  have e6 := e6 α hα hαd
  unfold EventuallyScales at e1 e2 e3 e4 e5 e6
  unfold EventuallyScalesConst
  obtain ⟨M, hM⟩ := Cover.exists_largeBase hd K E α hα
  filter_upwards [e1, e2, e3, e4, e5, e6, eventually_ge_atTop M]
    with m₀ e1 e2 e3 e4 e5 e6 hm₀
  intro S hSm
  have hLB : Cover.LargeBase E S := hM S (hSm ▸ hm₀)
  -- the constants of the probability estimates and of the geometry
  obtain ⟨C₁, c₁, hC₁, hc₁, hGood⟩ := Cover.measure_goodBad_le (d := d) hd
  obtain ⟨Dmark, _, hMarks⟩ := Cover.measure_manyMarks_le hd K hα
  obtain ⟨B, hB, hConc⟩ := Cover.measure_concBad_le hd K hα
  obtain ⟨Dgeo, hGeo⟩ := Cover.exists_largeRadius hLB
  have htail := fun RD : ℝ => CoverProb.cover_minimal_scales (d := d) hd RD (max Dgeo Dmark)
    C₁ c₁ ((4 : ℝ) ^ d) B hC₁ hc₁ (by positivity) hB.le
  choose R₀f Cf cf hRD hRgood hR1 hCf hcf htails using htail
  set CB : ℝ := 5 * (4 : ℝ) ^ d + Cover.residualConst (K.tau α) with hCB
  refine ⟨(CB, fun RD => (R₀f RD, cf RD, Cf RD)), ?_⟩
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) (min 1 K.c0) :=
    Ioo_mem_nhdsGT (lt_min one_pos K.c0_pos)
  filter_upwards [e1, e2, e3, e4, e5, e6, hη] with η e1 e2 e3 e4 e5 e6 hη
  intro Lam hLam1 hLam Ω _ P _ a bs henv hstat hell hscale hsym kit hkit b hb run hrun RD R₀ c C
    hk
  have h_ind := e1 S hSm Lam hLam1 hLam Ω P a bs henv hstat hell hscale hsym kit hkit run hrun
  have h_con := e2 S hSm Lam hLam1 hLam Ω P a bs henv hstat hell hscale hsym kit hkit run
  have h_upd := e3 S hSm Lam hLam1 hLam Ω P a bs henv hstat hell hscale hsym kit hkit run
  have h_rec := e4 S hSm Lam hLam1 hLam Ω P a bs henv hstat hell hscale hsym kit hkit run
  have h_prob := e5 S hSm Lam hLam1 hLam Ω P a bs henv hstat hell hscale hsym kit hkit run
  have hH : Cover.HierarchyFacts S := e6 S hSm
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  have hη0 : 0 < η := hη.1
  have hη1 : η ≤ 1 := hη.2.le.trans (min_le_left _ _)
  have hLamc : Lam ≤ 1 + K.c0 := by
    have h := hη.2.le.trans (min_le_right _ _)
    linarith only [h, hLam]
  simp only [Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl, rfl⟩ := hk
  refine ⟨hRD RD, hR1 RD, hcf RD, ?_⟩
  -- the exceptional set
  set bad : Set Ω := toMeasurable P {ω | ¬ InRealizationSpace Lam (realize a bs ω)} with hbad
  have hbad0 : P bad = 0 := by
    rw [hbad, measure_toMeasurable]
    exact ae_iff.mp (Cover.ae_inRealizationSpace hd hα hη0 henv hell hscale)
  have Dat : Cover.IsCoverData p kit P run a bs bad := by
    refine ⟨henv, hrun, h_ind, measurableSet_toMeasurable _ _, hbad0, fun ω hω => ?_⟩
    by_contra h
    exact hω (subset_toMeasurable P _ h)
  -- the increments of the densities
  have hcell : ∀ (k : ℕ) (w : Fin d → ℤ) (e : ℕ), 1 ≤ e → e ≤ 2 →
      let q : ℕ := 2 * ⌈48000 * (d : ℝ) / K.tau α ^ 2⌉₊
      let F := fun ω => ∫ x in cube (latticePoint w) 1,
        |Cover.regRho bad run a bs (k + 1) ω x ^ e -
          Cover.regRho bad run a bs k ω x ^ e|
      MemLp F q P ∧ lpNorm F q P ≤ S.r k ^ (K.delta1 α - K.tau α) := by
    intro k w e he he2
    refine Cover.cell_increment Dat hd hLB.forty k (hLB.sixty k) (hLB.depth k) (hLB.ratio k)
      (fun ω hω => ?_) (fun ω hω => ?_) w (fun h8 => ?_) he he2
    · exact hH.exterior k _ ((h_ind k).h2 _ (Dat.good_space ω hω)).1
    · have h := h_upd k (hrun.upTo k) (fun i _ => h_ind i)
        (fun ω' h' => (hrun.step k ω' h').1)
      exact (h.2.2.2 _ (Dat.good_space ω hω)).2.2.2.2.1
    · have h := h_con (k + 1) (by omega) (hrun.upTo _) (fun i _ => h_ind i) w
      refine ⟨h.2.2.1, ?_⟩
      have hU : (0 : ℝ) ≤ (K.upsilon α : ℝ) := Nat.cast_nonneg _
      have hint := h.2.2.2.2 (K.upsilon α : ℝ) le_rfl (by
        refine le_mul_of_one_le_left hU ?_
        have h0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have h1 : (1 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 :=
          one_le_pow₀ (by linarith only [h0])
        linarith only [h1])
      rwa [show k + 1 - 9 = k - 8 by omega] at hint
  have hgoodprob : ∀ n, 1 ≤ n → ∀ z, P {ω | ¬ good p kit run n z (realize a bs ω)} ≤
      ENNReal.ofReal (Real.exp (-((S.m n : ℝ) ^ 2))) := by
    intro n hn z
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact h_prob k (hrun.upTo _) (fun i _ => h_ind i) z
  -- the events
  set τ := K.tau α with hτ
  set δ := K.delta α with hδ
  let Dj : ℕ → ℝ := fun j => (2 : ℝ) ^ j
  let Nm : ℕ → ℕ := fun j => Cover.stageOf S (Dj j / 2)
  let Np : ℕ → ℕ := fun j => Cover.stageOf S (Dj j)
  let G : ℕ → Set Ω := fun j => Cover.goodBad p kit run a bs bad (Dj j) (Nm j) (Np j)
  let Mk : ℕ → Set Ω := fun j => Cover.manyMarks bad run a bs τ δ (Dj j) (Nm j - 8) (Np j)
    ⌈(Real.log (Dj j)) ^ 2⌉₊
  let M₀ : ℕ → Set Ω := fun j => Cover.manyMarks bad run a bs τ δ (Dj j) (Nm j - 8) (Np j) 0
  let T : ℕ → Set Ω := fun j => Cover.concBad P bad run a bs τ (Dj j) (Nm j) (Np j)
  have hGm (j : ℕ) : MeasurableSet (G j) := Cover.measurableSet_goodBad (by omega) Dat _ _ _
  have hMm (j : ℕ) : MeasurableSet (Mk j) := Cover.measurableSet_manyMarks Dat _ _ _ _ _ _
  have hM₀m (j : ℕ) : MeasurableSet (M₀ j) := Cover.measurableSet_manyMarks Dat _ _ _ _ _ _
  have hTm (j : ℕ) : MeasurableSet (T j) := Cover.measurableSet_concBad Dat _ _ _ _
  have hsub (j : ℕ) : Mk j ⊆ M₀ j := by
    rintro ω ⟨col, h⟩
    exact ⟨col, lt_of_le_of_lt (Nat.zero_le _) h⟩
  have hlarge (j : ℕ) (hj : R₀f RD ≤ (2 : ℝ) ^ j) :
      Cover.LargeRadius S (Dj j) ∧ Dmark ≤ Dj j :=
    ⟨hGeo _ (((le_max_left _ _).trans (hRgood RD)).trans hj),
      ((le_max_right _ _).trans (hRgood RD)).trans hj⟩
  have hmarkbound (j : ℕ) (hj : R₀f RD ≤ (2 : ℝ) ^ j) :
      P (Mk j) ≤ ENNReal.ofReal ((4 : ℝ) ^ d * Real.exp (-(Real.log (Dj j)) ^ 3)) ∧
        P (M₀ j) ≤ ENNReal.ofReal ((4 : ℝ) ^ d * (Dj j) ^ (-(99999 * d : ℝ))) := by
    obtain ⟨hLR, hDm⟩ := hlarge j hj
    have h9 : 9 ≤ Nm j := hLR.nine
    have hstep : Np j ≤ Nm j + 1 := hLR.step
    refine hMarks Dat hscale rfl rfl (Dj j) hDm (Nm j - 8) (Np j) (by omega) ?_
    have hD0 : 0 < Dj j := by positivity
    have hr : (3 : ℝ) ^ S.m (Np j) ≤ (Dj j) ^ (1 - τ / 4) := hLR.high
    have hgap : 10 ≤ (Dj j) ^ (τ / 8) := hLR.gap
    have hsplit : (Dj j) ^ (1 - τ / 8) = (Dj j) ^ (1 - τ / 4) * (Dj j) ^ (τ / 8) := by
      rw [← Real.rpow_add hD0]
      congr 1
      ring
    have hpos : 0 < (Dj j) ^ (1 - τ / 4) := Real.rpow_pos_of_pos hD0 _
    have h := mul_le_mul_of_nonneg_left hgap hpos.le
    change 27 * (3 : ℝ) ^ S.m (Np j) < 3 * (Dj j) ^ (1 - τ / 8)
    rw [hsplit]
    linarith only [hr, h, hpos]
  obtain ⟨hXbdm, hXm, hle, htl⟩ := htails RD (P := P) Dat.bad_meas hbad0 G Mk M₀ T hGm hMm hM₀m
    hTm hsub
    (fun j hj => hGood Dat hscale hη0 hgoodprob (Dj j) (hlarge j hj).1)
    (fun j hj => (hmarkbound j hj).1)
    (fun j hj => (hmarkbound j hj).2)
    (fun j hj => by
      obtain ⟨hLR, _⟩ := hlarge j hj
      exact hConc Dat hstat hscale rfl rfl hcell (Dj j)
        ((Real.one_le_exp zero_le_one).trans hLR.exp_le) (Nm j) (Np j) hLR.step)
  set Xbd := CoverProb.failureScale (R₀f RD) bad (fun j => (G j ∪ Mk j)ᶜ) with hXbd
  set Xs := CoverProb.failureScale (R₀f RD) bad (fun j => (G j ∪ M₀ j ∪ T j)ᶜ) with hXs
  refine ⟨Xbd, Xs, hXbdm, hXm, hle, fun R hR => ?_, ?_⟩
  · have h := htl R hR
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [show (10 : ℝ) ^ 4 * (d : ℝ) = 10000 * d by norm_num]
  -- (ii)
  filter_upwards [Dat.ae_notMem, hb] with ω hω hlim m hm
  intro st
  -- the dyadic radius of `3^m`
  have hdyad : ∀ A : ℕ → Set Ω,
      CoverProb.failureScale (R₀f RD) bad A ω ≤ ENNReal.ofReal ((3 : ℝ) ^ m) →
      ∃ j : ℕ, Cover.AtRadius S (Dj j) m ∧ ω ∈ A j := by
    intro A hA
    classical
    have hex : ∃ j : ℕ, (3 : ℝ) ^ m ≤ (2 : ℝ) ^ j :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
        ((3 : ℝ) ^ m)).exists
    set j := Nat.find hex with hj
    have hup : (3 : ℝ) ^ m ≤ (2 : ℝ) ^ j := Nat.find_spec hex
    have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ m := by
      calc (3 : ℝ) = 3 ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hm
    have hj0 : j ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hup
      linarith only [hup, h3]
    have hlow : (2 : ℝ) ^ j / 2 < (3 : ℝ) ^ m := by
      have h := Nat.find_min hex (show j - 1 < Nat.find hex by omega)
      have heq : (2 : ℝ) ^ j = (2 : ℝ) ^ (j - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [heq, mul_div_cancel_right₀ _ (two_ne_zero)]
      exact not_le.mp h
    have hfs : max (ENNReal.ofReal (R₀f RD)) (⨆ i : ℕ,
        if R₀f RD ≤ (2 : ℝ) ^ i ∧ ω ∉ A i then ENNReal.ofReal (2 * (2 : ℝ) ^ i) else 0) ≤
          ENNReal.ofReal ((3 : ℝ) ^ m) := by
      simpa only [CoverProb.failureScale, ite_eq_right hω] using hA
    have hR0 : R₀f RD ≤ (3 : ℝ) ^ m :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ((le_max_left _ _).trans hfs)
    have hR0j : R₀f RD ≤ (2 : ℝ) ^ j := hR0.trans hup
    refine ⟨j, Cover.atRadius hLB (hlarge j hR0j).1 hlow hup hm, ?_⟩
    by_contra hnot
    have h := (le_iSup (fun i : ℕ => if R₀f RD ≤ (2 : ℝ) ^ i ∧ ω ∉ A i then
      ENNReal.ofReal (2 * (2 : ℝ) ^ i) else 0) j).trans ((le_max_right _ _).trans hfs)
    rw [ite_eq_left (show R₀f RD ≤ (2 : ℝ) ^ j ∧ ω ∉ A j from ⟨hR0j, hnot⟩),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    linarith only [h, hup, hpos]
  -- the bounds at a radius, given the cover of the marked boxes
  have hbounds : ∀ (j : ℕ) (centers : Finset (PDE.Vec d)), Cover.AtRadius S (Dj j) m →
      ω ∉ G j →
      Cover.CoversMarks bad run a bs τ δ (Dj j) (Nm j - 8) (Np j) centers ω →
      StructureBounds S CB (a ω) (b ω) (S.stage m) (run.sigma (S.stage m)) st.fields.rho
        st.fields.drho st.fields.h st.fields.dh st.labels m
        (Cover.exceptional τ m centers) := by
    intro j centers hR hG hcov
    have hgood : ∀ n ∈ Finset.Icc (Nm j - 8) (Np j), ∀ z ∈ Cover.points d (Dj j),
        good p kit run n z (realize a bs ω) := by
      intro n hn z hz
      by_contra h
      exact hG (Or.inl ⟨n, hn, z, hz, hω, h⟩)
    have hinc : ∀ l, S.m (Nm j) ≤ l → ∀ k ∈ Cover.levelIdx d (Dj j) l,
        DriftLimit.driftCubeNorm (Cover.levelPoint l k) l (increment bs (l + 1) ω) ≤
          ENNReal.ofReal (Cover.incLevel η α (Dj j) l) := by
      intro l hl k hk
      refine not_lt.mp fun h => ?_
      exact hG (Or.inr ⟨l, hl, k, hk, h⟩)
    have hN : 9 ≤ S.stage m := hR.nine
    obtain ⟨n, hn⟩ : ∃ n, S.stage m = n + 1 := ⟨S.stage m - 1, by omega⟩
    have hrec : ∀ e ∈ (run.state (S.stage m) (realize a bs ω)).pending,
        ∀ x ∈ region (holes p (run.state (S.stage m) (realize a bs ω)).labels)
            (eBall e.baseCenter e.baseRadius),
          ∀ ε : ℝ, 0 < ε → ∃ y ∈ (RepairCtx.ofRun p (good p kit run) run
              (realize a bs ω)).cluster e.owner,
            PDE.vecEuclideanNorm (x - y) < S.r (S.stage m) + ε := by
      have h := (h_rec n (hrun.upTo _) (fun i _ => h_ind i) _ (Dat.good_space ω hω) _
        rfl).1.2
      rw [hn]
      exact h
    have hpend : ∀ x ∈ cube 0 (2 * (3 : ℝ) ^ m),
        x ∈ pendingMaterial
            (holes p (run.state (S.stage m) (realize a bs ω)).labels)
            (run.state (S.stage m) (realize a bs ω)).pending →
          x ∈ Cover.exceptional τ m centers := fun x hx hxP =>
      Cover.pending_subset Dat (by omega) hLB hR hω hcov hgood hH.holes hrec hx hxP
    have hdens : ∀ x ∈ cube 0 (2 * (3 : ℝ) ^ m), x ∉ Cover.exceptional τ m centers →
        (run.state (S.stage m) (realize a bs ω)).fields.rho x +
          ((run.state (S.stage m) (realize a bs ω)).fields.rho x)⁻¹ ≤
            (3 : ℝ) ^ (δ * m) := fun x hx hxB =>
      Cover.density_bound Dat (by omega) hR hω hcov hx hxB
    refine ⟨?_, fun x hx => hdens x hx.1 hx.2, fun y hy => ?_, ?_⟩
    · exact Cover.contrast_bound Dat hLam1 hLamc hH.removed hω (S.stage m) _
    · exact Cover.excess_bound Dat hR hω hgood hpend y hy
    · have h := Cover.residual_bound Dat hd hLB hη0 hη1 hR hω hgood hinc (b := b ω) hlim.1
        (hlim.2 ((3 : ℝ) ^ m)) hpend hdens
      refine h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)))
      change Cover.residualConst τ ≤ CB
      have h4 : (0 : ℝ) ≤ 5 * (4 : ℝ) ^ d := by positivity
      rw [hCB]
      linarith only [h4]
  have hres : 0 ≤ Cover.residualConst τ := by
    have h : 0 < τ := K.tau_pos hα
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    unfold Cover.residualConst
    positivity
  constructor
  · intro hXle
    obtain ⟨j, hR, hA⟩ := hdyad _ hXle
    have hG : ω ∉ G j := fun h => hA (Or.inl h)
    have hMk : ω ∉ Mk j := fun h => hA (Or.inr h)
    classical
    set k₀ := ⌈(Real.log (Dj j)) ^ 2⌉₊ with hk₀
    let marked : (Fin d → Fin 4) → Finset (Fin d → ℤ) := fun col =>
      (Cover.boxIdx d τ (Dj j)).filter fun i =>
        Cover.Marked bad run a bs (Cover.boxSide τ (Dj j)) (Cover.markLevel δ (Dj j))
          (Nm j - 8) (Np j) (Cover.colored col i) ω
    let centers : Finset (PDE.Vec d) := Finset.univ.biUnion fun col =>
      (marked col).image fun i =>
        Cover.boxCenter (Cover.boxSide τ (Dj j)) (Cover.colored col i)
    have hcov : Cover.CoversMarks bad run a bs τ δ (Dj j) (Nm j - 8) (Np j) centers ω := by
      intro col i hi hmark
      refine Finset.mem_biUnion.mpr ⟨col, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨i, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨hi, hmark⟩
    have hcount (col : Fin d → Fin 4) : (marked col).card ≤ k₀ := by
      refine not_lt.mp fun h => hMk ⟨col, ?_⟩
      exact h
    have hcard : (centers.card : ℝ) ≤ CB * (m : ℝ) ^ 2 := by
      have h1 : centers.card ≤ 4 ^ d * k₀ := by
        refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_sum fun col _ =>
          Finset.card_image_le.trans (hcount col)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hD0 : 0 < Dj j := by positivity
      have hD1 : 1 ≤ Dj j := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)).trans hR.upper
      have hlogD0 : 0 ≤ Real.log (Dj j) := Real.log_nonneg hD1
      have hlogD : Real.log (Dj j) ≤ 2 * m := by
        have h2 : Dj j ≤ 2 * (3 : ℝ) ^ m := by linarith only [hR.lower]
        have h6 : Real.log 3 ≤ 1.2 := by
          have h9 : Real.log (3 ^ (2 : ℕ)) ≤ Real.log (2 ^ (3 : ℕ) * (9 / 8)) :=
            Real.log_le_log (by norm_num) (by norm_num)
          rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h9
          have h10 : Real.log (9 / 8) ≤ 9 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          push_cast at h9
          linarith only [h9, h10, Real.log_two_lt_d9]
        -- `log D ≤ log 2 + m log 3`
        have h7 : Real.log (2 * (3 : ℝ) ^ m) = Real.log 2 + m * Real.log 3 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have h8 := (Real.log_le_log hD0 h2).trans_eq h7
        have h9 := mul_le_mul_of_nonneg_left h6 (zero_le_one.trans hm1)
        have h10 : Real.log 2 ≤ 0.7 := Real.log_two_lt_d9.le.trans (by norm_num)
        linarith only [h8, h9, h10, hm1]
      have hk : (k₀ : ℝ) ≤ 5 * (m : ℝ) ^ 2 := by
        have h := Nat.ceil_lt_add_one (sq_nonneg (Real.log (Dj j)))
        have h2 := pow_le_pow_left₀ hlogD0 hlogD 2
        have h3 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
        rw [hk₀]
        linarith only [h, h2, h3]
      have h2 : (centers.card : ℝ) ≤ (4 : ℝ) ^ d * k₀ := by exact_mod_cast h1
      calc
        (centers.card : ℝ) ≤ (4 : ℝ) ^ d * (5 * (m : ℝ) ^ 2) :=
          h2.trans (mul_le_mul_of_nonneg_left hk (by positivity))
        _ = (5 * (4 : ℝ) ^ d) * (m : ℝ) ^ 2 := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [hCB]
          linarith only [hres]
    exact ⟨centers, hcard, hbounds j centers hR hG hcov⟩
  · intro hXle
    obtain ⟨j, hR, hA⟩ := hdyad _ hXle
    have hG : ω ∉ G j := fun h => hA (Or.inl (Or.inl h))
    have hM0 : ω ∉ M₀ j := fun h => hA (Or.inl (Or.inr h))
    have hT : ω ∉ T j := fun h => hA (Or.inr h)
    have hcov : Cover.CoversMarks bad run a bs τ δ (Dj j) (Nm j - 8) (Np j) ∅ ω := by
      classical
      intro col i hi hmark
      refine absurd ?_ hM0
      exact ⟨col, Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hmark⟩⟩⟩
    refine ⟨?_, ?_⟩
    · have h := hbounds j ∅ hR hG hcov
      have hempty : Cover.exceptional (d := d) τ m ∅ = ∅ := by
        simp [Cover.exceptional]
      rwa [hempty] at h
    set l := ⌊(τ / 2) * (Real.log (Dj j) / Real.log 3)⌋₊ with hl
    have hτ0 : 0 < τ := K.tau_pos hα
    have hτmax : τ ≤ 1 / 128 := K.tau_bounds.1
    set R : ℝ := (3 : ℝ) ^ m with hRdef
    have hR0 : 0 < R := by positivity
    have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
    have hD0 : 0 < Dj j := by positivity
    have hD1 : 1 ≤ Dj j := hR1.trans hR.upper
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlD : (3 : ℝ) ^ l ≤ (Dj j) ^ (τ / 2) := by
      have hnn : 0 ≤ (τ / 2) * (Real.log (Dj j) / Real.log 3) :=
        mul_nonneg (by linarith only [hτ0])
          (div_nonneg (Real.log_nonneg hD1) h3.le)
      have h := Nat.floor_le hnn
      rw [← hl] at h
      have heq : (Dj j) ^ (τ / 2) =
          (3 : ℝ) ^ ((τ / 2) * (Real.log (Dj j) / Real.log 3)) := by
        rw [Real.rpow_def_of_pos hD0, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
        congr 1
        field_simp
      rw [heq, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    have hlR : (3 : ℝ) ^ l ≤ 2 * R ^ (τ / 2) := by
      have h2 : Dj j ≤ 2 * R := by linarith only [hR.lower]
      have h := hlD.trans (Real.rpow_le_rpow hD0.le h2 (by linarith only [hτ0]))
      rw [Real.mul_rpow (by norm_num) hR0.le] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR0.le _))
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (show τ / 2 ≤ 1 by linarith only [hτmax])).trans_eq (Real.rpow_one 2)
    have hRτ : (3 : ℝ) ^ (τ * m / 2) = R ^ (τ / 2) := by
      rw [hRdef, ← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    have hlm : l ≤ m := by
      by_contra! hlt
      have h1 : (3 : ℝ) ^ (m + 1) ≤ (3 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hlt
      have h2 : R ^ (τ / 2) ≤ R :=
        (Real.rpow_le_rpow_of_exponent_le hR1
          (show τ / 2 ≤ 1 by linarith only [hτmax])).trans_eq (Real.rpow_one R)
      rw [pow_succ, ← hRdef] at h1
      linarith only [h1, h2, hlR, hR0]
    refine ⟨l, by rw [hRτ]; exact hlR, hlm, fun z => ?_⟩
    intro Q hQ
    have hside : (Cover.blockSide τ (Dj j) : ℝ) = (3 : ℝ) ^ l := by
      simp only [Cover.blockSide, Nat.cast_pow, Nat.cast_ofNat, hl]
    have hQD : cube ((Cover.blockSide τ (Dj j) : ℝ) • latticePoint z)
        (Cover.blockSide τ (Dj j) : ℝ) ⊆ cube 0 (Dj j) := by
      rw [hside]
      exact hQ.trans (DriftLimit.cube_subset_cube 0 hR.upper)
    have hNI : S.stage m ∈ Finset.Icc (Nm j) (Np j) :=
      Finset.mem_Icc.mpr ⟨hR.from_stage, hR.to_stage⟩
    have htest : ¬ ((1 / 2 : ℝ) * (Dj j) ^ (-τ ^ 2 / 4) <
          |Cover.blockAvg bad run a bs (Cover.blockSide τ (Dj j)) (S.stage m) 1 z ω -
            Cover.cellMean P bad run a bs (S.stage m) 1| ∨
        9 < Cover.blockAvg bad run a bs (Cover.blockSide τ (Dj j)) (S.stage m) 2 z ω) :=
      fun h => hT ⟨S.stage m, hNI, z, hQD, h⟩
    rw [not_or, not_lt, not_lt] at htest
    have havg (e : ℕ) : Cover.blockAvg bad run a bs (Cover.blockSide τ (Dj j))
        (S.stage m) e z ω = ⨍ x in Q, st.fields.rho x ^ e := by
      unfold Cover.blockAvg
      rw [hside]
      refine setAverage_congr_fun (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).measurableSet
        (Eventually.of_forall fun x _ => ?_)
      rw [Cover.regRho_of_notMem hω]
    have hmean : meanDensity P (realize a bs) run (S.stage m) =
        Cover.cellMean P bad run a bs (S.stage m) 1 := by
      unfold meanDensity Cover.cellMean
      refine integral_congr_ae ?_
      filter_upwards [Dat.ae_notMem] with ω' hω'
      have h0 : latticePoint (0 : Fin d → ℤ) = (0 : PDE.Vec d) := by
        funext i
        simp only [latticePoint, Pi.zero_apply, Int.cast_zero]
      unfold Cover.cellInt triadicCube
      rw [h0, pow_zero]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change _ = Cover.regRho bad run a bs (S.stage m) ω' x ^ 1
      rw [Cover.regRho_of_notMem hω', pow_one]
    have h1 := havg 1
    have h2 := havg 2
    simp only [pow_one] at h1
    refine ⟨?_, h2 ▸ htest.2⟩
    rw [← h1, hmean]
    refine htest.1.trans ?_
    have hRτ2 : (3 : ℝ) ^ (-(τ ^ 2 * m / 4)) = R ^ (-τ ^ 2 / 4) := by
      rw [hRdef, ← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    have h5 : (Dj j) ^ (-τ ^ 2 / 4) ≤ R ^ (-τ ^ 2 / 4) :=
      Real.rpow_le_rpow_of_nonpos hR0 hR.upper
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg τ)) (by norm_num))
    have h6 : 0 ≤ (Dj j) ^ (-τ ^ 2 / 4) := Real.rpow_nonneg hD0.le _
    rw [hRτ2]
    linarith only [h5, h6]

end IsotropicDrift.Construction

end
