/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.EndgameDefs
public import IsotropicDrift.Construction.StageBounds
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.UpdateObjects
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Frozen.Defs.DensityMoment
public import IsotropicDrift.Frozen.Defs.IsCovariantField
public import IsotropicDrift.Frozen.Defs.IsCovariantHierarchy
public import IsotropicDrift.Frozen.Defs.IsDriftLimit
public import IsotropicDrift.Frozen.Defs.IsJointlyStationary
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
import IsotropicDrift.Proofs.StructureIV.InvariantMeasure
import IsotropicDrift.Proofs.StructureIV.BorelCantelli
import IsotropicDrift.Proofs.ContractionStep2.Combine
import IsotropicDrift.Proofs.Density.DensityScales
import IsotropicDrift.Proofs.Structure.Core
import IsotropicDrift.Proofs.Structure.ClauseIII
import IsotropicDrift.Proofs.Structure.StateFacts
import IsotropicDrift.Proofs.Cover.ScaleFacts
import IsotropicDrift.Proofs.Cover.Environment
import IsotropicDrift.Proofs.LocalFactor.DriftTail
import IsotropicDrift.Proofs.MomentsClose.ChiExplicit
import IsotropicDrift.Proofs.MomentsClose.VextPrefix
import IsotropicDrift.Proofs.KitExists.KitExists

/-!
# The internal Theorem B at universe `0` (Section 3, Section 15)

`structure_internal` with `Ω : Type`, from the statements `exists_run`,
`induction`, `mean_density`, `minimal_scales`, `contact` and `update_a`, each written out as in
its statement; `kit_exists` is used from its proof. The stage data and clauses (i)–(iii) are those of
`structure_core`; clause (iv) is `iv_invariant_measure`.

The constants are `C = max (C_B, C_d)`, `c` and `C₀` of `p.cover` at `R_D = 27`, chosen after the
scales and before `η`; the further smallness `η ≤ c(d)²/16` is that of `l.rough`(ii).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction.StructureIV

variable {d : ℕ}

/-- **Internal Theorem B at universe `0`** (`t.structure`), from the inputs of Section 15, the
contact lemma and `p.update`(a). -/
theorem structure_internal_type0_of_inputs (d : ℕ) (hd : 3 ≤ d)
    -- `exists_run` (Section 6)
    (hrunE : ForConstructionsK fun p kit _ _ P X =>
      ∃ run : Run d, IsRun p kit P X run)
    -- `t.induction` (Section 3)
    (hindE : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      IsRun p kit P X run →
      ∀ n, InductionHypothesis p kit P X run n)
    -- `p.density` (Section 15)
    (hdensE : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      IsRun p kit P X run →
      (∀ n, Integrable (fun ω => ∫ x in triadicCube d 0, (run.state n (X ω)).fields.rho x) P ∧
        1 / 2 ≤ meanDensity P X run n ∧ meanDensity P X run n ≤ 2) ∧
      ∃ ρbar σbar : ℝ, Tendsto (meanDensity P X run) atTop (𝓝 ρbar) ∧
        Tendsto run.sigma atTop (𝓝 σbar) ∧
        1 / 4 ≤ σbar / ρbar ∧ σbar / ρbar ≤ 4 ∧
        ∀ n, |meanDensity P X run n - ρbar| ≤
              2 * p.S.r n ^ (p.K.delta1 p.α - p.K.tau p.α) ∧
          |Real.log (run.sigma n / σbar)| ≤ 8 * p.S.eps n)
    -- `p.cover` (Section 15)
    (hscaleE : ForConstructionsScaleConstK (ℝ × (ℝ → ℝ × ℝ × ℝ))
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
                  (⨍ x in Q, st.fields.rho x ^ 2) ≤ 9))
    -- `l.contact` (Section 14)
    (hcontactE : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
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
    (hupdE : ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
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
          OpNormLe (gaugedCoeff ω.a (run.upd n ω).rho (run.upd n ω).h x - 1) (2 * p.K.cEff))) :
    EventuallyDim d fun K _ => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    ∀ᶠ m₀ in atTop, ∀ S : ScaleParameters K α, S.mBase = m₀ →
    ∃ C c C₀ : ℝ, 0 < c ∧
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ Lam : ℝ, 1 ≤ Lam → Lam ≤ 1 + η →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a : Ω → PDE.Vec d → PDE.Mat d) (bs : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (b : Ω → PDE.Vec d → PDE.Vec d),
      IsRandomEnvironment a bs → Stationarity P a bs → Ellipticity P 1 Lam a →
      ScaleDecomposition P 1 η α a bs → SignedPermutationSymmetry P a bs →
      IsDriftLimit P bs b →
    ∃ ρbar ahom : ℝ, 1 / 2 ≤ ρbar ∧ ρbar ≤ 2 ∧ 1 / 4 ≤ ahom ∧ ahom ≤ 4 ∧
    ∃ Xbd X : Ω → ℝ, Measurable Xbd ∧ Measurable X ∧ (∀ ω, 1 ≤ Xbd ω ∧ Xbd ω ≤ X ω) ∧
      (∀ R : ℝ, 1 ≤ R →
        P {ω | R < Xbd ω} ≤ ENNReal.ofReal (C₀ * Real.exp (-c * Real.log R ^ 2)) ∧
        P {ω | R < X ω} ≤ ENNReal.ofReal (C₀ * R ^ (-((10 : ℝ) ^ 4 * d)))) ∧
    ∃ (σ : ℕ → ℝ) (ρ : ℕ → Ω → PDE.Vec d → ℝ) (Dρ : ℕ → Ω → PDE.Vec d → PDE.Vec d)
      (h : ℕ → Ω → PDE.Vec d → PDE.Mat d) (Dh : ℕ → Ω → Fin d → Fin d → PDE.Vec d → PDE.Vec d)
      (H : ℕ → Ω → Set (Label d)),
      (∀ n : ℕ,
        Measurable (Function.uncurry (ρ n)) ∧ Measurable (Function.uncurry (h n)) ∧
        IsCovariantField a bs (ρ n) ∧ IsCovariantField a bs (h n) ∧
        IsCovariantHierarchy a bs (H n) ∧
        ∀ ω, IsStageData S n (σ n) (ρ n ω) (Dρ n ω) (h n ω) (Dh n ω) (H n ω)) ∧
      -- (i)
      (∀ n : ℕ, densityMoment P (ρ n) (K.upsilon α) ≤ ENNReal.ofReal (4 * 2 ^ K.upsilon α) ∧
        |(∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρ n ω x)) ∂P).toReal - ρbar| +
            |σ n / (ρbar * ahom) - 1| ≤ S.r n ^ (-(K.tau α / 2))) ∧
      -- (ii)
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → Xbd ω ≤ (3 : ℝ) ^ m →
        StructureBoundsAt S C (a ω) (b ω) (σ (S.stage m)) (ρ (S.stage m) ω)
          (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) m) ∧
      -- (iii)
      (∀ᵐ ω ∂P, ∀ m : ℕ, 1 ≤ m → X ω ≤ (3 : ℝ) ^ m →
        StructureSourceBoundsAt S C (a ω) (b ω) (σ (S.stage m)) (ρ (S.stage m) ω)
          (Dρ (S.stage m) ω) (h (S.stage m) ω) (Dh (S.stage m) ω) (H (S.stage m) ω) ρbar m) ∧
      -- (iv)
      ∃ (ρinv : Ω → PDE.Vec d → ℝ) (Dρinv : Ω → PDE.Vec d → PDE.Vec d),
        Measurable (Function.uncurry ρinv) ∧ IsCovariantField a bs ρinv ∧
        IsJointlyStationary P a bs
          (Sum.elim (fun n : ℕ => ρ n)
            (Sum.elim (fun (q : ℕ × Fin d × Fin d) ω x => h q.1 ω x q.2.1 q.2.2)
              (fun _ : Unit => ρinv))) ∧
        (∀ᵐ ω ∂P,
          TendstoLocallyUniformly (fun n => ρ n ω) (fun x => ρbar * ρinv ω x) atTop ∧
          Continuous (ρinv ω) ∧ (∀ x, 0 < ρinv ω x) ∧
          IsW1pLocWithGrad (2 * d : ℕ) (ρinv ω) (Dρinv ω) ∧
          ∀ φ : PDE.WeakTestFunction (Set.univ : Set (PDE.Vec d)),
            Integrable (fun x => PDE.vecDot
              (PDE.matVecMul (a ω x).transpose (Dρinv ω x) + ρinv ω x • b ω x)
              (fun i => φ.partialDeriv i x)) ∧
            ∫ x, PDE.vecDot
              (PDE.matVecMul (a ω x).transpose (Dρinv ω x) + ρinv ω x • b ω x)
              (fun i => φ.partialDeriv i x) = 0) ∧
        ∫⁻ ω, (∫⁻ x in triadicCube d 0, ENNReal.ofReal (ρinv ω x)) ∂P = 1 ∧
        densityMoment P ρinv (K.upsilon α) ≤ ENNReal.ofReal (4 * 4 ^ K.upsilon α) := by
  obtain ⟨Cn, -, hsrc⟩ := StructureInternal.exists_source_const hd
  obtain ⟨cr, hcr, -, hiv⟩ := iv_invariant_measure d hd
  obtain ⟨κ, kit, hkit⟩ := kit_exists hd
  have hrunning := ((((hrunE.and hindE).and hdensE).and hcontactE).and hupdE).and
    (forConstructionsK_vext_volume_pos hd)
  have h := EventuallyDim.and (hrunning κ) (hscaleE κ)
  unfold EventuallyDim at h ⊢
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h
  intro K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃ α hα hαd
  obtain ⟨hA, hD⟩ := h K k₁ k₂ k₃ k₄ k₅ E e₁ e₂ e₃
  have hA' := hA α hα hαd
  have hD' := hD α hα hαd
  unfold EventuallyScales at hA'
  unfold EventuallyScalesConst at hD'
  obtain ⟨M, hM⟩ := Cover.exists_largeBase hd K E α hα
  filter_upwards [hA', hD', eventually_densityScales K E hd hα,
    eventually_ge_atTop M] with m hAm hDm hDS hMm
  intro S hS
  have hMS : M ≤ S.mBase := by rw [hS]; exact hMm
  obtain ⟨cst, hcst⟩ := hDm S hS
  rcases hRD : cst.2 27 with ⟨R₀, c, C⟩
  refine ⟨max cst.1 Cn, if 0 < c then c else 1, C,
    by split_ifs with hc <;> first | exact hc | exact one_pos, ?_⟩
  have hsmall : (0 : ℝ) < cr ^ 2 / 16 := by positivity
  filter_upwards [hAm, hcst, Ioc_mem_nhdsGT hsmall] with η hAη hDη hη
  intro Lam hL1 hL2 Ω _ P _ a bs b henv hst hell hsd hsym hdl
  obtain ⟨⟨⟨⟨⟨hrunex, hind⟩, hdens'⟩, hcontact⟩, hupd⟩, hvol⟩ :=
    hAη S hS Lam hL1 hL2 Ω P a bs henv hst hell hsd hsym kit (hkit _)
  obtain ⟨run, hrun⟩ := hrunex
  have hI := hind run hrun
  have hdens := hdens' run hrun
  obtain ⟨h27, hR₀, hcpos, hexists⟩ :=
    hDη Lam hL1 hL2 Ω P a bs henv hst hell hsd hsym kit (hkit _) b hdl run hrun 27 R₀ c C hRD
  have hc' : (if 0 < c then c else 1) = c := by simp only [hcpos, ite_true]
  rw [hc']
  have hsc : DensityScales ⟨K, E, α, S, η, Lam⟩ := hDS S hS η Lam
  obtain ⟨ρbar, ahom, h1, h2, h3, h4, hlim, hmean, Xbd, X, hmb, hmx, hbx, htl, hstage, hi, hii,
    hiii⟩ := StructureInternal.structure_core (p := ⟨K, E, α, S, η, Lam⟩) hd hsc henv hrun hI
      hdens hR₀ h27 hexists
  have hreal := Cover.ae_inRealizationSpace hd hα hη.1 henv hell hsd
  have hdrift := LocalFactor.localFactor_ae_memLp_drift hd hα hη.1 henv hell hsd hdl
  have hprob (j : ℕ) (hj : 9 ≤ j) (z : Fin d → ℤ) :
      P (realize a bs ⁻¹' contactEvent ⟨K, E, α, S, η, Lam⟩ kit run j z) ≤
        ENNReal.ofReal (2 * S.r (j - 9) ^ (-((K.upsilon α : ℝ) * K.delta1 α / 2))) := by
    obtain ⟨-, -, hnull, -, hq⟩ := hcontact run j hj (hrun.upTo j) (fun i _ => hI i) z
    have hU : (K.upsilon α : ℝ) ≤ 100 * (j + 1 : ℝ) ^ 2 * K.upsilon α := by
      refine le_mul_of_one_le_left (Nat.cast_nonneg _) ?_
      have h1 : (1 : ℝ) ≤ (j + 1 : ℝ) ^ 2 :=
        one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg j))
      linarith only [h1]
    exact iv_prob_contact_le (p := ⟨K, E, α, S, η, Lam⟩) (Nat.cast_nonneg _) hnull
      (hq _ le_rfl hU)
  have hchi (ω : Realization d) (hω : InRealizationSpace Lam ω) (n : ℕ) (x : PDE.Vec d) :
      |Real.log ((run.upd n ω).rho x / (run.state n ω).fields.rho x)| ≤
        chiLogBound ⟨K, E, α, S, η, Lam⟩ n := by
    obtain ⟨-, -, -, hua⟩ := hupd run n (hrun.upTo n) (fun i _ => hI i)
      (fun ω hω => (hrun.step n ω hω).1)
    obtain ⟨-, -, -, hpos, hAB, -⟩ := hua ω hω
    exact chi_log_le_explicit (p := ⟨K, E, α, S, η, Lam⟩) hd hsc n
      (hvol n _ ((hI n).h2 ω hω).1) ⟨hpos, hAB⟩ x
  have hfour := hiv (p := ⟨K, E, α, S, η, Lam⟩) (kit := kit) (run := run) (CB := cst.1)
    (ρbar := ρbar) (X := X) (b := b) hL1 (hL2.trans (add_le_add le_rfl hη.2)) hsc henv hst
    hreal (hdrift.mono fun _ h => h.2) hrun hI hprob hchi h1 h2 hlim (fun n => (hi n).1)
    (hiii.mono fun ω h m hm hX => (h m hm hX).2.1)
  refine ⟨ρbar, ahom, h1, h2, h3, h4, Xbd, X, hmb, hmx, hbx, htl, run.sigma,
    fun n ω => (run.state n (realize a bs ω)).fields.rho,
    fun n ω => (run.state n (realize a bs ω)).fields.drho,
    fun n ω => (run.state n (realize a bs ω)).fields.h,
    fun n ω => (run.state n (realize a bs ω)).fields.dh,
    fun n ω => (run.state n (realize a bs ω)).labels, hstage, hi, ?_, ?_, hfour⟩
  · filter_upwards [hii] with ω hω m hm hX
    exact StructureInternal.structureBoundsAt_mono_C (le_max_left _ _) (hω m hm hX)
  · filter_upwards [hiii] with ω hω m hm hX
    obtain ⟨hm3, hSB, l, hl3, hlm, htile⟩ := hω m hm hX
    exact hsrc (le_max_left _ _) (le_max_right _ _) S (hM S hMS).growth_upper m hm3 (a ω) (b ω)
      (run.sigma (S.stage m)) _ _ _ _ _ (meanDensity P (realize a bs) run (S.stage m)) ρbar l
      (hrun.representative _ _).1.1 (StructureInternal.rho_pos hrun (hI _) _) hSB
      ((hdens.1 _).2.1) ((hdens.1 _).2.2) (hmean _) hl3 hlm htile

end IsotropicDrift.Construction.StructureIV

end
