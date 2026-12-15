/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ContrTest
public import IsotropicDrift.Construction.GaugeDefs
public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
public import IsotropicDrift.Construction.LocalRules
public import IsotropicDrift.Construction.OpNorm
public import IsotropicDrift.Construction.HarnackFaces
public import IsotropicDrift.Construction.KitFill
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Frozen.Defs.ShiftField
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.IsCoarseGrainedMatrix
public import IsotropicDrift.Frozen.Defs.IsSolZero
import IsotropicDrift.Proofs.Excess.PartNext
import IsotropicDrift.Proofs.Excess.PartPrev
import IsotropicDrift.Proofs.Excess.GeometryFacts
import IsotropicDrift.Proofs.Excess.PrefixAlgebra
import IsotropicDrift.Proofs.Excess.RecordSurvival
import IsotropicDrift.Proofs.Excess.RadialCube
import IsotropicDrift.Proofs.Faces.Energy
import IsotropicDrift.Proofs.Faces.GradientBridge
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Foundations.Params.Exponents

/-! # Proposition `p.energy`, reduced to the cited statements (Section 12)

`excess_next_stage_of_inputs` is the statement `excess_next_stage` with, as hypotheses in
their statement form, the cited statements which are not library: `marked_closure_props`,
`gauge_sensitivity`, `contraction_step_sigma`, `contraction_step_excess`,
`records_and_sealing`, `update_a`, `unit_trace_solution`, `installed_fields`,
`installation_sweep_input`, `repair_cutoffs_sweep`, `repair_sizes`, `repair_isolation` and
`faces_gradient`. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

universe u

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- A condition at all sufficiently small dimensional constants and large scales. -/
private def AtScales (d : ℕ) (Φ : ∀ (K : DimensionalConstants d) (_ : ExtraConstants d)
    (α : ℝ), ScaleParameters K α → ℝ → Prop) : Prop :=
  EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
    EventuallyScales (K := K) (α := α) fun S η => Φ K E α S η

private theorem atScales_and {Φ Ψ : ∀ (K : DimensionalConstants d) (_ : ExtraConstants d)
    (α : ℝ), ScaleParameters K α → ℝ → Prop} (h1 : AtScales d Φ) (h2 : AtScales d Ψ) :
    AtScales d fun K E α S η => Φ K E α S η ∧ Ψ K E α S η :=
  eventuallyDim_mono (fun _ _ h α hα hαd =>
    eventuallyScales_and (h.1 α hα hαd) (h.2 α hα hαd)) (eventuallyDim_and h1 h2)

private theorem atScales_of_hierarchy
    {Ψ : ∀ (K : DimensionalConstants d) (α : ℝ), ScaleParameters K α → Prop}
    (h : ForHierarchyScales d Ψ) : AtScales d fun K _ α S _ => Ψ K α S := h

private theorem eventuallyDim_forall {Φ : DimensionalConstants d → ExtraConstants d → Prop}
    (h : ∀ K E, Φ K E) : EventuallyDim d Φ := by
  unfold EventuallyDim
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    fun K _ _ _ _ _ E _ _ _ => h K E

/-- The constant `512 c_♯ + 1` as a function of `(K, α)`. -/
private noncomputable def capC (K : DimensionalConstants d) (α : ℝ) : ℝ :=
  512 * K.cSharp α + 1

/-- The base-scale constant `A` of Section 12. -/
private noncomputable def energyA (K : DimensionalConstants d) (E : ExtraConstants d) (α : ℝ)
    (Cu CI CE CG Crad : ℝ) : ℝ :=
  1000 + 3.2 * 262 * Real.sqrt d * capC K α ^ 1 + 16 * |CI| / K.cEff + 2 * Cu ^ 2 +
    6 * K.rSep + 6 * E.cDrift + 45 * (d : ℝ) +
    27 * (4000 * Real.sqrt d + 4000) ^ d * capC K α ^ (d + 1) +
    945 * (3000 : ℝ) ^ d * capC K α ^ 1 + faceM CE CG ^ 2 +
    840 * (capC K α * (3 * Crad + 1))

private theorem energyA_bounds (p : ConstructionParams d) (Cu CI CE CG Crad : ℝ)
    (hCrad : 0 ≤ Crad) (hlam : 1 ≤ p.Lam) (hcontrast : p.Lam ≤ 1 + p.K.cEff ^ 2 / 16)
    (hη : p.η ≤ 1) :
    let A := energyA p.K p.E p.α Cu CI CE CG Crad
    CubeConstants p A Cu CI ∧ VolumeConstants p A CE CG ∧ 348 ≤ A ∧
      840 * (capConst p * (3 * Crad + 1)) ≤ A := by
  intro A
  have hcap : capC p.K p.α = capConst p := rfl
  have hcap0 : 0 ≤ capConst p := zero_le_one.trans (one_le_capConst p)
  have hc := p.K.cEff_pos
  have hrs : 0 ≤ p.K.rSep := by
    have h1 : 0 ≤ cRad d := by unfold cRad; positivity
    exact (mul_nonneg (by norm_num) h1).trans p.K.rSep_ge
  have hdr := p.E.cDrift_pos
  have h1 : 0 ≤ 3.2 * 262 * Real.sqrt d * capConst p ^ 1 := by positivity
  have h2 : 0 ≤ 16 * |CI| / p.K.cEff := div_nonneg (by positivity) hc.le
  have h3 : 0 ≤ 2 * Cu ^ 2 := by positivity
  have h4 : 0 ≤ 6 * p.K.rSep := by linarith only [hrs]
  have h5 : 0 ≤ 6 * p.E.cDrift := by linarith only [hdr]
  have h6 : 0 ≤ 45 * (d : ℝ) := by positivity
  have h7 : 0 ≤ 27 * (4000 * Real.sqrt d + 4000) ^ d * capConst p ^ (d + 1) := by positivity
  have h8 : 0 ≤ 945 * (3000 : ℝ) ^ d * capConst p ^ 1 := by positivity
  have h9 : 0 ≤ faceM CE CG ^ 2 := sq_nonneg _
  have h10 : 0 ≤ 840 * (capConst p * (3 * Crad + 1)) := by
    have : 0 ≤ 3 * Crad + 1 := by linarith only [hCrad]
    positivity
  have hA : A = 1000 + 3.2 * 262 * Real.sqrt d * capConst p ^ 1 + 16 * |CI| / p.K.cEff +
      2 * Cu ^ 2 + 6 * p.K.rSep + 6 * p.E.cDrift + 45 * (d : ℝ) +
      27 * (4000 * Real.sqrt d + 4000) ^ d * capConst p ^ (d + 1) +
      945 * (3000 : ℝ) ^ d * capConst p ^ 1 + faceM CE CG ^ 2 +
      840 * (capConst p * (3 * Crad + 1)) := by
    rw [← hcap]
    rfl
  refine ⟨⟨⟨?_, ?_⟩, ⟨hlam, hcontrast, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, hη⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals linarith only [hA, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- A run through stage `N + 1` is a run through stage `N`. -/
private theorem isRunUpTo_of_succ {p : ConstructionParams d} {kit : Kit d} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {N : ℕ}
    (h : IsRunUpTo p kit P X run (N + 1)) : IsRunUpTo p kit P X run N where
  state_zero := h.state_zero
  sigma_zero := h.sigma_zero
  sigma_succ := fun n hn => h.sigma_succ n (Nat.lt_succ_of_lt hn)
  step := fun n hn => h.step n (Nat.lt_succ_of_lt hn)
  off := fun n hn => h.off n (Nat.lt_succ_of_lt hn)
  state_representative := fun n hn => h.state_representative n (Nat.le_succ_of_le hn)
  upd_representative := fun n hn => h.upd_representative n (Nat.lt_succ_of_lt hn)

/-- The candidates of a group of step `m` and the cores of a group. -/
private theorem group_members (c : RepairCtx d) (m : ℕ) {γ : GroupBall d}
    (hγ : γ ∈ c.groups (c.activeAfter m) m) :
    (∀ α ∈ γ.ancestry, α ∈ c.candidates (c.activeAfter m) m) ∧
      ∀ co ∈ groupCores γ, co ∈ c.cores (c.activeAfter m) m := by
  have hcand : ∀ α ∈ γ.ancestry, α ∈ c.candidates (c.activeAfter m) m := by
    intro α hα
    obtain ⟨Γ, hΓ, hαΓ⟩ := ancestor_input_of_mergeOutput
      (show γ ∈ mergeOutput 4 (c.p.capW0 m) (c.groupInputs (c.activeAfter m) m) from hγ) hα
    obtain ⟨_, α', hα', _, _, rfl⟩ := hΓ
    have he : α = α' := mem_singleton_iff.mp hαΓ
    exact he ▸ hα'
  refine ⟨hcand, fun co hco => ?_⟩
  obtain ⟨α, hα, hcoα⟩ := mem_iUnion₂.mp hco
  obtain ⟨C, hC, hcoC⟩ := ancestor_input_of_mergeOutput
    (show α ∈ mergeOutput c.p.K.rSep (c.p.capW0 m) (c.candInputs (c.activeAfter m) m) from
      hcand α hα) hcoα
  obtain ⟨co', hco', rfl⟩ := hC
  have he : co = co' := mem_singleton_iff.mp hcoC
  exact he ▸ hco'

private theorem mergeRoundsFn_radius_nonneg {ι : Type*} {F : Set (MBall d ι)} {D : ℝ} {W : ℕ}
    (hF : ∀ B ∈ F, 0 ≤ B.radius) (j : ℕ) : ∀ B ∈ mergeRoundsFn D W F j, 0 ≤ B.radius := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    intro M hM
    obtain ⟨B, hB, _, ⟨_, rfl⟩ | ⟨_, hm⟩⟩ := hM
    · exact ih M hB
    have hBB : B ∈ joinComponent D (mergeRoundsFn D W F j) B := Relation.ReflTransGen.refl
    have hc : B.center ∈ B.carrier := by
      change PDE.vecEuclideanNorm (B.center - B.center) ≤ B.radius
      rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
      exact ih B hB
    have h := hm.1.1 (mem_iUnion₂.mpr ⟨B, hBB, hc⟩)
    exact (PDE.vecEuclideanNorm_nonneg _).trans h

private theorem cores_radius_nonneg (c : RepairCtx d) (m : ℕ) (A : Set (Record d))
    (hA : ∀ q ∈ A, ∀ (y : PDE.Vec d) (r : ℝ), c.IsLeastBallOf q y r → 0 ≤ r)
    (hH : ∀ β ∈ (c.st m).labels, 0 ≤ β.radius) :
    ∀ co ∈ c.cores A m, 0 ≤ co.radius := by
  have h : ∀ i, ∀ co ∈ c.coresAfter A m i, 0 ≤ co.radius := by
    intro i
    induction i with
    | zero =>
      intro co hco
      refine mergeRoundsFn_radius_nonneg (fun B hB => ?_) _ co hco
      obtain ⟨q, hq, _, _, y, r, hball, rfl⟩ := hB
      exact mul_nonneg (by norm_num) (hA q hq y r hball)
    | succ i ih =>
      intro co hco
      refine mergeRoundsFn_radius_nonneg (fun B hB => ?_) _ co hco.1
      rcases hB with ⟨B', hB', rfl⟩ | ⟨β, hβ, _, rfl⟩
      · exact ih B' hB'
      have hc : 0 ≤ cRad d := by unfold cRad; positivity
      exact mul_nonneg (by norm_num) (mul_nonneg hc (hH β hβ))
  exact h _

/-- Proposition `p.energy` (Section 4, proof Section 12): the
statement `excess_next_stage`, from the cited statements which are not library, each in its statement
form. -/
theorem excess_next_stage_of_inputs (hd : 3 ≤ d)
    (h_marked :
      ForHierarchyScales d fun _ _ S =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ seed : Set (PDE.Vec d), IsClosed seed →
      let F := markedClosure H n seed
      let M := markedLabels H n seed
      IsClosed F ∧ seed ⊆ F ∧
      (∀ x ∈ F, eucInfDist x seed ≤ ENNReal.ofReal (36 * ∑ k ∈ Finset.Icc 9 n, markedMaxRadius H k)) ∧
      (∀ β ∈ H \ M, ENNReal.ofReal (23 * (cRad d * β.radius)) < eucInfDist β.center F) ∧
      (∀ β ∈ M, closedEBall β.center (12 * (cRad d * β.radius)) ⊆ F) ∧
      ∀ (x : PDE.Vec d) (R : ℝ), 0 < R → ∀ I : Finset (Label d), (I : Set (Label d)) ⊆ H →
        let W := cube x R
        (∀ β ∈ I, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W) →
        (∀ β ∈ (I : Set (Label d)) ∩ M,
          closedEBall β.center (9 * (cRad d * β.radius)) ⊆ (F ∩ closure W) ∩ W) ∧
        (∀ β ∈ (I : Set (Label d)) \ M,
          closedEBall β.center (9 * (cRad d * β.radius)) ⊆ W \ (F ∩ closure W)))
    (h_gauge :
      EventuallyDim d fun K E => ∀ α : ℝ, 1 < α → α ≤ d / 2 →
      EventuallyScales (K := K) (α := α) fun S _ =>
      ∀ (n : ℕ) (H : Set (Label d)), IsAdmissibleHierarchy S n H →
      ∀ (x₀ : PDE.Vec d) (R σ : ℝ), 0 < R → 0 < σ →
      ∀ F : Set (PDE.Vec d), IsClosed F → F ⊆ closure (cube x₀ R) →
      ∀ aplus aminus : PDE.Vec d → PDE.Mat d,
        IsCGData (cube x₀ R) aplus → IsCGData (cube x₀ R) aminus →
      ∀ Im Iu : Finset (Label d), (Im : Set (Label d)) ⊆ H → (Iu : Set (Label d)) ⊆ H →
      -- (S1)
      (∀ β ∈ Im, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ F ∩ cube x₀ R) →
      (∀ β ∈ Iu, closedEBall β.center (9 * (cRad d * β.radius)) ⊆ cube x₀ R \ F) →
      -- (S2)
      ∀ (M : ℝ) (Kplus Kminus : Set (PDE.Vec d)), 1 ≤ M → IsClosed Kplus → IsClosed Kminus →
        Kplus ⊆ (⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
          closedEBall β.center (6 * (cRad d * β.radius))) →
        Kminus ⊆ (⋃ β ∈ (Im : Set (Label d)) ∪ Iu,
          closedEBall β.center (6 * (cRad d * β.radius))) →
      ∀ Aplus Aminus : Mat2 d, IsCoarseGrainedMatrix (cube x₀ R) aplus Aplus →
        IsCoarseGrainedMatrix (cube x₀ R) aminus Aminus →
        LoewnerLE Aplus (M • bSigma σ) → LoewnerLE Aminus (M • bSigma σ) →
        (∀ᵐ x ∂volume.restrict (cube x₀ R \ Kplus), matOpNorm (aplus x) ≤ 2) →
        (∀ᵐ x ∂volume.restrict (cube x₀ R \ Kminus), matOpNorm (aminus x) ≤ 2) →
        (∀ (c : PDE.Vec d → PDE.Mat d) (Kc : Set (PDE.Vec d)),
          (c = aplus ∧ Kc = Kplus) ∨ (c = aminus ∧ Kc = Kminus) →
          ∀ (p q : PDE.Vec d) (u v : PDE.H1Function (cube x₀ R)),
            IsCGPotentials (cube x₀ R) c p q u v →
            avgLpNorm ((4 * d : ℕ) : ℝ≥0∞) (cube x₀ R) ((cube x₀ R \ Kc).indicator fun x =>
                Real.sqrt (PDE.vecNormSq (u.grad x) + PDE.vecNormSq (v.grad x) +
                  PDE.vecNormSq (u.grad x + v.grad x) +
                  PDE.vecNormSq (PDE.matVecMul (c x) (u.grad x) -
                    PDE.matVecMul (c x).transpose (v.grad x)))) ≤
              ENNReal.ofReal (M * Real.sqrt (loadEnergy σ p q))) →
      -- (S3)
      ∀ lamStar : ℝ, 0 < lamStar → lamStar ≤ 1 →
        (∀ᵐ x ∂volume.restrict (cube x₀ R \ F), ∀ ξ : PDE.Vec d,
          lamStar * PDE.vecNormSq ξ ≤
              PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (aplus x)) ξ) ∧
            lamStar * PDE.vecNormSq ξ ≤
              PDE.vecDot ξ (PDE.matVecMul (PDE.symmPart (aminus x)) ξ)) →
      ∀ (χ : PDE.Vec d → ℝ) (Dχ : PDE.Vec d → PDE.Vec d) (j : PDE.Vec d → PDE.Mat d)
        (Dj : Fin d → Fin d → PDE.Vec d → PDE.Vec d),
        IsW1pLocOn (cube x₀ R \ F) (2 * d : ℕ) χ Dχ →
        (∀ i k, IsW1pLocOn (cube x₀ R \ F) (2 * d : ℕ) (fun x => j x i k) (Dj i k)) →
        (∀ᵐ x ∂volume.restrict (cube x₀ R \ F),
          0 < χ x ∧ (j x).transpose = -j x ∧ aplus x = χ x • aminus x - j x) →
      ∀ G : PDE.Vec d → PDE.Vec d,
        (G = fun x k => PDE.matVecMul (aminus x).transpose (Dχ x) k - ∑ i, Dj i k x i) →
        MemLp (fun x => PDE.vecEuclideanNorm (G x)) (d : ℕ) (volume.restrict (cube x₀ R \ F)) →
        MemLp (fun x => PDE.vecEuclideanNorm (G x) / χ x) (d : ℕ)
          (volume.restrict (cube x₀ R \ F)) →
      -- conclusion `e.lemmaS`
      ∀ p q : PDE.Vec d,
        ENNReal.ofReal |dotProduct (vec2 p q) (Matrix.mulVec (Aplus - Aminus) (vec2 p q))| ≤
          ENNReal.ofReal (E.cDepth ^ (n + 1) * M ^ 2 * loadEnergy σ p q) *
            (ENNReal.ofReal
                (((volume F).toReal / (volume (cube x₀ R)).toReal) ^ (1 - 1 / (2 * (d : ℝ)))) +
              avgLpNorm (((2 * d : ℕ) : ℝ≥0∞) / ((2 * d - 1 : ℕ) : ℝ≥0∞)) (cube x₀ R)
                (((cube x₀ R \ F) \ ⋃ β ∈ Iu,
                    closedEBall β.center (6 * (cRad d * β.radius))).indicator
                  fun x => matOpNorm (aplus x - aminus x)) +
              ENNReal.ofReal lamStar⁻¹ *
                (eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (d : ℕ)
                    (volume.restrict (cube x₀ R \ F)) +
                  eLpNorm (fun x => PDE.vecEuclideanNorm (G x) / χ x) (d : ℕ)
                    (volume.restrict (cube x₀ R \ F)))))
    (h_sigma :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run n →
        InductionHypothesis p kit P X run n →
        IsStepReferenceScalar p P X run n →
        |Real.log (run.sigma (n + 1) / run.sigma n)| ≤ 4 * p.S.eps n ∧
          ((∀ i ≤ n, InductionHypothesis p kit P X run i) →
            |run.sigma (n + 1) - 1| ≤ 2 * p.K.cEff))
    (h_contr :
      ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
        ∀ n, IsRunUpTo p kit P X run (n + 1) →
        InductionHypothesis p kit P X run n →
        ∀ ω, InRealizationSpace p.Lam ω → ∀ z, good p kit run (n + 1) z ω →
        ∀ y : Fin d → ℤ,
          cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)) →
          ExcessAtMost (cube (latticePoint y) (p.S.r (n + 1)))
            (cubeCoeff p.K (holes p (run.state n ω).labels) (run.state n ω) ω (run.sigma n)
              (cube (latticePoint y) (p.S.r (n + 1))))
            (run.sigma (n + 1)) (p.S.eps (n + 1) / 8))
    (h_records :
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
    (h_update :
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
    (h_unit :
      ∃ cS : ℝ, 2 ≤ cS ∧ ∃ C : ℝ,
      ForConstructionsK fun p kit _ _ P X =>
        cS ≤ p.K.cShell → ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
          (∀ i ≤ n, InductionHypothesis p kit P X run i) →
          (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∀ γ ∈ c.admitted n,
            (∃ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
                c.IsUnitSolution n γ u du ∧ ContinuousOn u (repairBall γ) ∧
                IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du) ∧
            (∀ (u u' : PDE.Vec d → ℝ) (du du' : PDE.Vec d → PDE.Vec d),
                c.IsUnitSolution n γ u du → c.IsUnitSolution n γ u' du' →
                (∀ᵐ x ∂(volume.restrict (repairBall γ)), u x = u' x) ∧
                  ∀ᵐ x ∂(volume.restrict (repairBall γ)), du x = du' x) ∧
            ∀ (u : PDE.Vec d → ℝ) (du : PDE.Vec d → PDE.Vec d),
              c.IsUnitSolution n γ u du → ContinuousOn u (repairBall γ) →
              IsW1pLocOnWithGrad (repairBall γ) (2 * d : ℕ) u du ∧
              (∀ x ∈ repairBall γ, 0 < u x) ∧
              (∀ x ∈ repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center (3.5 * co.radius),
                ((2 * p.K.cShell) ^ (groupCores γ).ncard)⁻¹ ≤ u x ∧
                  u x ≤ (2 * p.K.cShell) ^ (groupCores γ).ncard) ∧
              (∀ x ∈ repairBall γ \ ⋃ α ∈ γ.ancestry, eBall α.center (1.01 * α.radius),
                |u x - 1| ≤ C * c.profile n γ x ∧
                  c.profile n γ x ≤ C * p.S.r n ^ (-(0.19 * p.K.tau p.α))))
    (h_install :
      ForConstructionsKC fun C p kit _ _ P X =>
        ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run (n + 1) →
          (∀ i ≤ n, InductionHypothesis p kit P X run i) →
          ∀ ω : Realization d, InRealizationSpace p.Lam ω →
          ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
          ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
            -- (i)
            (IsW1pLocWithGrad (2 * d : ℕ) (run.state (n + 1) ω).fields.rho
                (run.state (n + 1) ω).fields.drho ∧
              ∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.state (n + 1) ω).fields.h x i j)
                ((run.state (n + 1) ω).fields.dh i j)) ∧
            (∀ γ ∈ c.admitted n, ∀ᵐ x ∂(volume.restrict (repairBall γ)),
              (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x =
                (c.gGroup n γ (w γ) x - c.zeta n γ x * (w γ).u x * c.theta n γ x) • c.eNew n x +
                  c.rGroup kit n γ (w γ) x) ∧
            (∀ᵐ x ∂(volume : Measure (PDE.Vec d)), (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
              (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = c.eNew n x) ∧
            (∀ᵐ x ∂(volume.restrict (c.newRegion n)),
              (run.state (n + 1) ω).residual ω (p.S.m (n + 1)) x = 0) ∧
            -- (ii)
            (∀ γ ∈ c.admitted n, ∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
              |c.gGroup n γ (w γ) x - 1| + matOpNorm (c.haddGroup kit n γ (w γ) x) ≤
                (2 : ℝ) ^ (C * ((n : ℝ) + 10) ^ 2) * Real.log (p.S.r n) * c.profile n γ x) ∧
            (∀ᵐ x ∂volume, x ∉ removedSet p (n + 1) (run.state (n + 1) ω).labels →
              |c.gAll n w x - 1| + matOpNorm (c.hAddAll kit n w x) ≤
                C * p.S.r n ^ (-(0.17 * p.K.tau p.α))) ∧
            -- (iii)
            (ENNReal.ofReal (p.S.r (n + 1)) *
                eLpNorm (fun x => PDE.vecEuclideanNorm (c.rAll kit n w x)) ⊤ volume ≤
              ENNReal.ofReal (C * p.S.r n ^ (-(2.19 * p.K.tau p.α)))) ∧
            -- (iv)
            ∀ x : PDE.Vec d,
              volume (cube x (p.S.r (n + 1))) / 2 ≤
                volume (cube x (p.S.r (n + 1)) \
                  ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
                    eBall β.center (4 * (cRad d * β.radius))) ∧
              avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1)))
                  (cube x (p.S.r (n + 1)) \
                    ⋃ β ∈ {β ∈ (run.state (n + 1) ω).labels | β.generation = n + 1},
                      eBall β.center (4 * (cRad d * β.radius)))
                  ((removedSet p (n + 1) (run.state (n + 1) ω).labels)ᶜ.indicator fun y =>
                    |c.gAll n w y - 1| + matOpNorm (c.hAddAll kit n w y)) ≤
                ENNReal.ofReal (C * p.S.r n ^ (-(2.55 * p.K.tau p.α))))
    (h_sweep :
      ForConstructionsK fun p kit _ _ P X =>
        ∀ run : Run d, ∀ n : ℕ, 8 ≤ n → IsRunUpTo p kit P X run n →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        (∀ ω, InRealizationSpace p.Lam ω → updateStepRel p kit (good p kit run) run n ω) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        let c := RepairCtx.ofRun p (good p kit run) run ω
        let Us := dilatedBalls p n (c.nextLabels n) ⟨6, by decide⟩
        let Vs := dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩
        (∀ γ ∈ c.admitted n,
          (∃ Dζ, VecMemLp ⊤ Set.univ Dζ ∧ PDE.HasWeakGradientOn Set.univ (c.zeta n γ) Dζ) ∧
          ∀ w, c.IsWitness n γ w →
            let J := c.current n γ w
            let dom := SweepDomain.inward (1.8 * γ.radius)
            SweepInput Us Vs γ.center (1.50 * γ.radius) dom
              (activeUnion Us Vs γ.center (1.50 * γ.radius) dom J) J ∧
            (∀ᵐ x ∂volume, PDE.vecEuclideanNorm (w.dzeta x) ≤ (0.21 * γ.radius)⁻¹) ∧
            ∀ β ∈ (c.st n).labels,
              ∀ᵐ x ∂volume.restrict (eBall β.center (4 * (cRad d * β.radius))), w.dzeta x = 0) ∧
        ∀ w : GroupBall d → InstallWitness d, (∀ γ ∈ c.admitted n, c.IsWitness n γ (w γ)) →
          ∀ x, (∀ γ ∈ c.admitted n, x ∉ repairBall γ) →
            c.gAll n w x = 1 ∧ c.hAddAll kit n w x = 0)
    (h_cut :
      ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
        ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
          LabelCountFive p.S (c.st n).labels →
        let Us := dilatedBalls p n (c.nextLabels n) ⟨6, by decide⟩
        let Vs := dilatedBalls p n (c.nextLabels n) ⟨7, by decide⟩
        IsIncreasingPairBalls p n Us Vs ∧
        ∀ γ ∈ c.admitted n,
          let R := γ.radius
          let support := closedEBall γ.center (1.49 * R)
          (∀ x ∈ eBall γ.center (1.26 * R), c.zeta n γ x = 1) ∧
          tsupport (c.zeta n γ) ⊆ support ∧
          (∃ Dζ, VecMemLp ⊤ Set.univ Dζ ∧ PDE.HasWeakGradientOn Set.univ (c.zeta n γ) Dζ ∧
            (∀ᵐ x ∂volume, PDE.vecEuclideanNorm (Dζ x) ≤ 1 / (0.21 * R)) ∧
            ∀ β ∈ (c.st n).labels,
              Dζ =ᵐ[volume.restrict (eBall β.center (4 * (cRad d * β.radius)))] 0) ∧
          (∀ (kit : Kit d) (w : InstallWitness d), ∀ x ∉ support,
            c.gGroup n γ w x = 1 ∧ c.haddGroup kit n γ w x = 0) ∧
          ∀ x ∈ ballsSet Vs ∩ closure (eBall γ.center (1.50 * R)),
            connectedComponentIn (ballsSet Vs) x ⊆ eBall γ.center (1.51 * R))
    (h_sizes :
      ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
        ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
          LabelCountFive p.S (c.st n).labels →
        (∀ co ∈ c.cores (c.activeAfter n) n, co.radius ≤ p.S.r n ^ (1 - 1.97 * p.K.tau p.α)) ∧
        (∀ α ∈ c.candidates (c.activeAfter n) n,
          p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9) ≤ α.radius ∧
          α.radius ≤ p.S.r n ^ (1 - 1.76 * p.K.tau p.α) ∧
          4 * (cRad d * α.radius) ≤
            (1 / 100 : ℝ) * p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1)) ∧
        (∀ γ ∈ c.groups (c.activeAfter n) n,
          p.S.r n ^ (1 + 0.37 * p.K.tau p.α) ≤ 2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1) ∧
          2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1) ≤ γ.radius ∧
          γ.radius ≤ p.S.r n ^ (-(0.12 * p.K.tau p.α)) * p.S.r (n + 1)))
    (h_isol :
      ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
        ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
          LabelCountFive p.S (c.st n).labels →
        (∀ co ∈ c.cores (c.activeAfter n) n, ∀ co' ∈ c.cores (c.activeAfter n) n, co ≠ co' →
          6 * (co.radius + co'.radius) < PDE.vecEuclideanNorm (co.center - co'.center)) ∧
        (∀ α ∈ c.candidates (c.activeAfter n) n, ∀ α' ∈ c.candidates (c.activeAfter n) n, α ≠ α' →
          p.K.rSep * (α.radius + α'.radius) < PDE.vecEuclideanNorm (α.center - α'.center)) ∧
        (∀ γ ∈ c.groups (c.activeAfter n) n, ∀ γ' ∈ c.groups (c.activeAfter n) n, γ ≠ γ' →
          4 * (γ.radius + γ'.radius) < PDE.vecEuclideanNorm (γ.center - γ'.center)) ∧
        (∀ α ∈ c.candidates (c.activeAfter n) n, ∀ co ∈ α.ancestry,
          co.carrier ⊆ α.carrier ∧
            eBall co.center (p.S.r n ^ (0.20 * p.K.tau p.α) * co.radius) ⊆ α.carrier) ∧
        (∀ γ ∈ c.groups (c.activeAfter n) n, ∀ α ∈ γ.ancestry,
          eBall α.center (4 * (cRad d * α.radius)) ⊆
            closedEBall α.center (2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1)) ∧
          closedEBall α.center (2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1)) ⊆
            closedEBall γ.center γ.radius ∧
          ∀ q ∈ groupRecords γ, c.cluster q ⊆ closedEBall γ.center γ.radius) ∧
        (∀ γ ∈ c.groups (c.activeAfter n) n, (groupCores γ).encard ≤ p.capW0 n ∧ γ.ancestry.encard ≤ p.capW0 n))
    (h_faces :
      ∃ C : ℝ, ForFacePairs d fun _ _ S Q IQ _ K₂ a => LabelCountFive S IQ →
        ∀ (p q : PDE.Vec d) (A : Mat2 d), IsCoarseGrainedMatrix Q a A →
        ∀ (φ : PDE.H10Function Q) (g : PDE.Vec d → PDE.Vec d), IsSolZero Q g →
        cgEnergy Q a (fun x => p + φ.grad x) (fun x => q + g x) =
          1 / 2 * dotProduct (vec2 p q) (Matrix.mulVec A (vec2 p q)) →
        ∀ u v : PDE.H1Function Q,
        (∀ᵐ x ∂volume.restrict Q, p + φ.grad x = u.grad x + v.grad x) →
        (∀ᵐ x ∂volume.restrict Q, q + g x =
          PDE.matVecMul (a x) (u.grad x) - PDE.matVecMul (a x).transpose (v.grad x)) →
        VecMemLp (4 * d : ℕ) (Q \ K₂) u.grad ∧
        VecMemLp (4 * d : ℕ) (Q \ K₂) v.grad ∧
        avgLpNorm (4 * d : ℕ) Q ((Q \ K₂).indicator fun x =>
            Real.sqrt (PDE.vecNormSq (u.grad x) + PDE.vecNormSq (v.grad x))) ≤
          ENNReal.ofReal (C * Real.sqrt (PDE.vecNormSq p + PDE.vecNormSq q))) :
    ForConstructionsK fun p kit _ _ P X => ∀ run : Run d,
      ∀ n, IsRunUpTo p kit P X run (n + 1) →
      (∀ i ≤ n, InductionHypothesis p kit P X run i) →
      ∀ ω, InRealizationSpace p.Lam ω → ∀ z, good p kit run (n + 1) z ω →
      let D := holes p (run.state (n + 1) ω).labels
      (∀ y : Fin d → ℤ,
        cube (latticePoint y) (p.S.r (n + 1)) ⊆ cube (latticePoint z) (4 * p.S.r (n + 1)) →
        ExcessAtMost (cube (latticePoint y) (p.S.r (n + 1)))
          (cubeCoeff p.K D (run.state (n + 1) ω) ω (run.sigma (n + 1))
            (cube (latticePoint y) (p.S.r (n + 1))))
          (run.sigma (n + 1)) (p.S.eps (n + 1))) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ y : Fin d → ℤ,
        cube (latticePoint y) (p.rShifted (n + 3 - k)) ⊆
          cube (latticePoint z) (4 * p.S.r (n + 1)) →
        Disjoint (cube (latticePoint y) (p.rShifted (n + 3 - k)))
          (continuingMaterial D (run.state (n + 1) ω).pending (((n + 1 : ℕ) : ℤ) - k)) →
        ExcessAtMost (cube (latticePoint y) (p.rShifted (n + 3 - k)))
          (cubeCoeff p.K D (run.state (n + 1) ω) ω (run.sigma (n + 1))
            (cube (latticePoint y) (p.rShifted (n + 3 - k))))
          (run.sigma (n + 1)) (p.epsLadder (n + 1) k) := by
  intro κ
  obtain ⟨cS, _, Cu, hunit⟩ := h_unit
  obtain ⟨CI, hinst⟩ := h_install κ
  obtain ⟨CG, hfacesG⟩ := h_faces
  obtain ⟨CE, hfacesE⟩ := faces_energy (d := d) hd
  obtain ⟨Crad, hCrad, hrad⟩ := exists_avgLpNorm_radial_two_sub_d_cube (d := d) hd
  obtain ⟨_, hcaps⟩ := merge_caps (d := d)
  have hrad' : ∀ (y x : PDE.Vec d) (R : ℝ), 0 < R →
      avgLpNorm (ENNReal.ofReal (2 * (d : ℝ) / (2 * d - 1))) (cube y R)
        (fun z => PDE.vecEuclideanNorm (z - x) ^ (2 - (d : ℝ))) ≤
        ENNReal.ofReal (Crad * R ^ (2 - (d : ℝ))) := hrad
  -- the scale conditions
  have hscales : AtScales d fun K E α S η =>
      StageScales S (energyA K E α Cu CI CE CG Crad) CI E.cDepth (2 * |CI|) ∧
        η ≤ min 1 (K.cEff ^ 2 / 16) := by
    refine eventuallyDim_forall fun K E α hα _ => ?_
    exact eventuallyScales_of_base (lt_min one_pos (div_pos (pow_pos K.cEff_pos 2)
      (by norm_num))) (eventually_stageScales hd hα _ CI E.cDepth (2 * |CI|)
        (mul_nonneg two_pos.le (abs_nonneg _)))
  have hshell : AtScales d fun K _ _ _ _ => K.cEff ≤ 1 ∧ cS ≤ K.cShell :=
    eventuallyDim_mono (fun _ _ h _ _ _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ _ _ => h) (eventuallyDim_of_cEff_cShell (d := d) one_pos)
  have hgeo := atScales_of_hierarchy (forHierarchyScales_geometryFacts (d := d) hd)
  have hstand := atScales_of_hierarchy (face_kit_standing (d := d) hd κ)
  have hmarked := atScales_of_hierarchy h_marked
  have hFE := atScales_of_hierarchy hfacesE
  have hFG := atScales_of_hierarchy hfacesG
  have h1 : AtScales d _ := h_gauge
  have h2 : AtScales d _ := h_sigma κ
  have h3 : AtScales d _ := h_contr κ
  have h4 : AtScales d _ := h_records κ
  have h5 : AtScales d _ := h_update κ
  have h6 : AtScales d _ := hunit κ
  have h7 : AtScales d _ := hinst
  have h8 : AtScales d _ := h_sweep κ
  have h9 : AtScales d _ := h_cut
  have h10 : AtScales d _ := h_sizes
  have h11 : AtScales d _ := h_isol
  have h12 : AtScales d _ := hcaps
  have hall := atScales_and hscales (atScales_and hshell (atScales_and hgeo
    (atScales_and hstand (atScales_and hmarked (atScales_and hFE (atScales_and hFG
    (atScales_and h1 (atScales_and h2 (atScales_and h3 (atScales_and h4 (atScales_and h5
    (atScales_and h6 (atScales_and h7 (atScales_and h8 (atScales_and h9 (atScales_and h10
    (atScales_and h11 h12)))))))))))))))))
  refine eventuallyDim_mono (fun K E h α hα hαd => ?_) hall
  refine eventuallyScales_mono (fun S η h => ?_) (h α hα hαd)
  obtain ⟨⟨hS, hη⟩, ⟨_, hcS⟩, hG, hSt, hM, hE, hFg, hL, hsig, hcon, hrec, hupd, hun, hin,
    hsw, hcut, hsiz, hiso, hcap⟩ := h
  intro Lam hLam1 hLam2 Ω _ P _ a bs e1 e2 e3 e4 e5 kit hkit run n hRun hIH ω hω z hgood
  set p : ConstructionParams d := ⟨K, E, α, S, η, Lam⟩ with hp
  set X := realize a bs with hX
  set c := RepairCtx.ofRun p (good p kit run) run ω with hc
  have hτ : 0 < p.K.tau p.α := p.K.tau_pos p.S.one_lt_alpha
  have hη1 : p.η ≤ 1 := hη.trans (min_le_left _ _)
  have hηc : p.η ≤ p.K.cEff ^ 2 / 16 := hη.trans (min_le_right _ _)
  have hcontrast : p.Lam ≤ 1 + p.K.cEff ^ 2 / 16 := by
    change Lam ≤ 1 + K.cEff ^ 2 / 16
    exact hLam2.trans (add_le_add le_rfl hηc)
  obtain ⟨hC, hV, hfar, hradA⟩ := energyA_bounds p Cu CI CE CG Crad hCrad.le hLam1 hcontrast hη1
  have hRunn : IsRunUpTo p kit P X run n := isRunUpTo_of_succ hRun
  have hIHn := hIH n le_rfl
  have hupdstep : ∀ ω', InRealizationSpace p.Lam ω' →
      updateStepRel p kit (good p kit run) run n ω' :=
    fun ω' hω' => (hRun.step n (Nat.lt_succ_self n) ω' hω').1
  have hsigma := hsig Lam hLam1 hLam2 Ω P a bs e1 e2 e3 e4 e5 kit hkit run n hRunn hIHn
    (hRun.sigma_succ n (Nat.lt_succ_self n))
  have hcontr := hcon Lam hLam1 hLam2 Ω P a bs e1 e2 e3 e4 e5 kit hkit run n hRun hIHn ω hω z
    hgood
  have hrecords := hrec Lam hLam1 hLam2 Ω P a bs e1 e2 e3 e4 e5 kit hkit run n hRun hIH ω hω
    c rfl
  have hupdate := (hupd Lam hLam1 hLam2 Ω P a bs e1 e2 e3 e4 e5 kit hkit run n hRunn hIH
    hupdstep).2.2.2 ω hω
  obtain ⟨_, _, hskew', hchi, hAB, hoff, hcoeff⟩ := hupdate
  have hadmn : ∀ m ≤ n, IsAdmissibleHierarchy p.S m (c.st m).labels ∧
      LabelCountFive p.S (c.st m).labels := fun m hm => (hIH m hm).h2 ω hω
  have hD : StageData p kit P X run ω n z Cu CI := by
    refine
      { realize := hω
        good_next := hgood
        isRun := hRun
        ind := hIH
        sigma_next := hsigma.2 hIH
        sigma_log := hsigma.1
        admissible := hrecords.2.2.2.1
        count := hrecords.2.2.2.2.1
        diam := hrecords.2.1 z hgood
        residual_next := (hrecords.2.2.1 z hgood).2.1
        candidates := ?_
        upd_pos := hchi
        upd_skew := hskew'
        upd_near := hAB
        upd_off := hoff
        upd_coeff := hcoeff
        cut := ?_
        unit := ?_
        sweep_skew := ?_
        groups := ?_
        caps := fun h8 => (hcap Lam hLam1 hLam2 n h8).2.1
        installed_all := ?_ }
    · intro m hm
      have hmn : m ≤ n := by omega
      refine ⟨p.S.r m ^ (2.1 * p.K.tau p.α) * p.S.r (m + 1 - 9),
        mul_pos (Real.rpow_pos_of_pos (scale_r_pos p.S m) _) (scale_r_pos p.S _),
        fun h9 α hα => ?_⟩
      have h8 : 8 ≤ m := by omega
      obtain ⟨hadm, hcount⟩ := hadmn m hmn
      have hsz := (hsiz Lam hLam1 hLam2 c rfl m h8 hadm hcount).2.1 α hα
      have his := (hiso Lam hLam1 hLam2 c rfl m h8 hadm hcount).2.1 α hα
      refine ⟨hsz.1, ?_, fun α' hα' hne => his α' hα' hne⟩
      have h1 : p.S.r m ^ (-(2.25 * p.K.tau p.α)) * p.S.r (m + 1) ≤
          p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1) := by
        have h := oldRadius_mono p.S (k := m + 1) (n := n + 1) (by omega) (by omega)
        simpa only [Nat.add_sub_cancel] using h
      have h2 : p.S.r n ^ (-(2.25 * p.K.tau p.α)) * p.S.r (n + 1) ≤ rBar p n := by
        have hr := scale_r_pos p.S n
        have h := mul_le_mul_of_nonneg_left (scale_T_bounds (p := p) hS n).2
          (Real.rpow_nonneg hr.le (-(2.25 * p.K.tau p.α)))
        refine h.trans ?_
        have h3 : p.S.r n ^ (-(2.25 * p.K.tau p.α)) *
            (3 * p.S.r n ^ (p.K.tau p.α / 2) * p.S.r n) =
            3 * p.S.r n ^ (1 - 1.75 * p.K.tau p.α) := by
          calc _ = 3 * (p.S.r n ^ (-(2.25 * p.K.tau p.α)) *
                p.S.r n ^ (p.K.tau p.α / 2) * p.S.r n ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = _ := by
                rw [← Real.rpow_add hr, ← Real.rpow_add hr]
                congr 2
                ring
        exact h3.le
      have h4 := hsz.2.2
      have hb := rBar_pos p n
      linarith only [h4, h1, h2, hb]
    · intro γ hγ
      have h8 : 8 ≤ n := by
        have h9 : 9 ≤ n + 1 := hγ.1
        omega
      obtain ⟨hadm, hcount⟩ := hadmn n le_rfl
      have h := (hcut Lam hLam1 hLam2 c rfl n h8 hadm hcount).2 γ hγ
      exact ⟨h.2.1, fun w x hx => h.2.2.2.1 kit w x hx⟩
    · intro γ hγ w hw
      have h8 : 8 ≤ n := by
        have h9 : 9 ≤ n + 1 := hγ.1
        omega
      have h := ((hun Lam hLam1 hLam2 Ω P a bs e1 e2 e3 e4 e5 kit hkit hcS run n h8 hRunn hIH
        hupdstep ω hω c rfl γ hγ).2.2 w.u w.du hw.1 hw.2.1)
      exact ⟨h.2.1, h.2.2.2⟩
    · intro γ hγ w hw x hx
      have h8 : 8 ≤ n := by
        have h9 : 9 ≤ n + 1 := hγ.1
        omega
      obtain ⟨hadm, hcount⟩ := hadmn n le_rfl
      have hpair := (hcut Lam hLam1 hLam2 c rfl n h8 hadm hcount).1
      have hinput := (((hsw Lam hLam1 hLam2 Ω P a bs e1 e2 e3 e4 e5 kit hkit run n h8 hRunn
        hIH hupdstep ω hω).1 γ hγ).2 w hw).1
      have hspec := hkit.2.2.2.2.2.1 (hSt E η Lam) n
      have hconcl := (hspec.1 _ _ hpair γ.center (1.50 * γ.radius)
        (SweepDomain.inward (1.8 * γ.radius)) _).1 _ hinput
      obtain ⟨_, _, _, _, _, hskew, _⟩ := hconcl
      exact hskew x hx
    · intro γ hγ
      have h8 : 8 ≤ n := by
        have h9 : 9 ≤ n + 1 := hγ.1
        omega
      obtain ⟨hadm, hcount⟩ := hadmn n le_rfl
      have hsz := hsiz Lam hLam1 hLam2 c rfl n h8 hadm hcount
      have his := hiso Lam hLam1 hLam2 c rfl n h8 hadm hcount
      have hg : γ ∈ c.groups (c.activeAfter n) n := hγ.2.1
      have hmem := (group_members c n hg).2
      refine ⟨(hsz.2.2 γ hg).2.1, fun co hco => ⟨?_, hsz.1 co (hmem co hco)⟩,
        (his.2.2.2.2.2 γ hg).1, (his.2.2.2.2.2 γ hg).2,
        fun γ' hγ' hne => his.2.2.1 γ hg γ' hγ'.2.1 hne⟩
      refine cores_radius_nonneg c n (c.activeAfter n) (fun q hq y r hball => ?_)
        (fun β hβ => (hadm.1.1 β hβ).1.le) co (hmem co hco)
      have hrec : c.IsRecord q := by
        have h : ∀ m, ∀ q ∈ c.activeAfter m, c.IsRecord q := by
          intro m
          induction m with
          | zero => exact fun q hq => hq.2
          | succ m ih =>
            intro q hq
            rw [RepairCtx.activeAfter] at hq
            rcases hq with hq | hq
            · exact hq.2
            · exact ih q hq.1
        exact h n q hq
      obtain ⟨x, _, hs⟩ := hrec.1
      have hx : x ∈ (q.sites : Set (PDE.Vec d)) := hs.symm ▸ Relation.ReflTransGen.refl
      have hxc : x ∈ c.cluster q := by
        refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
        change PDE.vecEuclideanNorm (x - x) < c.bRad q.date
        rw [sub_self, PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl]
        exact bRad_pos hd q.date
      exact (PDE.vecEuclideanNorm_nonneg _).trans (hball.1 hxc)
    · intro h8 w hw
      have h := hin Lam hLam1 hLam2 Ω P a bs e1 e2 e3 e4 e5 kit hkit run n h8 hRun hIH ω hω
        c rfl w hw
      exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, fun x => (h.2.2.2.2.2.2.2 x).2⟩
  have hF : FacesInstance CE CG p.S := by
    intro m H hH y ℓ hℓ IQ hIQ hdet ρ hρ t₁ t₂ ht1 ht12 ht2 hgap a' hnear
    exact ⟨hE m H hH y ℓ hℓ IQ hIQ hdet ρ hρ t₁ t₂ ht1 ht12 ht2 hgap a' hnear,
      fun hcnt u v A' hA' φ g hg hen U V hsum hflux =>
        (hFg m H hH y ℓ hℓ IQ hIQ hdet ρ hρ t₁ t₂ ht1 ht12 ht2 hgap a' hnear hcnt u v A' hA'
          φ g hg hen U V hsum hflux).2.2⟩
  refine ⟨fun y hy => ?_, fun k hk1 hk2 y hy hdisj => ?_⟩
  · exact hD.excess_next hd hG hS hC hV hF hM hL y hy (hcontr y hy)
  · exact hD.excess_prev hd hG hS hC hV hfar hCrad.le hradA hrad' hF hM hL hk1 hk2 y hy hdisj

end IsotropicDrift.Construction

end
