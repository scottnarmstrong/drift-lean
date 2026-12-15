/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Events
public import IsotropicDrift.Construction.StepRel
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.MeanMatrix
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Locality
public import IsotropicDrift.Frozen.Defs.IsW1pLocWithGrad
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
public import IsotropicDrift.Frozen.Defs.TriadicCube
public import IsotropicDrift.Frozen.Defs.ScaleParametersStage
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsUpsilon
public import IsotropicDrift.Frozen.Defs.ExcessAtMost
public import IsotropicDrift.Frozen.Defs.AvgLpNorm

/-!
# The run relation and the induction hypothesis `𝒮(n)` (Section 3, Section 6)

`IsRun` says that `run` is the construction: the initial state, the reference scalars `σ_n`, and
step `n` (`stepRel`) on every realization of the realization space. `InductionHypothesis` is
`𝒮(n)` (H1)–(H6). The construction is a relation because step `n` is only well posed under
`𝒮(n)`; its existence and uniqueness are `exists_run` and `run_unique`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- `σ = σ_*(𝔼 A)` for the coarse-grained matrices `A(ω)` of `c(ω)` on `Q` (Section 3, Section 4). -/
def IsMeanReferenceScalar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Q : Set (PDE.Vec d))
    (c : Ω → PDE.Vec d → PDE.Mat d) (σ : ℝ) : Prop :=
  ∃ X : Mat2 d, IsMeanCoarseGrained P Q c X ∧ IsReferenceScalar X σ

/-- The next reference scalar, determined by the stage-`n` state and `σ_n`
(Section 3, Section 4, Section 6). -/
def IsStepReferenceScalar (p : ConstructionParams d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Realization d) (run : Run d) (n : ℕ) : Prop :=
  IsMeanReferenceScalar P (cube 0 (p.S.r (n + 1)))
    (fun ω => cubeCoeff p.K (holes p (run.state n (X ω)).labels) (run.state n (X ω)) (X ω)
      (run.sigma n) (cube 0 (p.S.r (n + 1)))) (run.sigma (n + 1))

/-- `run` is the construction for the parameters `p`, the kit and the environment `X` on `(Ω, P)`
(`d.state`(ii)): initial state, reference scalars, and step `n` on every realization of the
realization space; the trivial state elsewhere. -/
structure IsRun (p : ConstructionParams d) (kit : Kit d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Realization d) (run : Run d) : Prop where
  state_zero : ∀ ω, run.state 0 ω = State.initial
  sigma_zero : IsMeanReferenceScalar P (triadicCube d (p.S.m 0)) (fun ω => (X ω).a) (run.sigma 0)
  sigma_succ : ∀ n, IsStepReferenceScalar p P X run n
  step : ∀ n ω, InRealizationSpace p.Lam ω → stepRel p kit (good p kit run) run n ω
  off : ∀ n ω, ¬ InRealizationSpace p.Lam ω →
    run.state (n + 1) ω = State.initial ∧ run.upd n ω = FieldPair.one ∧
      ∀ ν, run.subResid n ω ν =ᵐ[volume] 0
  representative : ∀ n ω, (run.state n ω).fields.IsRepresentative ∧ (run.upd n ω).IsRepresentative

/-- A run through stage `N` (Section 6): states and reference scalars through
`N`, and only the updates and installations of steps `n < N`. The later coordinates of
`run` serve no purpose in the construction of this prefix. -/
structure IsRunUpTo (p : ConstructionParams d) (kit : Kit d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Realization d) (run : Run d) (N : ℕ) : Prop where
  state_zero : ∀ ω, run.state 0 ω = State.initial
  sigma_zero : IsMeanReferenceScalar P (triadicCube d (p.S.m 0)) (fun ω => (X ω).a) (run.sigma 0)
  sigma_succ : ∀ n < N, IsStepReferenceScalar p P X run n
  step : ∀ n < N, ∀ ω, InRealizationSpace p.Lam ω → stepRel p kit (good p kit run) run n ω
  off : ∀ n < N, ∀ ω, ¬ InRealizationSpace p.Lam ω →
    run.state (n + 1) ω = State.initial ∧ run.upd n ω = FieldPair.one ∧
      ∀ ν, run.subResid n ω ν =ᵐ[volume] 0
  state_representative : ∀ n ≤ N, ∀ ω, (run.state n ω).fields.IsRepresentative
  upd_representative : ∀ n < N, ∀ ω, (run.upd n ω).IsRepresentative

/-- Restrict a run to the steps already constructed at stage `N` (Section 6). -/
theorem IsRun.upTo {p : ConstructionParams d} {kit : Kit d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Realization d} {run : Run d}
    (h : IsRun p kit P X run) (N : ℕ) : IsRunUpTo p kit P X run N where
  state_zero := h.state_zero
  sigma_zero := h.sigma_zero
  sigma_succ := fun n _ => h.sigma_succ n
  step := fun n _ => h.step n
  off := fun n _ => h.off n
  state_representative := fun n _ ω => (h.representative n ω).1
  upd_representative := fun n _ ω => (h.representative n ω).2

/-- A common run assignment satisfying every finite prefix satisfies the run relation
(Section 6). -/
theorem isRun_iff_forall_upTo {p : ConstructionParams d} {kit : Kit d} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} :
    IsRun p kit P X run ↔ ∀ N, IsRunUpTo p kit P X run N := by
  constructor
  · exact IsRun.upTo
  · intro h
    refine ⟨(h 0).state_zero, (h 0).sigma_zero, ?_, ?_, ?_, ?_⟩
    · intro n
      exact (h (n + 1)).sigma_succ n (Nat.lt_succ_self n)
    · intro n
      exact (h (n + 1)).step n (Nat.lt_succ_self n)
    · intro n
      exact (h (n + 1)).off n (Nat.lt_succ_self n)
    · intro n ω
      exact ⟨(h n).state_representative n le_rfl ω,
        (h (n + 1)).upd_representative n (Nat.lt_succ_self n) ω⟩

/-- `𝔼[sup_{z+□₀} ρ^Υ + sup_{z+□₀} ρ^{-Υ}]` (H6). -/
noncomputable def densityMomentAt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Ω → PDE.Vec d → ℝ) (Υ : ℕ) (z : Fin d → ℤ) : ℝ≥0∞ :=
  ∫⁻ ω, (⨆ x ∈ cube (latticePoint z) 1, ENNReal.ofReal (ρ ω x ^ Υ)) +
    ⨆ x ∈ cube (latticePoint z) 1, ENNReal.ofReal ((ρ ω x)⁻¹ ^ Υ) ∂P

/-- The clauses (s), (a), (b) of (H4) at the site `z`, for the stage-`n` state `st`. -/
def GoodEventBounds (p : ConstructionParams d) (D : Set (Hole d)) (n : ℕ) (σ : ℝ) (st : State d)
    (ω : Realization d) (z : Fin d → ℤ) : Prop :=
  let r := p.S.r n
  let e := st.residual ω (p.S.m n)
  let mat := pendingMaterial D st.pending
  -- (s) the seal of the holes
  (∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
      x ∈ cube (latticePoint z) (32 * r) ∩ ((⋃ h ∈ D, h.carrier) \ mat) → e x = 0) ∧
  -- (a) the excess at the three sides `r_n, r_{n-1}, r_{n-2}`
  (∀ k : ℕ, k ≤ 2 → ∀ y : Fin d → ℤ,
      cube (latticePoint y) (p.rShifted (n + 2 - k)) ⊆ cube (latticePoint z) (4 * r) →
      (k = 0 ∨ Disjoint (cube (latticePoint y) (p.rShifted (n + 2 - k)))
        (continuingMaterial D st.pending ((n : ℤ) - k))) →
      ExcessAtMost (cube (latticePoint y) (p.rShifted (n + 2 - k)))
        (cubeCoeff p.K D st ω σ (cube (latticePoint y) (p.rShifted (n + 2 - k)))) σ
        (p.epsLadder n k)) ∧
  -- (b) the residual off the pending material
  ∀ x : PDE.Vec d, cube x r ⊆ cube (latticePoint z) (4 * r) →
    ENNReal.ofReal r * avgLpNorm (2 * d : ℕ) (cube x r)
        (matᶜ.indicator fun y => PDE.vecEuclideanNorm (e y)) ≤
      ENNReal.ofReal (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ)))

/-- The induction hypothesis `𝒮(n)` (`d.induction`, Section 3) for a run. -/
structure InductionHypothesis (p : ConstructionParams d) (kit : Kit d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Realization d) (run : Run d) (n : ℕ) :
    Prop where
  /-- (H1) local rule: the state with reach `12 r_n`, the good events with reach `30 r_n`. -/
  h1_state : IsLocalState p.Lam (p.S.m n) (12 * p.S.r n) (run.state n) ∧
    IsShiftCovariantState (run.state n) ∧ IsPermCovariantState (run.state n)
  h1_events : IsLocalEvents p.Lam (p.S.m n) (30 * p.S.r n) (good p kit run n) ∧
    IsCovariantEvents (good p kit run n)
  /-- (H2) geometry. -/
  h2 : ∀ ω, InRealizationSpace p.Lam ω →
    IsAdmissibleHierarchy p.S n (run.state n ω).labels ∧
      LabelCountFive p.S (run.state n ω).labels
  /-- (H3) bounds off the holes. -/
  h3_sigma : |run.sigma n - 1| ≤ 2 * p.K.cEff
  h3 : ∀ ω, InRealizationSpace p.Lam ω →
    IsW1pLocWithGrad (2 * d : ℕ) (run.state n ω).fields.rho (run.state n ω).fields.drho ∧
    (∀ i j, IsW1pLocWithGrad (2 * d : ℕ) (fun x => (run.state n ω).fields.h x i j)
      ((run.state n ω).fields.dh i j)) ∧
    (∀ x, 0 < (run.state n ω).fields.rho x) ∧
    (∀ x, ((run.state n ω).fields.h x).transpose = -(run.state n ω).fields.h x) ∧
    ∀ᵐ x ∂(volume : Measure (PDE.Vec d)), x ∉ removedSet p n (run.state n ω).labels →
      ∀ ξ : PDE.Vec d,
        PDE.vecEuclideanNorm (PDE.matVecMul ((run.state n ω).fields.h x) ξ) ≤
          (p.K.cEff / 2 * (1 - 2 ^ (-((n : ℝ) + 1))) - |(run.state n ω).fields.rho x - 1|) *
            PDE.vecEuclideanNorm ξ
  /-- (H4) on the good events. -/
  h4 : ∀ ω, InRealizationSpace p.Lam ω → ∀ z, good p kit run n z ω →
    GoodEventBounds p (holes p (run.state n ω).labels) n (run.sigma n) (run.state n ω) ω z
  /-- (H5) probability. -/
  h5 : ∀ z, P {ω | ¬ good p kit run n z (X ω)} ≤
    ENNReal.ofReal (Real.exp (-((p.S.m n : ℝ) ^ 2)))
  /-- (H6) moments. -/
  h6 : ∀ z, densityMomentAt P (fun ω => (run.state n (X ω)).fields.rho) (p.K.upsilon p.α) z ≤
    ENNReal.ofReal (4 * 2 ^ p.K.upsilon p.α)


/-- (H4)(s) at stage `n` and the site `z`: `e_n = 0` a.e. on `(z + 32 r_n □₀) ∩ (⋃𝒟_n ∖ ⋃𝒫_n)`;
the clause of `GoodEventBounds`, repeated because `p.records`(iii) asks for (s) and (b) only. -/
def SealAt (p : ConstructionParams d) (D : Set (Hole d)) (n : ℕ) (st : State d)
    (ω : Realization d) (z : Fin d → ℤ) : Prop :=
  ∀ᵐ x ∂(volume : Measure (PDE.Vec d)),
    x ∈ cube (latticePoint z) (32 * p.S.r n) ∩
      ((⋃ h ∈ D, h.carrier) \ pendingMaterial D st.pending) → st.residual ω (p.S.m n) x = 0

/-- (H4)(b) at stage `n` and the site `z`: `r_n ‖1_{ℝ^d∖⋃𝒫_n} e_n‖_{L̲^{2d}(Q)} ≤ ε_n L_n^{-5/4}` on
cubes `Q = x + r_n □₀ ⊆ z + 4 r_n □₀`. -/
def ResidualBoundAt (p : ConstructionParams d) (D : Set (Hole d)) (n : ℕ) (st : State d)
    (ω : Realization d) (z : Fin d → ℤ) : Prop :=
  ∀ x : PDE.Vec d, cube x (p.S.r n) ⊆ cube (latticePoint z) (4 * p.S.r n) →
    ENNReal.ofReal (p.S.r n) * avgLpNorm (2 * d : ℕ) (cube x (p.S.r n))
        ((pendingMaterial D st.pending)ᶜ.indicator fun y =>
          PDE.vecEuclideanNorm (st.residual ω (p.S.m n) y)) ≤
      ENNReal.ofReal (p.S.eps n * p.S.bigL n ^ (-(5 / 4 : ℝ)))


end IsotropicDrift.Construction

end
