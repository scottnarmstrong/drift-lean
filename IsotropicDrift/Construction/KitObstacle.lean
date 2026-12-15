/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitBumps

/-!
# Section 8: fixed obstacles, the constants `κ` and the operator kit (Section 8)

The operators of Section 8 are fixed choices whose construction the paper never uses; `Kit` holds them as function-valued fields and `KitSpec` (in `KitSpec.lean`) says what Section 8 states about them.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-! ### A2. The interface to the geometry -/

/-- The union of the open balls of a family of labels (centre, nominal/actual radius). -/
def ballsSet (Bs : Set (Label d)) : Set (PDE.Vec d) :=
  ⋃ β ∈ Bs, eBall β.center β.radius

/-- The fixed obstacle `K = closure K^{(t)}(𝓛)` with the given retained balls (d.obstacle(a),
Section 8). -/
def obstacleSet (Bs : Set (Label d)) : Set (PDE.Vec d) := closure (ballsSet Bs)

/-- The set `𝒲_i` of balls `Bs`: its union. (Section 7) -/
def dilatedSet (p : ConstructionParams d) (n : ℕ) (H : Set (Label d))
    (i : Fin 8) : Set (PDE.Vec d) :=
  ballsSet (dilatedBalls p n H i)

/-- `K` is a *fixed obstacle at stage `n`* (d.obstacle(a), Section 8): the retained balls of
`K^{(t)}(𝓛)` for an admissible hierarchy at stage `n`, an `A`-rescaled list with
`1 ≤ A ≤ 2 C_attach` and `1.05 ≤ t ≤ 2.50` (p.fixed, Section 7). -/
def IsFixedObstacleBalls (p : ConstructionParams d) (n : ℕ)
    (Bs : Set (Label d)) : Prop :=
  ∃ H : Set (Label d), IsAdmissibleHierarchy p.S n H ∧ ∃ (A t : ℝ) (L : Set (LBall d)),
    A ≤ 2 * cAttach d ∧ 1 ≤ A ∧ IsRescaledList H A L ∧ 1.05 ≤ t ∧ t ≤ 2.50 ∧ Bs = retainedLabels t L

/-- An *admissible pair* `K₁ ⊆ K₂` (d.obstacle(b), Section 8): the retained balls of
`K^{(t₁)}(𝓛)` and `K^{(t₂)}(𝓛)` for one list, `1.05 ≤ t₁ < t₂ ≤ 2.50`, `(t₂-t₁)/(2t₁) ≥ 1/50`. -/
def IsAdmissiblePairBalls (p : ConstructionParams d) (n : ℕ)
    (Bs₁ Bs₂ : Set (Label d)) : Prop :=
  ∃ H : Set (Label d), IsAdmissibleHierarchy p.S n H ∧ ∃ (A t₁ t₂ : ℝ) (L : Set (LBall d)),
    A ≤ 2 * cAttach d ∧ 1 ≤ A ∧ IsRescaledList H A L ∧ 1.05 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ 2.50 ∧
      1 / 50 ≤ (t₂ - t₁) / (2 * t₁) ∧ Bs₁ = retainedLabels t₁ L ∧ Bs₂ = retainedLabels t₂ L

/-- An *increasing pair at stage `n ≥ 8`* (d.obstacle(c), Section 8): `U = 𝒲_{i-1} ⊆ V = 𝒲_i`,
`1 ≤ i ≤ 7`, of p.enlargement built on an admissible hierarchy at stage `n + 1`; `Us`, `Vs` are
their balls. -/
def IsIncreasingPairBalls (p : ConstructionParams d) (n : ℕ)
    (Us Vs : Set (Label d)) : Prop :=
  8 ≤ n ∧ ∃ H : Set (Label d), IsAdmissibleHierarchy p.S (n + 1) H ∧ ∃ i : Fin 8, 1 ≤ i.val ∧
    ∃ i' : Fin 8, i'.val + 1 = i.val ∧ Us = dilatedBalls p n H i' ∧ Vs = dilatedBalls p n H i

/-- The number `C_0 = 20 √d 10^{10} C_rad` of p.clearing (Section 8). -/
noncomputable def cZero (d : ℕ) : ℝ := 20 * Real.sqrt d * 10 ^ 10 * cRad d

/-- The radius threshold `η_ext = (6000 √d C_0)^{-1}` of p.extension (Section 8). -/
noncomputable def etaExt (d : ℕ) : ℝ := (6000 * Real.sqrt d * cZero d)⁻¹

/-- The fixed bumps of the update (Section 11), followed by the bound and
thresholds of Section 8. The bumps precede every estimate that uses them.
One constant `C` serves all estimates of Section 8. -/
structure KitConstants (d : ℕ) where
  /-- The smooth radial mollifier used at all scales. -/
  mollifier : PDE.Vec d → ℝ
  mollifier_spec : MollifierSpec mollifier
  /-- The signed-permutation invariant partition profile used at all scales. -/
  partition : PDE.Vec d → ℝ
  partition_spec : PartitionSpec partition
  C : ℝ
  one_le_C : 1 ≤ C
  cStar : ℝ
  cStar_pos : 0 < cStar
  RStar : ℝ
  RStar_pos : 0 < RStar
  gStar : ℝ
  gStar_pos : 0 < gStar
  vStar : ℝ
  vStar_pos : 0 < vStar
  /-- The lower bounds on `m_{-2}` from Sections 7–8 (Section 7, A-parameters:38),
  depending only on the dimensional constants and `α`. -/
  mThr : DimensionalConstants d → ℝ → ℕ

/-- The standing assumptions of Section 8: `3 ≤ d`, `c_eff ≤ c_⋆`,
`R_sep/(2 C_rad C_attach) - 1 ≥ R_⋆`, `g ≤ g_⋆`, and `Σ_{k ≥ 9} r_{k-9}^{-dτ/8} ≤ v_⋆`,
together with the lower bound on `m_{-2}` (Section 7, A-parameters:38). -/
def KitConstants.Standing (κ : KitConstants d) (p : ConstructionParams d) :
    Prop :=
  3 ≤ d ∧ p.K.cEff ≤ κ.cStar ∧ κ.RStar ≤ p.K.rSep / (2 * cRad d * cAttach d) - 1 ∧
    gHole p.S ≤ κ.gStar ∧
    Summable (fun j : ℕ => p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8))) ∧
    (∑' j : ℕ, p.S.r j ^ (-((d : ℝ) * p.K.tau p.α / 8))) ≤ κ.vStar ∧
    κ.mThr p.K p.α ≤ p.S.mBase

/-! ## The operator kit (Section 8)

The operators of Section 8 are "fixed" choices whose construction the paper never uses. `Kit`
holds them as function-valued fields; `KitSpec` says exactly what Section 8 states about them
(one predicate per proposition), with the constants `C(d)`, `c_⋆, R_⋆, g_⋆, v_⋆` in
`KitConstants`, fixed first. A function-valued operator acts on *representatives*; its
specification is always up to a.e. equality and respects a.e. classes. -/

/-- The domain case of p.sweep: outward (`B' = ℝ^d`, `J = 0` off `B`) or inward
(`B' = B_{ρ'}(x₀)`) (Section 8). -/
inductive SweepDomain
  | outward
  | inward (ρ' : ℝ)

/-- The operators and fixed bumps of Section 8 and of its uses in Section 11. All objects that
depend on obstacles take the *retained balls with their generations* (`Set (Label d)`), which
is the data the paper says the operators depend on (Section 8). -/
structure Kit (d : ℕ) where
  /-- `L_A g` (p.clearing(i)): obstacle balls, `x_*`, `R`, `k`, `g`. -/
  lift : Set (Label d) → PDE.Vec d → ℝ → ℕ → (PDE.Vec d → ℝ) → PDE.Vec d → PDE.Vec d
  /-- `T u` (p.extension): obstacle balls, `u`. -/
  ext : Set (Label d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ
  /-- `Φ w` (p.fill(i)): labels `I`, cube `Ω`, `w`. -/
  fillPhi : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ
  /-- `ℒ Y` (p.fill(i)). -/
  fillL : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Vec d
  /-- `ℒ* Y` (p.fill(i)), the formal adjoint. -/
  fillLAdj : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Vec d
  /-- `Φ_D w` (p.fill(ii)): labels `I`, `D = D̂` or `U ∩ D̂`, `w`. -/
  fillComp : Set (Label d) → Set (PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → ℝ
  /-- `Q` of p.sweep: stage `n`, balls of `U`, of `V`, `x₀`, `ρ`, case, the active union `V_A`, `J`. -/
  sweepQ : ℕ → Set (Label d) → Set (Label d) → PDE.Vec d → ℝ → SweepDomain → Set (PDE.Vec d) →
    (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Mat d
  /-- `Θ` of p.sweep at stage `n`, with the same arguments as `sweepQ`. -/
  sweepTheta : ℕ → Set (Label d) → Set (Label d) → PDE.Vec d → ℝ → SweepDomain → Set (PDE.Vec d) →
    (PDE.Vec d → PDE.Vec d) → PDE.Vec d → PDE.Mat d
  /-- The current representative `q̂` of l.flattening(ii): `Ω`, the sampling balls `L_α` (with
  generations), the cutoffs `ζ_α`, `q`, `f`. -/
  currentRep : Set (PDE.Vec d) → Set (Label d) → (Label d → PDE.Vec d → ℝ) →
    (PDE.Vec d → PDE.Vec d) → (PDE.Vec d → ℝ) → PDE.Vec d → PDE.Vec d
  /-- The fixed smooth radial mollifier `Φ` of d.update (Section 11). -/
  mollifier : PDE.Vec d → ℝ
  /-- The fixed smooth partition profile `π` of the proof of p.update, Step 3 (Section 11). -/
  partition : PDE.Vec d → ℝ

/-- `a` is *near the identity off `K` on `Ω`* (d.obstacle(d), Section 8): `a ∈ L^∞(Ω)`, `σ ≥ c Id` on
`Ω` for some `c > 0`, and `|a - Id| ≤ 2 c_eff` a.e. on `Ω ∖ K`. -/
def NearIdentityOff (p : ConstructionParams d) (Ω K : Set (PDE.Vec d))
    (a : PDE.Vec d → PDE.Mat d) : Prop :=
  IsNearIdentityOff p.K.cEff Ω K a



end IsotropicDrift.Construction

end
