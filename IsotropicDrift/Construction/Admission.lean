/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.ScaleFormulas
public import IsotropicDrift.Construction.GeometryInterface
public import IsotropicDrift.Construction.Merge
public import IsotropicDrift.Construction.State
public import IsotropicDrift.Construction.Constants
public import IsotropicDrift.Construction.Configurations
public import IsotropicDrift.Construction.Realization
public import IsotropicDrift.Frozen.Defs.GaugedDrift
public import IsotropicDrift.Frozen.Defs.GaugedCoeff
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta1
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsDelta
public import IsotropicDrift.Frozen.Defs.DimensionalConstantsTau
public import IsotropicDrift.Frozen.Defs.ScaleParametersM
public import IsotropicDrift.Frozen.Defs.ScaleParametersR
public import IsotropicDrift.Frozen.Defs.ScaleParametersCapN
public import IsotropicDrift.Frozen.Defs.ScaleParametersMShifted
public import PDEFoundation.Sobolev.W1p.Local
public import Mathlib.Data.Set.Card
public import IsotropicDrift.Construction.MergeFun
public import IsotropicDrift.Construction.RepairBasics
public import IsotropicDrift.Frozen.Defs.Cube
public import Mathlib.Topology.Connected.Basic

/-!
# Repair, part 2: cores, candidates, groups, admission, mask, pending family (Section 13)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

namespace RepairCtx

variable (c : RepairCtx d)

/-- The `ℋ_n` ball `B̄_{6 r̂_β}(x_β)` of a label, weight one, ancestry `{β}` tagged as a label (Section 13). -/
noncomputable def labelBall (β : Label d) : CoreBall d :=
  ⟨β.center, 6 * (cRad d * β.radius), 1, {Sum.inr β}⟩

/-- Inputs of the first core merge (Section 13): the balls `B̄_{2.3 r'_q}(y_q)` of the records `q` with
`t - 9 ≤ h_q ≤ t - 5` active after output `n` (here `A` is the family of those active records),
weight one, ancestry `{q}`. -/
def coreInputs (A : Set (Record d)) (n : ℕ) : Set (CoreBall d) :=
  {b | ∃ q ∈ A, n + 1 ≤ q.date + 9 ∧ q.date + 5 ≤ n + 1 ∧
    ∃ (y : PDE.Vec d) (r : ℝ), c.IsLeastBallOf q y r ∧ b = ⟨y, 2.3 * r, 1, {Sum.inl q}⟩}

/-- The absorption step for generation `k` (Section 13): merge the current balls (all reset to weight
one) with the balls `B̄_{6 r̂_β}(x_β)`, `β ∈ ℋ_n` of generation `k`, at separation `6` and cap
`6·3^d(20 + N_{t+3})`, keeping the outputs whose ancestry contains a record (a `Sum.inl`). -/
noncomputable def absorb (n k : ℕ) (cur : Set (CoreBall d)) : Set (CoreBall d) :=
  {b ∈ mergeOutput 6 (c.p.capW1 n)
      ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' cur ∪
        {b | ∃ β ∈ (c.st n).labels, β.generation = k ∧ b = labelBall β}) | ∃ q : Record d, Sum.inl q ∈ b.ancestry}

/-- The current balls after `i` absorption steps, `k = max(9, n-3), …`. -/
noncomputable def coresAfter (c : RepairCtx d) (A : Set (Record d)) (n : ℕ) :
    ℕ → Set (CoreBall d)
  | 0 => mergeOutput 6 (c.p.capW0 n) (c.coreInputs A n)
  | i + 1 => c.absorb n (max 9 (n - 3) + i) (coresAfter c A n i)

/-- The cores `B̄_{r_core}(y)` (Section 13): the current balls after the steps `k = max(9, n-3), …, n`
(`n + 1 - max(9, n-3)` steps; none if the range is empty). -/
noncomputable def cores (A : Set (Record d)) (n : ℕ) : Set (CoreBall d) :=
  c.coresAfter A n (n + 1 - max 9 (n - 3))

/-- The concentric balls of radii `max{r^{2.1τ} r_{t-9}, r^{.20τ} r_core}` about the cores, weight
one, ancestry the core (Section 13). -/
noncomputable def candInputs (A : Set (Record d)) (n : ℕ) : Set (CandBall d) :=
  {b | ∃ co ∈ c.cores A n, b = ⟨co.center,
    max (c.p.S.r n ^ (2.1 * c.p.K.tau c.p.α) * c.p.S.r (n + 1 - 9))
      (c.p.S.r n ^ (0.20 * c.p.K.tau c.p.α) * co.radius), 1, {co}⟩}

/-- The candidates `α` (Section 13): the merge at separation `R_sep` and cap `W₀` of the concentric
balls; center `x_α`, radius `r̃_α` (`α.radius`); `r̂_α = C_rad r̃_α`. -/
noncomputable def candidates (A : Set (Record d)) (n : ℕ) : Set (CandBall d) :=
  mergeOutput c.p.K.rSep (c.p.capW0 n) (c.candInputs A n)

/-- The record `q`, active after output `n` (`q ∈ A`), with `h_q ≥ t - 4`, vetoes the candidate `α`
if `I_n(B_q(t))` meets `I_n(B_{6 r̂_α}(x_α))` (Section 13). -/
def Vetoes (A : Set (Record d)) (n : ℕ) (q : Record d) (α : CandBall d) : Prop :=
  q ∈ A ∧ n + 1 ≤ q.date + 4 ∧ ∃ B, c.IsBase q (n + 1) B ∧
    (c.regionAt n B ∩ c.regionAt n (eBall α.center (6 * (cRad d * α.radius)))).Nonempty

/-- The balls `B̄_{2 L^{-1/4} T}(x_α)` of the qualifying candidates that no record vetoes, weighted
by their numbers of cores (Section 13); empty at outputs `t ≤ 8` (Section 13). -/
noncomputable def groupInputs (A : Set (Record d)) (n : ℕ) : Set (GroupBall d) :=
  {b | 9 ≤ n + 1 ∧ ∃ α ∈ c.candidates A n, Qualifies n α ∧ (¬ ∃ q, c.Vetoes A n q α) ∧
    b = ⟨α.center, 2 * c.p.S.bigL n ^ (-(1 / 4 : ℝ)) * c.p.S.r (n + 1), α.ancestry.ncard, {α}⟩}

/-- The groups: the merge at separation `4` and cap `W₀` (Section 13). -/
noncomputable def groups (A : Set (Record d)) (n : ℕ) : Set (GroupBall d) :=
  mergeOutput 4 (c.p.capW0 n) (c.groupInputs A n)

/-- `φ_α = min{1, (3.92 r̂_α - dist_n(·, x_α))_+ / (.42 r̂_α)}` with `dist_n` the quotient distance
for the balls `B̄_{4 r̂_β}(x_β)`, `β ∈ ℋ_n` (Section 13). -/
noncomputable def phi (n : ℕ) (α : CandBall d) (x : PDE.Vec d) : ℝ :=
  min 1 (max (3.92 * (cRad d * α.radius) - distN c.p (c.st n).labels x α.center) 0 /
    (0.42 * (cRad d * α.radius)))

/-- `θ_γ = 1 - ∏_{α ∈ γ} (1 - φ_α)` (Section 13); the product is over the finitely many candidates of
`γ`. -/
noncomputable def theta (n : ℕ) (γ : GroupBall d) (x : PDE.Vec d) : ℝ :=
  1 - ∏ᶠ α ∈ γ.ancestry, (1 - c.phi n α x)

/-- The incoming residual `e'_t = aᵗ∇ρ'_t + ρ'_t b_{m_t} - ∇·h'_t` of the updated pair,
`t = n + 1` (`e.prop.update`). -/
noncomputable def eNew (n : ℕ) : PDE.Vec d → PDE.Vec d :=
  (c.upd n).residual c.ω (c.p.S.m (n + 1))

/-- The gauged coefficient `a'_t = ρ'_t a - h'_t` of the updated pair (`e.prop.update`). -/
noncomputable def aNew (n : ℕ) : PDE.Vec d → PDE.Mat d :=
  gaugedCoeff c.ω.a (c.upd n).rho (c.upd n).h

/-- (T1) for the group `γ` at output `t = n+1`: for each `h` with `t - 9 ≤ h ≤ t - 5` at most
`20 + N_{h+8}` records of date `h` have raw clusters meeting `x_γ + 3T□₀` (Section 13). -/
def T1 (n : ℕ) (γ : GroupBall d) : Prop :=
  ∀ h : ℕ, n + 1 ≤ h + 9 → h + 5 ≤ n + 1 →
    {q ∈ c.recordsOfDate h | (c.cluster q ∩ cube γ.center (3 * c.p.S.r (n + 1))).Nonempty}.encard ≤
      ((20 + c.p.S.capN (h + 8) : ℕ) : ℕ∞)

/-- (T2): `T^{1/2} ‖θ_γ e'_t‖_{L^{2d}(W_γ^ext)} ≤ 2 ε_t L_t^{-5/4}` (Section 13; unnormalized norm). -/
noncomputable def T2 (n : ℕ) (γ : GroupBall d) : Prop :=
  ENNReal.ofReal (c.p.S.r (n + 1) ^ (1 / 2 : ℝ)) *
      eLpNorm (fun x => PDE.vecEuclideanNorm (c.theta n γ x • c.eNew n x)) (2 * d : ℕ)
        (volume.restrict (coreExterior γ)) ≤
    ENNReal.ofReal (2 * c.p.S.eps (n + 1) * c.p.S.bigL (n + 1) ^ (-(5 / 4 : ℝ)))

/-- (T3): `θ_γ e'_t = 0` a.e. on `W_γ^ext ∩ 𝒦_n`, and every component of `𝒦_n` meeting
`B̄_{4 r_core,i}(y_i) ∖ B_{2 r_core,i}(y_i)` has diameter at most
`min{γ_*, r_{t-9}^{-.25τ}} r_core,i`, `γ_* = r_0^{-τ/4}` (Section 13, Section 7). -/
noncomputable def T3 (n : ℕ) (γ : GroupBall d) : Prop :=
  (∀ᵐ x ∂(volume.restrict (coreExterior γ ∩ oldObstacle c.p (c.st n).labels)),
      c.theta n γ x • c.eNew n x = 0) ∧
    ∀ co ∈ groupCores γ, ∀ x ∈ oldObstacle c.p (c.st n).labels ∩
        (closedEBall co.center (4 * co.radius) \ eBall co.center (2 * co.radius)),
      ∀ y ∈ connectedComponentIn (oldObstacle c.p (c.st n).labels) x,
        ∀ y' ∈ connectedComponentIn (oldObstacle c.p (c.st n).labels) x,
          PDE.vecEuclideanNorm (y - y') ≤
            min (gammaStar c.p.S)
              (c.p.S.r (n + 1 - 9) ^ (-(0.25 * c.p.K.tau c.p.α))) * co.radius

/-- The groups admitted at output `t = n + 1` given the family `A` of records active after output
`n`: none if `t ≤ 8`; otherwise the groups passing (T1)–(T3) (Section 13). -/
noncomputable def admittedWith (A : Set (Record d)) (n : ℕ) : Set (GroupBall d) :=
  {γ | 9 ≤ n + 1 ∧ γ ∈ c.groups A n ∧ c.T1 n γ ∧ c.T2 n γ ∧ c.T3 n γ}

/-- The records active after output `t` (Section 13): those of date `t`, and the records active after
output `t - 1` with `t < h_q + 9` that lie in the ancestry of no group admitted at `t`
(recursion on `t`; the groups admitted at `t` read only the records active after output `t - 1`). -/
noncomputable def activeAfter (c : RepairCtx d) : ℕ → Set (Record d)
  | 0 => c.recordsOfDate 0
  | n + 1 => c.recordsOfDate (n + 1) ∪
      staysFrom (activeAfter c n) n (c.admittedWith (activeAfter c n) n)

/-- The groups admitted at output `t = n + 1`. -/
noncomputable def admitted (n : ℕ) : Set (GroupBall d) := c.admittedWith (c.activeAfter n) n

/-- The records with `h_q ≤ n` active after output `t = n + 1`. -/
noncomputable def stays (n : ℕ) : Set (Record d) :=
  staysFrom (c.activeAfter n) n (c.admitted n)

/-- The mask `𝒫_n^- = ⋃_q I_n(B_q(t))` over the records `q` with `h_q ≤ n` active after output
`n` (Section 13). -/
def mask (n : ℕ) : Set (PDE.Vec d) :=
  {x | ∃ q ∈ c.activeAfter n, ∃ B, c.IsBase q (n + 1) B ∧ x ∈ c.regionAt n B}

/-- The candidates vetoed at `t = n + 1`, and the vetoing records (Section 13), for `t ≥ 9`. -/
def omissions (n : ℕ) : Set (PendingEntry d) :=
  {e | 9 ≤ n + 1 ∧ ∃ α ∈ c.candidates (c.activeAfter n) n, Qualifies n α ∧
    ∃ q, c.Vetoes (c.activeAfter n) n q α ∧
      e = ⟨PendingKind.omit, q, α.center, 6 * (cRad d * α.radius)⟩}

/-- The continuing records `(cont, q, B_q(t), ·)` of the records `q`, `h_q ≤ n`, active after
output `t` (Section 13). -/
def continuing (n : ℕ) : Set (PendingEntry d) :=
  {e | ∃ q ∈ c.stays n, ∃ (y : PDE.Vec d) (r : ℝ), c.IsLeastBallOf q y r ∧
    e = ⟨PendingKind.cont, q, y, (2.1 + 0.01 * (((n + 1 : ℕ) : ℝ) - q.date)) * r⟩}

/-- The pending family `𝒫_t`, `t = n + 1` (Section 13): continuing records and omissions. The regions
`I_t(B)` are computed from the holes of stage `t` by `pendingMaterial`. -/
def pendingNext (n : ℕ) : Set (PendingEntry d) := c.continuing n ∪ c.omissions n

/-- The new labels `(x_α, r̃_α, t)` of generation `t`: the candidates of the admitted groups
(Section 13). -/
def newLabels (n : ℕ) : Set (Label d) :=
  {β | ∃ γ ∈ c.admitted n, ∃ α ∈ γ.ancestry, β = ⟨α.center, α.radius, n + 1⟩}

/-- `𝒩_t = ⋃ B_{3.5 r̂_α}(x_α)` over the candidates of the admitted groups; empty for `t ≤ 8`
(Section 13). -/
def newRegion (n : ℕ) : Set (PDE.Vec d) :=
  ⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry, eBall α.center (3.5 * (cRad d * α.radius))

end RepairCtx

end IsotropicDrift.Construction

end
