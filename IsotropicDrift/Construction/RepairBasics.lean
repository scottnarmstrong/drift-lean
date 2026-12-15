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
public import IsotropicDrift.Construction.OpNorm

/-!
# Repair, part 1: records, bases, raw clusters (Section 13)
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The history of the step `n → n + 1` at one realization: states and updated pairs of every
stage, the good events `𝒢_h(w)` at this realization. Step `n` reads only indices `≤ n`. -/
structure RepairCtx (d : ℕ) where
  p : ConstructionParams d
  ω : Realization d
  good : ℕ → (Fin d → ℤ) → Prop
  st : ℕ → State d
  upd : ℕ → FieldPair d
/-- Balls of cores (Section 13): the ancestry is tagged by the records (`Sum.inl`) and the labels
(`Sum.inr`) the ball comes from, so that all entries of one merge have nonempty, pairwise disjoint
ancestries (`IsMergeInput`). -/
abbrev CoreBall (d : ℕ) : Type := MBall d (Record d ⊕ Label d)

/-- A candidate: ancestry = its cores. -/
abbrev CandBall (d : ℕ) : Type := MBall d (CoreBall d)

/-- A group: ancestry = its candidates. -/
abbrev GroupBall (d : ℕ) : Type := MBall d (CandBall d)

/-- The base `B_{(2.1 + .01(t - h_q)) r'}(y)` of a record `q` at output `t`, for the least ball
`B̄_{r'}(y)` of its raw cluster (Section 13). -/
def recordBase (q : Record d) (t : ℕ) (y : PDE.Vec d) (r : ℝ) : Set (PDE.Vec d) :=
  eBall y ((2.1 + 0.01 * ((t : ℝ) - q.date)) * r)

/-- The cores of a group: the cores of its candidates. -/
def groupCores (γ : GroupBall d) : Set (CoreBall d) := ⋃ α ∈ γ.ancestry, α.ancestry

/-- The records in the ancestry of a group. -/
def groupRecords (γ : GroupBall d) : Set (Record d) :=
  {q | ∃ co ∈ groupCores γ, Sum.inl q ∈ co.ancestry}

/-- The repair ball `W_γ = B_{2 R_rep}(x_γ)` (Section 13). -/
def repairBall (γ : GroupBall d) : Set (PDE.Vec d) := eBall γ.center (2 * γ.radius)

/-- The core exterior `W_γ^ext = W_γ ∖ ⋃_i B̄_{r_{core,i}}(y_i)` (Section 13). -/
def coreExterior (γ : GroupBall d) : Set (PDE.Vec d) :=
  repairBall γ \ ⋃ co ∈ groupCores γ, closedEBall co.center co.radius

/-- The residual `aᵗ∇ρ + ρ b_m - ∇·h` of a pair at truncation level `m` (`e.an.en`). -/
def FieldPair.residual (F : FieldPair d) (ω : Realization d) (m : ℕ) : PDE.Vec d → PDE.Vec d :=
  gaugedDrift ω.a (ω.b m) F.rho F.drho F.dh

/-- A candidate qualifies if its ancestry contains a record of date `t - 9` (Section 13). -/
def Qualifies (n : ℕ) (α : CandBall d) : Prop :=
  ∃ co ∈ α.ancestry, ∃ q : Record d, Sum.inl q ∈ co.ancestry ∧ q.date + 9 = n + 1

/-- The records of `A` (active after output `n`) that are still active after output `n + 1`:
`t < h_q + 9` and `q` is in the ancestry of no group admitted at `t` (Section 13). -/
def staysFrom (A : Set (Record d)) (n : ℕ) (adm : Set (GroupBall d)) : Set (Record d) :=
  {q ∈ A | n + 1 < q.date + 9 ∧ ∀ γ ∈ adm, q ∉ groupRecords γ}

namespace ConstructionParams

/-- The cap `W₀ = 5(20 + N_{t+3})`, `t = n + 1` (Section 13). -/
noncomputable def capW0 (p : ConstructionParams d) (n : ℕ) : ℕ := 5 * (20 + p.S.capN (n + 1 + 3))

/-- The cap `W₁ = 6·3^d (20 + N_{t+3})` of the absorption merges (Section 13). -/
noncomputable def capW1 (p : ConstructionParams d) (n : ℕ) : ℕ :=
  6 * 3 ^ d * (20 + p.S.capN (n + 1 + 3))

end ConstructionParams

namespace RepairCtx

variable (c : RepairCtx d)

/-- The holes `𝒟_h = 𝒟(ℋ_h)`. -/
def holes (h : ℕ) : Set (Hole d) := _root_.IsotropicDrift.Construction.holes c.p (c.st h).labels

/-- The region `I_h(B)` of a set `B` (Section 13), with the holes of stage `h`. -/
def regionAt (h : ℕ) (B : Set (PDE.Vec d)) : Set (PDE.Vec d) := region (c.holes h) B

/-- `b_h = 66 √d r_h` (Section 13). -/
noncomputable def bRad (h : ℕ) : ℝ := 66 * Real.sqrt d * c.p.S.r h

/-- `A_h = 262 √d N_{h+8} r_h` (Section 13). -/
noncomputable def aRad (h : ℕ) : ℝ := 262 * Real.sqrt d * (c.p.S.capN (h + 8) : ℝ) * c.p.S.r h

/-- The failure sites of date `h` (Section 13): the bad sites `w ∈ ℤ^d` where `𝒢_h(w)` fails, and the
roots `x_D` of the holes `D ∈ 𝒟_h` that miss `⋃𝒫_h` and have `sup_D (ρ_h ∨ ρ_h⁻¹) > r_h^{δ₁}`
(the supremum exceeds the bound iff some point does). -/
def failureSites (h : ℕ) : Set (PDE.Vec d) :=
  {x | (∃ w : Fin d → ℤ, x = latticePoint w ∧ ¬ c.good h w) ∨
    ∃ D ∈ c.holes h, x = D.rootCenter ∧
      Disjoint D.carrier (pendingMaterial (c.holes h) (c.st h).pending) ∧
      ∃ y ∈ D.carrier, c.p.S.r h ^ c.p.K.delta1 c.p.α <
        max ((c.st h).fields.rho y) ((c.st h).fields.rho y)⁻¹}

/-- A set `S` of failure sites of date `h` generates a raw cluster (Section 13): it is a connected
component of the graph on the failure sites in which `x, x'` are adjacent iff the open balls
`B_{b_h}(x)`, `B_{b_h}(x')` intersect (`|x - x'| < 2 b_h`); connected components of a union of open
balls are exactly the unions along such chains. -/
def IsRawSites (h : ℕ) (S : Set (PDE.Vec d)) : Prop :=
  ∃ x₀ ∈ c.failureSites h, S = {x | Relation.ReflTransGen
    (fun a a' => a ∈ c.failureSites h ∧ a' ∈ c.failureSites h ∧
      PDE.vecEuclideanNorm (a - a') < 2 * c.bRad h) x₀ x}

/-- The raw cluster `K = ⋃_{x ∈ S} B_{b_h}(x)` of date `h` generated by the sites `S`. -/
def clusterSet (h : ℕ) (S : Set (PDE.Vec d)) : Set (PDE.Vec d) :=
  ⋃ x ∈ S, eBall x (c.bRad h)

/-- The raw cluster `K_q` of a record. -/
def cluster (q : Record d) : Set (PDE.Vec d) := c.clusterSet q.date q.sites

/-- `q` is a record (Section 13): a raw cluster of date `q.date` (given by its finite site set) with
`diam K ≤ A_h`. -/
def IsRecord (q : Record d) : Prop :=
  c.IsRawSites q.date (q.sites : Set (PDE.Vec d)) ∧
    ∀ y ∈ c.cluster q, ∀ y' ∈ c.cluster q, PDE.vecEuclideanNorm (y - y') ≤ c.aRad q.date

/-- The records of date `h`. -/
def recordsOfDate (h : ℕ) : Set (Record d) := {q | q.date = h ∧ c.IsRecord q}

/-- `B̄_{r}(y)` is the closed ball of least radius containing the raw cluster of `q`
(`B̄_{r'_q}(y_q)`, Section 13). -/
def IsLeastBallOf (q : Record d) (y : PDE.Vec d) (r : ℝ) : Prop :=
  IsMinEnclosingBall (c.cluster q) (y, r)

/-- `B` is the base `B_q(t)` of `q` at output `t` (Section 13). -/
def IsBase (q : Record d) (t : ℕ) (B : Set (PDE.Vec d)) : Prop :=
  ∃ (y : PDE.Vec d) (r : ℝ), c.IsLeastBallOf q y r ∧ B = recordBase q t y r

end RepairCtx

end IsotropicDrift.Construction

end
