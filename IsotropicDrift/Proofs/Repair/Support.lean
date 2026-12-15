/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Proofs.Merge.Repair

/-!
# Disjoint repair balls and pointwise finite installation support

The candidate ancestry finiteness theorem is supplied by `Proofs.Merge.Repair`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Repair balls of distinct groups are disjoint (Section 13, from isolation
`|x_γ - x_γ'| > 4(R_rep + R_rep')`), so every `x` lies in at most one `W_γ`; this gives the finite
support of `g_all`, `h^add_all`, `Σ 𝐫_γ`. -/
theorem repairBall_disjoint :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      (c.groups (c.activeAfter n) n).PairwiseDisjoint repairBall := by
  unfold ForParameters EventuallyDim EventuallyScales
  iterate 8
    apply Filter.Eventually.of_forall
    intro
  intro K _ _ _ _ _ E _ _ _ α _ _
  iterate 2
    apply Filter.Eventually.of_forall
    intro
  intro S _ Lam _ _ c _ n _ _ _
  exact c.groups_pairwiseDisjoint_repairBall (c.activeAfter n) n

/-- The set of groups with `g_γ x ≠ 1` has at most one element for each point, so the
finite products and sums of `d.install` have finite support. -/
theorem install_finite_support (c : RepairCtx d) (n : ℕ)
    (w : GroupBall d → InstallWitness d) (hdisj : ∀ γ ∈ c.admitted n, ∀ γ' ∈ c.admitted n,
      γ ≠ γ' → Disjoint (repairBall γ) (repairBall γ')) (x : PDE.Vec d) :
    {γ ∈ c.admitted n | c.gGroup n γ (w γ) x ≠ 1}.Finite := by
  classical
  have mem_repairBall (γ : GroupBall d) (h : c.gGroup n γ (w γ) x ≠ 1) :
      x ∈ repairBall γ := by
    by_contra hx
    exact h (by simp only [RepairCtx.gGroup, ite_eq_right hx])
  apply Set.Subsingleton.finite
  rintro γ ⟨hγ, hγx⟩ γ' ⟨hγ', hγ'x⟩
  by_contra hne
  exact Set.disjoint_left.mp (hdisj γ hγ γ' hγ' hne)
    (mem_repairBall γ hγx) (mem_repairBall γ' hγ'x)

end IsotropicDrift.Construction
