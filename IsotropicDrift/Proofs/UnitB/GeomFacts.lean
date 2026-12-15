/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Install
public import IsotropicDrift.Construction.LabelCount
public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Frozen.Defs.IsAdmissibleHierarchy
import IsotropicDrift.Proofs.Repair.Caps
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.RepairConseq.Sizes
import IsotropicDrift.Proofs.RepairConseq.Isolation
import IsotropicDrift.Proofs.RepairConseq.OldRadii
import IsotropicDrift.Proofs.RepairConseq.NewGeneration
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# The geometric facts of the repair consequences

The conclusions of `repair_isolation`, `repair_sizes`, `old_radii`, `new_generation`,
`admission_mergeInputs` and `merge_caps` (Section 13) at one set of parameters, packaged for the
unit-trace instantiation. Only `capW0 ≤ Ccount * log r` is kept of the caps `(e.rep.caps)`.
-/

public section

open PDE Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The instantiated geometric consequences of the construction at one set of parameters. -/
structure RepairGeomFacts (p : ConstructionParams d) (Ccount : ℝ) : Prop where
  dim : 3 ≤ d
  caps : ∀ n : ℕ, 8 ≤ n → (p.capW0 n : ℝ) ≤ Ccount * Real.log (p.S.r n) ∧
    (2 * p.K.cShell) ^ p.capW0 n ≤ p.S.r n ^ (0.0005 * p.K.tau p.α)
  inputs : ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      let A := c.activeAfter n
      let u := max (2.3 * c.aRad (n + 1 - 5))
        (6 * p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n)
      IsMergeInput u (c.coreInputs A n) ∧
      (∀ i < n + 1 - max 9 (n - 3),
        let k := max 9 (n - 3) + i
        IsMergeInput ((28 : ℝ) ^ (p.capW0 n - 1 + i * (p.capW1 n - 1)) * u)
          ((fun b : CoreBall d => ({ b with weight := 1 } : CoreBall d)) '' c.coresAfter A n i ∪
            {b | ∃ β ∈ (c.st n).labels, β.generation = k ∧ b = RepairCtx.labelBall β})) ∧
      IsMergeInput
        (max (p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9))
          (p.S.r n ^ (0.20 * p.K.tau p.α) * p.S.r n ^ (1 - 1.97 * p.K.tau p.α)))
        (c.candInputs A n) ∧
      IsMergeInput (2 * p.S.bigL n ^ (-(1 / 4 : ℝ)) * p.S.r (n + 1)) (c.groupInputs A n)
  sizes : ∀ (c : RepairCtx d), c.p = p →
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
        γ.radius ≤ p.S.r n ^ (-(0.12 * p.K.tau p.α)) * p.S.r (n + 1))
  isolation : ∀ (c : RepairCtx d), c.p = p →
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
      (∀ γ ∈ c.groups (c.activeAfter n) n,
        (groupCores γ).encard ≤ p.capW0 n ∧ γ.ancestry.encard ≤ p.capW0 n)
  oldRadii : ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      ∀ β ∈ (c.st n).labels, ∀ α ∈ c.candidates (c.activeAfter n) n,
        cRad d * β.radius ≤ p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n ∧
        p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n ≤
          p.S.r n ^ (-(0.25 * p.K.tau p.α)) * α.radius
  newGen : ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
      ∀ γ ∈ c.admitted n, γ.radius ≤ p.S.r (n + 1)

theorem forParameters_dim : ForParameters fun _ : ConstructionParams d => 3 ≤ d := by
  by_cases hd : 3 ≤ d
  · unfold ForParameters EventuallyDim EventuallyScales
    iterate 8
      refine Filter.Eventually.of_forall fun _ => ?_
    intro K _ _ _ _ _ E _ _ _ α _ _
    iterate 2
      refine Filter.Eventually.of_forall fun _ => ?_
    intro _ _ _ _ _
    exact hd
  · unfold ForParameters EventuallyDim EventuallyScales
    iterate 8
      refine Filter.Eventually.of_forall fun _ => ?_
    intro K _ _ _ _ _ E _ _ _ α hα hαd
    exact (hd (repair_dim_ge_three hα hαd)).elim

theorem forParameters_and {P Q : ConstructionParams d → Prop}
    (hP : ForParameters P) (hQ : ForParameters Q) : ForParameters fun p => P p ∧ Q p :=
  forParameters_imp₂ hP hQ fun _ a b => ⟨a, b⟩

theorem forParameters_mono {P Q : ConstructionParams d → Prop}
    (hP : ForParameters P) (h : ∀ p, P p → Q p) : ForParameters Q :=
  forParameters_imp₂ hP hP fun p a _ => h p a

theorem forParameters_repairGeomFacts :
    ∃ Ccount : ℝ, 0 ≤ Ccount ∧ ForParameters fun p : ConstructionParams d =>
      RepairGeomFacts p Ccount := by
  obtain ⟨C, hC⟩ := merge_caps (d := d)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  refine forParameters_mono (forParameters_and forParameters_dim (forParameters_and hC
    (forParameters_and admission_mergeInputs (forParameters_and repair_sizes
    (forParameters_and repair_isolation (forParameters_and old_radii new_generation)))))) ?_
  rintro p ⟨hd, hcaps, hin, hsz, hiso, hold, hnew⟩
  refine ⟨hd, fun n hn => ?_, hin, hsz, hiso,
    fun c hc n hn hH hL => (hold c hc n hn hH hL).1,
    fun c hc n hn hH hL => (hnew c hc n hn hH hL).2.2⟩
  obtain ⟨_, h₂, h₃⟩ := hcaps n hn
  refine ⟨?_, h₂⟩
  have hlog : 0 ≤ Real.log (p.S.r n) := Real.log_nonneg (hierarchy_radius_one_le p.S n)
  have h01 : (p.capW0 n : ℝ) ≤ p.capW1 n := by
    unfold ConstructionParams.capW0 ConstructionParams.capW1
    have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
    push_cast
    nlinarith [(Nat.cast_nonneg (p.S.capN (n + 1 + 3)) : (0 : ℝ) ≤ _)]
  exact h01.trans (h₃.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog))

end IsotropicDrift.Construction

end
