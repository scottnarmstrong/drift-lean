/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
import IsotropicDrift.Proofs.RepairConseq.NewGeneration

/-!
# Admissible hierarchies at the stages `0, …, n + 1`

`𝒮(i)`, `i ≤ n`, gives (H2) at the stages `i ≤ n`; at stage `n + 1` the hierarchy is
`ℋ_t = ℋ_n ∪ {new labels}`, admissible by `new_generation` (Section 13) for `n ≥ 8`, and empty
for `n ≤ 7`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The conclusion of `new_generation` at the parameters `p` (Section 13). -/
def NewGenFact (p : ConstructionParams d) : Prop :=
  ∀ (c : RepairCtx d), c.p = p →
    ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
      LabelCountFive p.S (c.st n).labels →
    IsAdmissibleHierarchy p.S (n + 1) (c.nextLabels n) ∧ LabelCountFive p.S (c.nextLabels n) ∧
      ∀ γ ∈ c.admitted n, γ.radius ≤ p.S.r (n + 1)

theorem forParameters_newGenFact : ForParameters (fun p : ConstructionParams d => NewGenFact p) :=
  new_generation

theorem isAdmissibleHierarchy_empty {K : DimensionalConstants d} {α : ℝ}
    (S : ScaleParameters K α) (n : ℕ) : IsAdmissibleHierarchy S n (∅ : Set (Label d)) := by
  refine ⟨⟨fun β hβ => absurd hβ (notMem_empty _), fun S _ => ?_⟩,
    fun β hβ => absurd hβ (notMem_empty _), fun β hβ => absurd hβ (notMem_empty _),
    fun k y => ?_⟩
  · simp
  · simp

theorem labelCountFive_empty {K : DimensionalConstants d} {α : ℝ} (S : ScaleParameters K α) :
    LabelCountFive S (∅ : Set (Label d)) := fun k y => by simp

/-- The hierarchy at every stage `i ≤ n + 1` of a run through stage `n + 1`. -/
theorem stage_admissible {p : ConstructionParams d} {kit : Kit d} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Realization d} {run : Run d} {n : ℕ}
    (hrun : IsRunUpTo p kit P X run (n + 1))
    (hI : ∀ i ≤ n, InductionHypothesis p kit P X run i) (hnew : NewGenFact p)
    {ω : Realization d} (hω : InRealizationSpace p.Lam ω) :
    ∀ i ≤ n + 1, IsAdmissibleHierarchy p.S i (run.state i ω).labels ∧
      LabelCountFive p.S (run.state i ω).labels := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hi) with hlt | rfl
  · exact (hI i (Nat.lt_succ_iff.mp hlt)).h2 ω hω
  · have hstep := (hrun.step n (Nat.lt_succ_self n) ω hω).2.1
    have hn := (hI n le_rfl).h2 ω hω
    by_cases h8 : 8 ≤ n
    · rw [hstep]
      exact (hnew (RepairCtx.ofRun p (good p kit run) run ω) rfl n h8 hn.1 hn.2).imp id And.left
    · have hlab : (run.state n ω).labels = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun β hβ => ?_
        have := hn.1.1.1 β hβ
        omega
      have hnew' : (RepairCtx.ofRun p (good p kit run) run ω).newLabels n = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        rintro β ⟨γ, hγ, _⟩
        have := hγ.1
        omega
      rw [hstep, hlab, hnew', empty_union]
      exact ⟨isAdmissibleHierarchy_empty _ _, labelCountFive_empty _⟩

end IsotropicDrift.Construction

end
