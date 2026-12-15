/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Run
public import IsotropicDrift.Construction.RecordsDefs
public import IsotropicDrift.Construction.ProbabilityDefs
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Proofs.RecordsBuild.Stages
import IsotropicDrift.Proofs.RecordsBuild.RebuildBalls
public import IsotropicDrift.Proofs.RecordsBuild.RebuildHoles
import IsotropicDrift.Proofs.RecordsBuild.RebuildScales
import IsotropicDrift.Proofs.RepairConseq.Sizes
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.Hierarchy.Coverage

/-!
# `p.records`, Rebuilding (Section 13)

The holes of `ℋ_n` and `ℋ_t` come from the construction of `p.fixed` on the lists `(x_β, 1.2 r̂_β)`,
which differ by the members of generation `t`. A hole of either missing
`⋃_α B_{3.2 r̂_α}(x_α)` is a hole of both, with the same root and screen; the holes of either meeting
it lie in `𝒩_t = ⋃_α B_{3.5 r̂_α}(x_α)`. The hypotheses are those of `records_and_sealing`.
-/

public section

open MeasureTheory Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The deterministic inputs of `rebuilding`, at one set of parameters. -/
def RebuildFacts (p : ConstructionParams d) : Prop :=
  NewGenFact p ∧ RebuildHolesBody p.S ∧
  (∀ n : ℕ, rebuildRadius p.S n 9 ≤
    1.6 * (2 * 12 ^ d + 3) * (3 * (p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n))) ∧
  (∀ n : ℕ, 60 ≤ p.S.r n ^ (0.25 * p.K.tau p.α)) ∧
  (∀ n : ℕ, 8 ≤ n →
      p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n ≤
        p.S.r n ^ (-(0.25 * p.K.tau p.α)) * (p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9))) ∧
  (∀ (c : RepairCtx d), c.p = p → ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
    LabelCountFive p.S (c.st n).labels → ∀ α ∈ c.candidates (c.activeAfter n) n,
      p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9) ≤ α.radius) ∧
  (∀ (c : RepairCtx d), c.p = p → ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
    LabelCountFive p.S (c.st n).labels → ∀ γ ∈ c.admitted n, ∀ α ∈ γ.ancestry,
      α ∈ c.candidates (c.activeAfter n) n)

theorem forParameters_rebuildFacts (hd : 3 ≤ d) :
    ForParameters (fun p : ConstructionParams d => RebuildFacts p) := by
  have hsizes : ForParameters fun (p : ConstructionParams d) =>
      ∀ (c : RepairCtx d), c.p = p → ∀ n : ℕ, 8 ≤ n →
        IsAdmissibleHierarchy p.S n (c.st n).labels → LabelCountFive p.S (c.st n).labels →
        ∀ α ∈ c.candidates (c.activeAfter n) n,
          p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9) ≤ α.radius :=
    forParameters_imp repair_sizes fun p h c hc n hn hH hcount α hα =>
      ((h c hc n hn hH hcount).2.1 α hα).1
  have hanc : ForParameters fun (p : ConstructionParams d) =>
      ∀ (c : RepairCtx d), c.p = p → ∀ n : ℕ, 8 ≤ n →
        IsAdmissibleHierarchy p.S n (c.st n).labels → LabelCountFive p.S (c.st n).labels →
        ∀ γ ∈ c.admitted n, ∀ α ∈ γ.ancestry, α ∈ c.candidates (c.activeAfter n) n :=
    forParameters_imp admission_mergeInputs fun p h c hc n hn hH hcount γ hγ α hα =>
      (c.group_ancestor (h c hc n hn hH hcount).2.2.2 hγ.2.1 hα).1
  refine forParameters_imp₂ forParameters_newGenFact
    (forParameters_imp₂ (rebuild_holes hd).toParameters
      (forParameters_imp₂ rebuild_scales
        (forParameters_imp₂ floor_scales
          (forParameters_imp₂ hsizes hanc fun _ => And.intro) fun _ => And.intro)
        fun _ h₁ h₂ => ⟨h₁.1, h₁.2, h₂⟩) fun _ => And.intro) fun _ => And.intro

/-- The zone `⋃_α B_{s r̂_α}(x_α)` of the candidates of the admitted groups. -/
theorem zone_eq_newZone (c : RepairCtx d) (n : ℕ) (s : ℝ) :
    (⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry, eBall α.center (s * (cRad d * α.radius))) =
      newZone s (c.newLabels n) := by
  ext x
  simp only [mem_iUnion, newZone, RepairCtx.newLabels, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨γ, hγ, α, hα, hx⟩
    exact ⟨⟨α.center, α.radius, n + 1⟩, ⟨γ, hγ, α, hα, rfl⟩, hx⟩
  · rintro ⟨β, ⟨γ, hγ, α, hα, rfl⟩, hx⟩
    exact ⟨γ, hγ, α, hα, hx⟩

/-- **Rebuilding** (Section 13). A hole of `𝒟_n` or `𝒟_t` missing `⋃_α B_{3.2 r̂_α}(x_α)` is a hole of
both, with the same root and screen; the holes of `ℋ_n` and `ℋ_t` meeting `⋃_α B_{3.2 r̂_α}(x_α)`
lie in `𝒩_t`. The hypotheses are those of `records_and_sealing`. -/
theorem rebuilding (hd : 3 ≤ d) :
    ForConstructionsK fun p kit _ _ P X =>
      ∀ run : Run d, ∀ n : ℕ, IsRunUpTo p kit P X run (n + 1) →
        (∀ i ≤ n, InductionHypothesis p kit P X run i) →
        ∀ ω : Realization d, InRealizationSpace p.Lam ω →
        ∀ c : RepairCtx d, c = RepairCtx.ofRun p (good p kit run) run ω →
        (∀ D : Hole d, (D ∈ c.holes n ∨ D ∈ c.holes (n + 1)) →
          Disjoint D.carrier (⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry,
            eBall α.center (3.2 * (cRad d * α.radius))) →
          D ∈ c.holes n ∧ D ∈ c.holes (n + 1)) ∧
        (∀ D : Hole d, (D ∈ c.holes n ∨ D ∈ c.holes (n + 1)) →
          (D.carrier ∩ ⋃ γ ∈ c.admitted n, ⋃ α ∈ γ.ancestry,
            eBall α.center (3.2 * (cRad d * α.radius))).Nonempty →
          D.carrier ⊆ c.newRegion n) := by
  refine recordsBuild_forConstructionsK_of_forParameters (forParameters_rebuildFacts hd) _ ?_
  intro p kit Ω _ P X hfacts run n hrun hI ω hω c hc
  obtain ⟨hnew, hholes, hsum, h60, hfloor, hlow, hanc⟩ := hfacts
  subst hc
  set c := RepairCtx.ofRun p (good p kit run) run ω with hcdef
  have hadm := stage_admissible hrun hI hnew hω
  have hstepL : (run.state (n + 1) ω).labels = (run.state n ω).labels ∪ c.newLabels n :=
    (hrun.step n (Nat.lt_succ_self n) ω hω).2.1
  rw [zone_eq_newZone c n 3.2]
  have hnewRegion : c.newRegion n = newZone 3.5 (c.newLabels n) := zone_eq_newZone c n 3.5
  rw [hnewRegion]
  have hholes0 : c.holes n = holeSet (run.state n ω).labels := rfl
  have hholes1 : c.holes (n + 1) = holeSet ((run.state n ω).labels ∪ c.newLabels n) := by
    change holeSet (run.state (n + 1) ω).labels = _
    rw [hstepL]
  by_cases h8 : 8 ≤ n
  · have hH := (hadm n (Nat.le_succ n)).1
    have hG : IsAdmissibleHierarchy p.S (n + 1) ((run.state n ω).labels ∪ c.newLabels n) :=
      hstepL ▸ (hadm (n + 1) le_rfl).1
    have hgen : ∀ β ∈ c.newLabels n, β.generation = n + 1 := by
      rintro β ⟨γ, hγ, α, hα, rfl⟩
      rfl
    have hz : ∀ β ∈ c.newLabels n, (10 + 1.6 * (2 * 12 ^ d + 3)) *
        (3 * (p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n)) ≤ 0.2 * (cRad d * β.radius) := by
      rintro β ⟨γ, hγ, α, hα, rfl⟩
      have hα' := hanc c rfl n h8 hH (hadm n (Nat.le_succ n)).2 γ hγ α hα
      have hlo := hlow c rfl n h8 hH (hadm n (Nat.le_succ n)).2 α hα'
      have hr := hierarchy_radius_pos p.S n
      have hlo0 : 0 < α.radius := by
        have := hierarchy_radius_pos p.S (n + 1 - 9)
        have : 0 < p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9) :=
          mul_pos (Real.rpow_pos_of_pos hr _) this
        linarith only [this, hlo]
      have hf := hfloor n h8
      have hinv : p.S.r n ^ (-(0.25 * p.K.tau p.α)) ≤ 1 / 60 := by
        rw [Real.rpow_neg hr.le, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (h60 n)
      have hA : p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) * p.S.r n ≤ α.radius / 60 := by
        calc _ ≤ p.S.r n ^ (-(0.25 * p.K.tau p.α)) *
              (p.S.r n ^ (2.1 * p.K.tau p.α) * p.S.r (n + 1 - 9)) := hf
          _ ≤ p.S.r n ^ (-(0.25 * p.K.tau p.α)) * α.radius :=
            mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg hr.le _)
          _ ≤ 1 / 60 * α.radius := mul_le_mul_of_nonneg_right hinv hlo0.le
          _ = _ := by ring
      have h12 : (1 : ℝ) ≤ 12 ^ d := one_le_pow₀ (by norm_num)
      have hcr : cRad d = 2 * (12 ^ d + 3) := rfl
      change (10 + 1.6 * (2 * 12 ^ d + 3)) * (3 * (p.S.r (n - 1) ^ (-(2.25 * p.K.tau p.α)) *
        p.S.r n)) ≤ 0.2 * (cRad d * α.radius)
      rw [hcr]
      nlinarith only [hA, h12, hlo0, mul_le_mul_of_nonneg_left hA
        (show (0 : ℝ) ≤ (10 + 1.6 * (2 * 12 ^ d + 3)) * 3 by positivity)]
    obtain ⟨b1, b2⟩ := hholes n _ _ h8 hH hG hgen (hsum n) hz
    rw [hholes0, hholes1]
    exact ⟨b1, b2⟩
  · have hemp : c.newLabels n = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro β ⟨γ, hγ, _⟩
      have := hγ.1
      omega
    have hholesEq : c.holes (n + 1) = c.holes n := by
      rw [hholes1, hholes0, hemp, union_empty]
    simp only [hholesEq, or_self]
    refine ⟨fun D hD _ => ⟨hD, hD⟩, fun D _ hmeet => ?_⟩
    obtain ⟨x, _, hx⟩ := hmeet
    simp [newZone, hemp] at hx

end IsotropicDrift.Construction

end
