/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Prefixes
public import IsotropicDrift.Construction.KitNotation
public import IsotropicDrift.Construction.Holes
public import IsotropicDrift.Construction.Install
import IsotropicDrift.Proofs.UpdateMeasGeometry.Obstacles
import IsotropicDrift.Proofs.UpdateMeasGeometry.Listing
import IsotropicDrift.Proofs.UpdateMeasurable.LabelsConfig
import IsotropicDrift.Proofs.UnitB.Prefix
import IsotropicDrift.Proofs.RepairConseq.Scales
import IsotropicDrift.Proofs.RepairConseq.NewGeneration

/-!
# The dilated balls `𝒲_i` of a random hierarchy are a measurable configuration (Section 13)

For a random admissible hierarchy at stage `n + 1` that is a measurable configuration, the family
of balls `𝒲_i` (`dilatedBalls`) is a measurable random set of labels for the counting σ-algebra
`ballsSigma`.  This follows from the measurable listing `hasMeasListing_dilatedBalls`.
-/

public section

open Set MeasureTheory

namespace IsotropicDrift.Proofs.RecordsBorelClose

open IsotropicDrift IsotropicDrift.Construction

variable {d : ℕ}

/-- **The balls `𝒲_i` of a measurable random hierarchy are `ballsSigma`-measurable.** -/
theorem rbc_dilated_measurable (hd : 3 ≤ d) :
    ForParameters fun p : ConstructionParams d => ∀ (Ω : Type) [MeasurableSpace Ω] (n : ℕ)
      (H : Ω → Set (Label d)), (∀ ω, IsAdmissibleHierarchy p.S (n + 1) (H ω)) →
      Measurable[_, configSigma (Label d)] H →
      ∀ i : Fin 8, Measurable[_, ballsSigma] (fun ω => dilatedBalls p n (H ω) i) := by
  have h := forParameters_of_hierarchyScales
    (UpdateMeasGeometry.hasMeasListing_dilatedBalls (d := d) hd)
  refine forParameters_imp₂ h h fun p hp _ Ω _ n H hH hm i => ?_
  rw [UpdateMeasurable.ballsSigma_eq_configSigma]
  exact (hp p n H hH hm i).measurable_configSigma

/-- **The labels of the next generation form an admissible hierarchy at stage `n + 1`**, for
every stage (for `n < 8` no group is admitted and the hierarchy of stage `n` is used). -/
theorem rbc_nextLabels_admissible :
    ForParameters fun p : ConstructionParams d => ∀ c : RepairCtx d, c.p = p → ∀ n : ℕ,
      IsAdmissibleHierarchy p.S n (c.st n).labels → LabelCountFive p.S (c.st n).labels →
      IsAdmissibleHierarchy p.S (n + 1) (c.nextLabels n) := by
  refine forParameters_imp₂ new_generation new_generation fun p h _ c hc n hH hc5 => ?_
  by_cases hn : 8 ≤ n
  · exact (h c hc n hn hH hc5).1
  · have he : c.newLabels n = ∅ := by
      refine eq_empty_of_forall_notMem fun β hβ => ?_
      obtain ⟨γ, hγ, -⟩ := hβ
      have h9 := hγ.1
      omega
    have : c.nextLabels n = (c.st n).labels := by
      unfold RepairCtx.nextLabels
      rw [he, union_empty]
    rw [this]
    exact UpdateMeasGeometry.admissibleHierarchy_mono_stage hH n.le_succ

end IsotropicDrift.Proofs.RecordsBorelClose

end
