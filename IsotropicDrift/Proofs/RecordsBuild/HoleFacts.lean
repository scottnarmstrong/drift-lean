/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.Admission
public import IsotropicDrift.Construction.Prefixes
import IsotropicDrift.Proofs.RecordsBuild.Lift
import IsotropicDrift.Proofs.Holes.HoleRoots
import IsotropicDrift.Proofs.Holes.ScaleBounds
import IsotropicDrift.Proofs.Repair.AdmissionInputs
import IsotropicDrift.Proofs.Repair.InputScales
import IsotropicDrift.Proofs.RepairConseq.Ancestry
import IsotropicDrift.Proofs.Hierarchy.Coverage
import Mathlib.Tactic.Linarith

/-!
# Deterministic facts on holes and groups used by the records

* the root radius of a hole of an admissible hierarchy of stage `n` is at most
  `3 r_{n-1}^{-2.25τ} r_n` (Section 13, `d.hierarchy`(ii));
* a record in the ancestry of a group admitted at output `t = n + 1` has date at most `t - 5`.
-/

public section

open Set

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- Root radii of the holes of an admissible hierarchy of stage `n`. -/
theorem hole_root_radius_le (hd : 3 ≤ d) :
    ForHierarchyScales d fun K α S => ∀ (n : ℕ) (H : Set (Label d)),
      IsAdmissibleHierarchy S n H → ∀ D ∈ holeSet H,
        D.rootRadius ≤ 3 * (S.r (n - 1) ^ (-(2.25 * K.tau α)) * S.r n) := by
  refine ForHierarchyScales.mono (hole_roots hd) ?_
  intro K α S hroots n H hH D hD
  obtain ⟨⟨β, hβ, _, hrad, _⟩, _⟩ := hroots n H hH D hD
  obtain ⟨_, h9, hgen⟩ := hH.1.1 β hβ
  have h1 := (hH.2.2.1 β hβ).2
  have h2 := oldRadius_mono S (show 1 ≤ β.generation by omega) hgen
  rw [hrad]
  linarith only [h1, h2]

/-- Records in the ancestry of an admitted group have date at most `t - 5`. -/
theorem group_record_date :
    ForParameters fun (p : ConstructionParams d) => ∀ (c : RepairCtx d), c.p = p →
      ∀ n : ℕ, 8 ≤ n → IsAdmissibleHierarchy p.S n (c.st n).labels →
        LabelCountFive p.S (c.st n).labels →
        ∀ γ ∈ c.admitted n, ∀ q ∈ groupRecords γ, q.date + 5 ≤ n + 1 := by
  refine forParameters_imp admission_mergeInputs ?_
  intro p hinputs c hc n hn hH hcount γ hγ q hq
  obtain ⟨hcore, _, hcand, hgroup⟩ := hinputs c hc n hn hH hcount
  subst hc
  obtain ⟨co, hco, hqco⟩ := hq
  obtain ⟨a, ha, hcoa⟩ := mem_iUnion₂.mp hco
  have hr := hierarchy_radius_pos c.p.S n
  have hpos : 0 < c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) :=
    Real.rpow_pos_of_pos (hierarchy_radius_pos c.p.S _) _
  have hu : 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n ≤
      max (2.3 * c.aRad (n + 1 - 5))
        (6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n) := le_max_right _ _
  have hu0 : 0 ≤ max (2.3 * c.aRad (n + 1 - 5))
        (6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) * c.p.S.r n) :=
    (by positivity : (0 : ℝ) ≤ 6 * c.p.S.r (n - 1) ^ (-(2.25 * c.p.K.tau c.p.α)) *
      c.p.S.r n).trans hu
  have ha' := (c.group_ancestor hgroup hγ.2.1 ha).1
  have hco' := (c.candidate_ancestor hcand ha' hcoa).1
  exact (c.core_record hu0 hcore hH hu hco' hqco).2.2.1

end IsotropicDrift.Construction

end
