/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.Fill.ScalarFill
public import IsotropicDrift.Proofs.Fill.StageStability

/-!
# The scalar fills as operators of a label set

The operators of p.fill take a set of labels and a domain. For a finite set the stage is
the largest generation, and the fill through all generations does not depend on any
larger bound.
-/

public section

open Set PDE

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- The finite list underlying a label set (empty if the set is infinite). -/
@[expose] noncomputable def fillFinset (I : Set (Label d)) : Finset (Label d) :=
  open scoped Classical in if h : I.Finite then h.toFinset else ∅

/-- The largest generation of the finite list of a label set. -/
@[expose] noncomputable def fillStage (I : Set (Label d)) : ℕ :=
  (fillFinset I).sup Label.generation

theorem fillFinset_coe (F : Finset (Label d)) : fillFinset (↑F : Set (Label d)) = F := by
  classical
  simp [fillFinset]

theorem coe_fillFinset {I : Set (Label d)} (h : I.Finite) : (↑(fillFinset I) : Set (Label d)) = I := by
  classical
  simp [fillFinset, h]

theorem fillStage_coe (F : Finset (Label d)) : fillStage (↑F : Set (Label d)) = F.sup Label.generation := by
  rw [fillStage, fillFinset_coe]

theorem generation_le_fillStage {F : Finset (Label d)} {β : Label d} (h : β ∈ F) :
    β.generation ≤ fillStage (↑F : Set (Label d)) := by
  rw [fillStage_coe]
  exact Finset.le_sup (f := Label.generation) h

theorem fillStage_le {F : Finset (Label d)} {n : ℕ} (h : ∀ β ∈ F, β.generation ≤ n) :
    fillStage (↑F : Set (Label d)) ≤ n := by
  rw [fillStage_coe]
  exact Finset.sup_le h

/-- The interior scalar fill `Φ` of p.fill(i). -/
@[expose] noncomputable def fillPhi (I : Set (Label d)) (_Ω : Set (Vec d)) (w : Vec d → ℝ) : Vec d → ℝ :=
  hierarchyScalarFill (fillFinset I) 7 7.8 8 9 (fillStage I) w

/-- The component scalar fill `Φ_D` of p.fill(ii). -/
@[expose] noncomputable def fillPhiD (I : Set (Label d)) (D : Set (Vec d)) (w : Vec d → ℝ) : Vec d → ℝ :=
  hierarchyComponentFill (fillFinset I) (fillStage I) D w

/-- Any stage bounding the generations gives the same interior fill. -/
theorem fillPhi_eq_stage (F : Finset (Label d)) (Ω : Set (Vec d)) {n : ℕ}
    (hn : ∀ β ∈ F, β.generation ≤ n) (w : Vec d → ℝ) :
    fillPhi (↑F : Set (Label d)) Ω w = hierarchyScalarFill F 7 7.8 8 9 n w := by
  rw [fillPhi, fillFinset_coe, hierarchyScalarFill, hierarchyScalarFill, fillScalarThrough, fillScalarThrough]
  have hs : ∀ β ∈ F, β.generation < F.sup Label.generation + 1 := fun β h =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Label.generation) h)
  rw [fillStage_coe]
  rw [fillThrough_stage F _ (F.sup Label.generation + 1) hs le_rfl,
    fillThrough_stage F _ (F.sup Label.generation + 1) hs
      (Nat.succ_le_succ (Finset.sup_le hn))]

/-- Any stage bounding the generations gives the same component fill. -/
theorem fillPhiD_eq_stage (F : Finset (Label d)) (D : Set (Vec d)) {n : ℕ}
    (hn : ∀ β ∈ F, β.generation ≤ n) (w : Vec d → ℝ) :
    fillPhiD (↑F : Set (Label d)) D w = hierarchyComponentFill F n D w := by
  rw [fillPhiD, fillFinset_coe, hierarchyComponentFill, hierarchyComponentFill,
    hierarchyComponentFillThrough, hierarchyComponentFillThrough, fillScalarThrough, fillScalarThrough]
  have hs : ∀ β ∈ F, β.generation < F.sup Label.generation + 1 := fun β h =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Label.generation) h)
  rw [fillStage_coe]
  rw [fillThrough_stage F _ (F.sup Label.generation + 1) hs le_rfl,
    fillThrough_stage F _ (F.sup Label.generation + 1) hs
      (Nat.succ_le_succ (Finset.sup_le hn))]

end IsotropicDrift.Construction

end
