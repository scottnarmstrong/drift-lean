/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Proofs.RecordsBorelGroups.StageData

/-!
# The failure sites of a date are listed (Section 13)

The failure sites of date `h` are the bad lattice sites and the roots of the holes which miss the
pending material and carry a large density.  Both conditions are events.
-/

public section

open MeasureTheory Set
open IsotropicDrift IsotropicDrift.Construction

namespace IsotropicDrift.Proofs.RecordsBorelGroups

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
variable {p : ConstructionParams d} {c : Ω → RepairCtx d} {n : ℕ}

private theorem rbgOpen_largeDensity (H : RbgData p c n) {h : ℕ} (hh : h ≤ n) (t : ℝ) :
    RbgOpen fun ω => {y | t < max (((c ω).st h).fields.rho y)
      (((c ω).st h).fields.rho y)⁻¹} := by
  refine ⟨fun ω => ?_, fun y => ?_⟩
  · have hc := H.rho_cont h hh ω
    exact isOpen_lt continuous_const (hc.max (hc.inv₀ fun y => (H.rho_pos h hh ω y).ne'))
  · exact measurable_const.lt ((H.rho h hh y).max (H.rho h hh y).inv)

/-- **The failure sites of date `h ≤ n` are listed.** -/
theorem rbg_listed_failureSites (H : RbgData p c n) {h : ℕ} (hh : h ≤ n) :
    RbgListed fun ω => (c ω).failureSites h := by
  obtain ⟨C, hC⟩ := H.holeCover h hh
  have hD : ∀ ω, (c ω).holes h = (fun i => C.hole i ω) '' {i | C.root i ω} := by
    intro ω
    change holeSet ((c ω).st h).labels = _
    rw [← C.rootedComponents_eq ω, hC ω]
    rfl
  let V : Ω → Set (PDE.Vec d) := fun ω => {y | p.S.r h ^ p.K.delta1 p.α <
    max (((c ω).st h).fields.rho y) (((c ω).st h).fields.rho y)⁻¹}
  have hV : RbgOpen V := rbgOpen_largeDensity H hh _
  let pm : Ω → Set (PDE.Vec d) := fun ω =>
    pendingMaterial ((c ω).holes h) ((c ω).st h).pending
  have hpm : RbgOpen pm := H.rbgOpen_pendingMaterial hh
  let ℓ : (Fin d → ℤ) ⊕ ℕ → Ω → PDE.Vec d := Sum.elim (fun w _ => latticePoint w)
    fun i ω => (C.ℓ i ω).center
  let S : Ω → Set ((Fin d → ℤ) ⊕ ℕ) := fun ω => {j | Sum.elim
    (fun w => ¬ (c ω).good h w)
    (fun i => C.root i ω ∧ ¬ (C.comp i ω ∩ pm ω).Nonempty ∧ (C.comp i ω ∩ V ω).Nonempty) j}
  have hℓ : ∀ j, Measurable (ℓ j) := by
    rintro (w | i)
    · exact measurable_const
    · exact C.measurable_center i
  have hS : ∀ j, Measurable fun ω => j ∈ S ω := by
    rintro (w | i)
    · exact (H.good h hh w).not
    · exact (C.measurable_root i).and
        (((rbg_measurable_inter_nonempty (C.rbgOpen_comp i) hpm).not).and
          (rbg_measurable_inter_nonempty (C.rbgOpen_comp i) hV))
  refine rbg_listed_of_family hℓ hS fun ω => ?_
  have hpar : (c ω).p.S.r h ^ (c ω).p.K.delta1 (c ω).p.α =
      p.S.r h ^ p.K.delta1 p.α := by rw [H.par ω]
  ext x
  constructor
  · rintro ⟨w | i, hj, rfl⟩
    · exact Or.inl ⟨w, rfl, hj⟩
    · obtain ⟨hroot, hdis, y, hy, hyV⟩ := hj
      refine Or.inr ⟨C.hole i ω, ?_, rfl, ?_, y, hy, ?_⟩
      · rw [hD ω]
        exact ⟨i, hroot, rfl⟩
      · exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hdis)
      · rw [hpar]
        exact hyV
  · rintro (⟨w, rfl, hw⟩ | ⟨D, hDm, rfl, hdis, y, hy, hyb⟩)
    · exact ⟨Sum.inl w, hw, rfl⟩
    · rw [hD ω] at hDm
      obtain ⟨i, hroot, rfl⟩ := hDm
      refine ⟨Sum.inr i, ⟨hroot, ?_, y, hy, ?_⟩, rfl⟩
      · exact not_nonempty_iff_eq_empty.2 (disjoint_iff_inter_eq_empty.1 hdis)
      · rw [hpar] at hyb
        exact hyb

end IsotropicDrift.Proofs.RecordsBorelGroups

end
